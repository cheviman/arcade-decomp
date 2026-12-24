"""
Name:        stack.py
Description: follows the V60 stack pointer through each function and turns stack memory into slots
Version:     0.3.2
Created:     11-10-2026
Modified:    23-12-2026
Author:      Sebastian Toyos

The game passes nothing on the stack: it saves registers there (PUSH, PUSHM) and the V60 keeps return
addresses there. Knowing how far SP is from where it stood when the function started, every push,
pop and [SP] access becomes a numbered slot (ir.Stack / ir.SetStack) that data flow treats like a
register, and SP itself drops out. Slot 0 holds the caller's return address. A call leaves SP where
it was. Code that sets SP to an address of its own (boot) starts a new stack there. A function that
drops its own return address before returning (add.w #4, SP; rsr) returns from its caller as well:
link_caller_exits makes its callers return too. A return to what the function itself pushed goes to a
place the C does not know: invalid_jump(). Where the slots cannot follow SP, the stack stays in memory
(analyse, follow_memory_stack); there, a function may leave its caller's stack elsewhere than the call found it,
and where each one goes back to and leaves SP is worked out for the whole program together (Returns).
"""
import copy

from v60 import ir

from . import cpu

NEW_STACK = -0x100000    # slot offsets after code sets SP itself: far from anything the caller's stack holds
# a block that starts by setting SP to an address of its own takes any SP in: ways with SP in different places
# may meet there (The Simpsons' Z80, whose failed self test loops back to its LD SP); off by default, where such
# ways are an error (decompile_sound.py sets it from the profile's SOUND_STACK_RESTARTS)
RESTARTS = False
MEMORY_SP = 32           # the register SP becomes in a function whose stack stays in memory (the V60's; the
                         # 68000's with the profile's ASSEMBLY_STACKS)
# a processor whose calls the IR leaves without their push (the 68000's: "a call leaves SP where it was"): in a
# function whose stack stays in memory, MEMORY_SP makes room for the return address where it starts and takes it
# back where it returns, as the call and the return would (m68000/decompile.py sets it with ASSEMBLY_STACKS)
IMPLICIT_RETURN_ADDRESS = False
LEFT_CALLER = 33         # a register the V60 does not have: set when the function just called returned for
                         # its caller too (link_caller_exits)


class StackError(Exception):
    pass


def offset_of(expression, sp, temps=None):
    """The stack offset 'expression' computes when SP is 'sp' bytes from the start, or None.
    'temps' maps temporaries already known to hold stack addresses to their offsets."""
    bits = cpu.current.address_bits
    if isinstance(expression, ir.Reg) and expression.index == cpu.current.sp:
        return sp
    if isinstance(expression, ir.Temp) and temps:
        return temps.get(expression.name)
    if isinstance(expression, ir.Op) and expression.name in ("add", "sub") and expression.bits == bits:
        base, amount = expression.args
        if isinstance(amount, ir.Const):
            inner = offset_of(base, sp, temps)
            if inner is not None:
                delta = amount.value if amount.value < 1 << (bits - 1) else amount.value - (1 << bits)
                return inner + delta if expression.name == "add" else inner - delta
    return None


def redirect(end, old, new):
    """Sends the ways of a block end that go to 'old' to 'new' instead."""
    if isinstance(end, ir.Goto) and end.target == old:
        end.target = new
    elif isinstance(end, ir.Branch):
        end.target = new if end.target == old else end.target
        end.otherwise = new if end.otherwise == old else end.otherwise
    elif isinstance(end, ir.Switch):
        end.cases = {case: new if target == old else target for case, target in end.cases.items()}


def slot_reader(sp, temps=None):
    """A rebuild() change that turns reads of stack memory into slots. 'temps': the temporaries that hold a stack
    address ("move.w (A7)+, D7" keeps the address it reads at in one before it moves SP)."""
    def change(node):
        if isinstance(node, ir.Load):
            offset = offset_of(node.address, sp, temps)
            if offset is not None:
                return ir.Stack(offset, node.bits)
        return None
    return change


def mentions_sp(expression):
    return any(isinstance(node, ir.Reg) and node.index == cpu.current.sp for node in ir.walk(expression))


def analyse(function, force=False):
    """Rewrites 'function' in place; returns the SP offset at the start of each block. A function whose
    stack addresses serve as values (an address into the frame handed on, SP set to a register that walked
    the frame) keeps its stack in memory instead: SP becomes MEMORY_SP, a register the whole program
    shares, and pushes, pops and [SP] accesses go to memory, as on the V60 (code the game never calls is
    all that does it); 'force' keeps it in memory whatever the slots would do (a function that calls one
    whose stack is in memory and reaches into its caller's: m68000/decompile.py)."""
    if MEMORY_SP not in cpu.current.registers:
        return slots(function)
    saved = copy.deepcopy(function.blocks)
    if not force:
        try:
            found = slots(function)
            if not leftovers(function):
                return found
        except StackError:
            pass
        function.blocks = saved
    function.exits_caller = False
    function.memory_stack = True
    if IMPLICIT_RETURN_ADDRESS:
        follow_memory_stack(function)

    def change(node):
        if isinstance(node, ir.Reg) and node.index == cpu.current.sp:
            return ir.Reg(MEMORY_SP, node.bits)
        return None
    for block in function.blocks.values():
        for index, statement in enumerate(block.statements):
            if isinstance(statement, ir.SetReg) and statement.index == cpu.current.sp:
                moved = ir.SetReg(MEMORY_SP, statement.value)
                if hasattr(statement, "origin"):
                    moved.origin = statement.origin    # (where it moves: a "local" line says what it points at there)
                block.statements[index] = statement = moved
            ir.map_statement(statement, change)
        ir.map_statement(block.end, change)
    return {label: 0 for label in function.blocks}


def moved_sp(amount, register=None):
    """SP (or 'register', MEMORY_SP once SP has become it) moved by 'amount' bytes (follow_memory_stack's room
    for the return address)"""
    bits = cpu.current.address_bits
    register = cpu.current.sp if register is None else register
    return ir.SetReg(register, ir.op("add", (ir.Reg(register, bits), ir.const(amount & ((1 << bits) - 1), bits)), bits))


def follow_memory_stack(function):
    """For a stack in memory where calls leave no push in the IR (IMPLICIT_RETURN_ADDRESS): room for the return
    address where the function starts, taken back where it returns or hands over to a tail call (whose callee
    makes its own); none where a routine has popped its return address already (return_popped). Where the function
    goes back to, and which of its ends leave its caller too, is Returns'."""
    size = cpu.current.return_address_bytes
    for block in function.blocks.values():
        end = block.end
        if isinstance(end, ir.TailCall) or isinstance(end, ir.Return) and not getattr(end, "return_popped", False):
            taken = moved_sp(size)
            taken.origin = getattr(end, "origin", None)
            block.statements.append(taken)
    room = moved_sp(-size)
    room.origin = function.entry
    function.blocks[function.entry].statements.insert(0, room)


def call_targets(call):
    """The functions a call may go to (none when nothing says)"""
    return {target & 0xFFFFFF for target in ([call.target] if call.target is not None else call.choices)}


def moved(place, amount):
    """A place of the stack 'amount' bytes on; None, a place nothing follows, with either of them"""
    return None if place is None or amount is None else place + amount


def signed(places):
    """Places of the stack as a message writes them: -6, +0, +48, ? (not followed)"""
    return ", ".join("?" if place is None else f"{place:+d}"
                     for place in sorted(places, key=lambda place: (place is None, place or 0)))


class Returns:
    """Where the functions of a program go back to and where they leave SP, worked out together, for a processor
    whose calls the IR leaves without their push (IMPLICIT_RETURN_ADDRESS): 'blocks' is {entry: the function's
    blocks as lifted}, whatever the slots or the stack in memory make of them later, and 'names' {entry: its name}.

    ways[entry] is the set of the function's ways back, (at, left) each. 'at' is where the return address it goes
    back through is, from its own: 0 is its own, so it comes back to its caller; over 0, one its callers pushed, so
    it goes back past its caller; under 0, something it pushed itself. 'left' is where SP is then, from where it was
    before the call. A return takes the address off where SP is, so the two are the same and a function that comes
    back to its caller with one leaves SP where it was, 0. Only a routine that pops its own return address itself
    (return_popped) comes back with SP elsewhere: Sunset Riders' 008B5A, (0, -6), with its six digits on the stack.
    Where SP is not known, 'at' and 'left' are None: for a return, whose address nothing then tells, it is its own
    caller's (SP is where it was), as for every call: the routines that draw those digits, "lea (A3), A7; rts" after
    reading them through A3 (008C2E).

    Each call of a function moves SP by what its ways that come back to the caller leave, so the sets are worked
    out again for the callers of each one whose ways changed, until none does. They start empty (a function that
    calls itself, or one that calls it back, comes back by its other ways) and only grow; SP that goes on changing
    (a loop that pushes) has no end, and stops the analysis (MOST_PLACES)."""

    MOST_PLACES = 32

    def __init__(self, blocks, names):
        self.blocks = blocks
        self.names = names
        self.ways = {entry: set() for entry in blocks}
        self.ends = {}      # {entry: {label: the places of SP at the block's end}}
        self.calls = {}     # {entry: {(label, position): the places of SP at that call}}
        callers = {}
        for entry, found in blocks.items():
            for block in found.values():
                for statement in block.statements + [block.end]:
                    if isinstance(statement, ir.Call):
                        targets = call_targets(statement)
                    elif isinstance(statement, ir.TailCall):
                        targets = {statement.target & 0xFFFFFF}
                    else:
                        continue
                    for target in targets:
                        callers.setdefault(target, set()).add(entry)
        pending = sorted(blocks)
        waiting = set(pending)
        while pending:
            entry = pending.pop()
            waiting.remove(entry)
            ways = self.follow(entry)
            if ways != self.ways[entry]:
                if len(ways) > self.MOST_PLACES:
                    raise StackError(f"{names[entry]}: SP does not settle: it goes back with it at "
                                     + signed({left for _, left in ways}))
                self.ways[entry] = ways
                for caller in sorted(callers.get(entry, ())):
                    if caller not in waiting:
                        waiting.add(caller)
                        pending.append(caller)

    def ways_of(self, target):
        """A function's ways back; those of one the program does not have, the ones every call is taken to have"""
        return self.ways.get(target, {(0, 0)})

    def comes_back(self, target):
        """Where a call of 'target' that comes back leaves SP, from where it was before: {place or None}, empty for
        a function that never comes back to its caller"""
        return {0 if at is None else left for at, left in self.ways_of(target) if not at}

    def follow(self, entry):
        """A function's ways back, with what the functions it calls are known to do so far; its ends' and its calls'
        places of SP (ends, calls) on the way. Every way through it is followed apart, by its place of SP and the
        registers that hold one ("lea (A7), A3", LINK's): where two meet with SP in different places, both go on"""
        size = cpu.current.return_address_bytes
        blocks = self.blocks[entry]
        ways = set()
        ends = self.ends[entry] = {}
        calls = self.calls[entry] = {}
        places = {}         # {(label, position): the places of SP found there}
        seen = set()
        pending = []

        def go_on(label, position, sp, registers):
            state = (label, position, sp, frozenset(registers.items()))
            if state in seen:
                return
            seen.add(state)
            pending.append(state)
            found = places.setdefault((label, position), set())
            found.add(sp)
            if len(found) > self.MOST_PLACES:
                raise StackError(f"{self.names[entry]}: SP does not settle at {self.where(label)}: " + signed(found))

        go_on(entry, 0, 0, {})
        while pending:
            label, position, sp, registers = pending.pop()
            registers = dict(registers)
            temps = {}
            block = blocks[label]
            for index in range(position, len(block.statements)):
                statement = block.statements[index]
                if isinstance(statement, ir.Call):
                    calls.setdefault((label, index), set()).add(sp)
                    targets = call_targets(statement)
                    for left in set().union(*map(self.comes_back, targets)) if targets else {0}:
                        go_on(label, index + 1, moved(sp, left), registers)
                    # (a call's way past this function's own code is a way back of this function's too: from here
                    # the callee's return address is at sp - size)
                    for target in targets:
                        ways |= {(moved(at, moved(sp, -size)), moved(left, moved(sp, -size)))
                                 for at, left in self.ways_of(target) if at is not None and at > 0}
                    break
                if isinstance(statement, ir.SetTemp):
                    offset = offset_of(statement.value, sp, temps)
                    if offset is not None:
                        temps[statement.temp.name] = offset
                elif isinstance(statement, ir.SetReg) and statement.index == cpu.current.sp:
                    value = statement.value
                    sp = registers.get(value.index) if isinstance(value, ir.Reg) and value.index != cpu.current.sp \
                        else offset_of(value, sp, temps)
                elif isinstance(statement, ir.SetReg):
                    offset = offset_of(statement.value, sp, temps)
                    if offset is None:
                        registers.pop(statement.index, None)
                    else:
                        registers[statement.index] = offset
            else:
                ends.setdefault(label, set()).add(sp)
                end = block.end
                if getattr(end, "never", False):
                    pass    # (after the 68000's start_over(): it goes back nowhere)
                elif isinstance(end, ir.Return) and getattr(end, "return_popped", False):
                    ways.add((0, moved(sp, -size)))
                elif isinstance(end, ir.Return):
                    ways.add((sp, sp))
                elif isinstance(end, ir.TailCall):
                    # (the other function's return address is where SP is)
                    ways |= {(moved(at, sp), moved(left, sp)) for at, left in self.ways_of(end.target & 0xFFFFFF)}
                elif not block.successors():
                    ways.add((None, None))
                for successor in block.successors():
                    go_on(successor, 0, sp, registers)
        return ways

    def neutral(self, entry):
        """Whether the function only comes back to its caller, with SP where the call found it"""
        return all(way in ((0, 0), (None, None)) for way in self.ways[entry])

    def leaves(self, entry, label):
        """Whether the ways through a block's end go back past the caller, {True, False} when some do and some do
        not: a return with SP over the function's own return address (a stream handler that drops its own and what
        its caller saved, 01382E), or a jump to another function with SP there, where the other comes back to its
        caller (01306E's jump to 013032 after "lea ($4, A7), A7", 0130DC). With SP at its own return address, what
        the other function does is its own, and it says so (link_caller_exits)"""
        end = self.blocks[entry][label].end
        found = set()
        for sp in self.ends[entry].get(label, ()):
            if isinstance(end, ir.Return):
                found.add(sp is not None and sp > 0 and not getattr(end, "return_popped", False))
            elif isinstance(end, ir.TailCall):
                found |= {bool(sp) and at is not None and at + sp > 0
                          for at, _ in self.ways_of(end.target & 0xFFFFFF)}
        return found

    def name(self, target):
        """A function as a message writes it"""
        return self.names.get(target, f"{target:06X}")

    def where(self, label, statement=None):
        """A block, or a statement of it, as a message writes it: its address"""
        address = getattr(statement, "origin", None)
        address = label if address is None else address
        return f"{address:06X}" if isinstance(address, int) else str(address)

    def problems(self, memory):
        """What the C cannot say of the stack, a line each: a call that comes back with SP in more than one place; a
        call of a function that goes back past more than its caller (LEFT_CALLER is one level: a caller that was
        left comes back to its own) or into what its caller pushed; a jump to another function with SP away from the
        return address, where the other leaves its caller too (two levels, or none) or nothing says how it ends;
        and an end that leaves the caller on some ways only. The returns of the functions with slots are the slots'
        to check (a return two ways share has one for each there): 'memory', the entries of the others"""
        size = cpu.current.return_address_bytes
        found = []
        for entry in sorted(self.blocks):
            name = self.names[entry]
            for (label, index), places in self.calls[entry].items():
                call = self.blocks[entry][label].statements[index]
                targets = sorted(call_targets(call))
                here = f"{name}, the call at {self.where(label, call)}"
                if len(set().union(*map(self.comes_back, targets))) > 1:
                    found.append(f"{here} comes back with SP in different places: " + "; ".join(
                        f"{self.name(target)} leaves {signed(self.comes_back(target))}"
                        for target in targets if self.comes_back(target)))
                for target in targets:
                    for at in sorted({at for at, _ in self.ways_of(target) if at is not None and at > 0}):
                        for sp in sorted(sp for sp in places if sp is not None and sp - size + at != 0):
                            found.append(f"{here}, with SP at {sp:+d}: {self.name(target)} goes back through "
                                         f"{at:+d} of its own return address, "
                                         + ("past more than its caller" if sp - size + at > 0
                                            else "which is what its caller pushed"))
            for label, places in self.ends[entry].items():
                end = self.blocks[entry][label].end
                if entry not in memory and not isinstance(end, ir.TailCall):
                    continue
                here = f"{name}, the end at {self.where(label, end)}"
                if len(self.leaves(entry, label)) > 1:
                    found.append(f"{here}, with SP at {signed(places)}: it goes back past its caller on some of its "
                                 "ways and not on others")
                if not isinstance(end, ir.TailCall):
                    continue
                target = end.target & 0xFFFFFF
                for sp in sorted(sp for sp in places if sp):
                    for at in sorted({at for at, _ in self.ways_of(target)}, key=lambda at: (at is not None, at or 0)):
                        if at is None and sp < 0:
                            continue    # (it takes what is on top of the return address and returns: 008C2E's digits)
                        if at is None or at != 0 or sp < 0:
                            found.append(f"{here} goes on in {self.name(target)} with SP at {sp:+d}, and that goes "
                                         "back through "
                                         + ("an address nothing follows" if at is None
                                            else f"{at:+d} of the place SP is at"))
        return found

    def mark(self, function):
        """Says on a function, once its stack is slots or in memory (analyse), which of its ends leave its caller too:
        every jump to another function, and the returns where its stack is in memory (the slots have said theirs,
        a return two ways share in a block of its own for each)"""
        for label, block in function.blocks.items():
            if not getattr(function, "memory_stack", False) and not isinstance(block.end, ir.TailCall):
                continue
            if True in self.leaves(function.entry, label):
                function.exits_caller = True
                block.end.leaves_caller = True


def slots(function):
    """The stack as slots: see analyse()."""
    function.exits_caller = False
    stacks = 0
    restarts = {label for label, block in function.blocks.items() if sets_sp_first(block)} if RESTARTS else set()
    start = {function.entry: 0}
    pending = [function.entry]
    done = set()
    while pending:
        label = pending.pop()
        if label in done:
            continue
        done.add(label)
        block = function.blocks[label]
        sp = start[label]
        statements = []
        temps = {}
        for statement in block.statements:
            if isinstance(statement, ir.SetTemp):
                offset = offset_of(statement.value, sp, temps)
                if offset is not None:
                    # a stack address held for a moment: followed as an offset, the temporary goes away
                    temps[statement.temp.name] = offset
                    continue
            if isinstance(statement, ir.SetReg) and statement.index == cpu.current.sp:
                new = offset_of(statement.value, sp, temps)
                if new is None:
                    if not isinstance(statement.value, ir.Const):
                        raise StackError(f"{function.name}: SP set to {statement.value}")
                    stacks += 1    # the code's own stack: a fresh range of slots
                    new = NEW_STACK * stacks
                sp = new
                continue
            if isinstance(statement, ir.Effect) and statement.name == "return_from_interrupt":
                # RETIS to code the function pushed: the PC it pops is the jump, the PSW takes effect
                frame = statement.args[0]
                if not isinstance(frame, ir.Const):
                    raise StackError(f"{function.name}: RETIS with a computed frame")
                statements.append(ir.Effect("write_psw", (ir.Stack(sp + 4),)))
                sp += 8 + frame.value
                continue
            if isinstance(statement, ir.Store):
                offset = offset_of(statement.address, sp, temps)
                if offset is not None:
                    value = ir.rebuild(statement.value, slot_reader(sp, temps))
                    slot = ir.SetStack(offset, value, statement.bits)
                    if hasattr(statement, "origin"):
                        slot.origin = statement.origin    # the instruction that stores it ("local" lines)
                    statements.append(slot)
                    continue
            ir.map_statement(statement, slot_reader(sp, temps))
            statements.append(statement)
        block.statements = statements
        ir.map_statement(block.end, slot_reader(sp, temps))
        # a stack address that still serves as a value (the flags of "add.w #4, SP") has none in C: it
        # becomes a marker the C writer refuses, so it has to turn out unused
        def opaque(node):
            if isinstance(node, ir.Temp) and node.name in temps:
                return ir.op("stack_address", (ir.const(temps[node.name] & 0xFFFFFFFF),), cpu.current.address_bits)
            return None
        for statement in statements + [block.end]:
            ir.map_statement(statement, opaque)
        if getattr(block.end, "return_popped", False):
            # (a routine that popped its return address itself: where SP is once a return would have)
            sp -= cpu.current.return_address_bytes
        elif isinstance(block.end, ir.Return) and sp == -cpu.current.return_address_bytes:
            # a return to what the function itself pushed (Sunset Riders' Z80, 0EFF: "push hl" of a channel's
            # record in RAM, then "ret c"): a jump to a place the C does not know, which the program's
            # invalid_jump() takes, the pushed value popped first
            pushed = ir.Stack(sp, cpu.current.address_bits)
            statements.append(ir.Effect("invalid_jump", (ir.zext(pushed, 32),)))
            statements[-1].origin = getattr(block.end, "origin", None)
            sp = 0
        if isinstance(block.end, ir.Return) and sp == cpu.current.return_address_bytes:
            function.exits_caller = True
            block.end.leaves_caller = True
        elif isinstance(block.end, (ir.Return, ir.InterruptReturn)) and sp != 0 and sp != NEW_STACK * stacks:
            # (code that set up a stack of its own may hand over to its caller with that stack in place: the
            # Z80's reset gives the board its main loop)
            raise StackError(f"{function.name}: returns with SP {sp:+d} from where it started")
        for successor in block.successors():
            if successor in start and start[successor] != sp and successor in restarts:
                continue
            if successor in start and start[successor] != sp:
                target = function.blocks[successor]
                if target.statements or not isinstance(target.end, ir.Return):
                    raise StackError(f"{function.name}: SP {start[successor]} and {sp} meet at {successor}")
                # a return two ways share with SP in different places (0015C0: one has dropped its own
                # return address, so it returns for its caller too): each way gets a return of its own
                clone = ("return", successor, sp)
                if clone not in function.blocks:
                    function.blocks[clone] = type(target)(clone, [], ir.Return(), list(target.addresses))
                    function.blocks[clone].end.origin = getattr(target.end, "origin", None)
                redirect(block.end, successor, clone)
                successor = clone
                if successor in start:
                    continue
            start[successor] = sp
            pending.append(successor)
    if function.entry in SPLIT_SLOTS:
        split_slots(function)
    return start


# the functions that push a word and read or write a byte of it, or a long and one of its words (the profile's SPLIT_SLOTS,
# m68000/decompile.py): what they push there is a slot for each part
SPLIT_SLOTS = frozenset()
OWN_PLACE = 0x40


def split_slots(function):
    """The slots 'function' uses at two widths, as the parts any of its accesses tells apart (the high one at the lower
    offset, as the 68000 keeps them). One that goes back past its caller may use its return address's place for its own
    values first (Galaxy Force 2's 009EAA): slots of its own, OWN_PLACE bytes further down"""
    uses = set()
    if function.exits_caller:
        def own(node):
            if isinstance(node, ir.Stack) and 0 <= node.offset < cpu.current.return_address_bytes:
                return ir.Stack(node.offset - OWN_PLACE, node.bits)
            return None
        for block in function.blocks.values():
            for statement in block.statements + [block.end]:
                ir.map_statement(statement, own)
                if isinstance(statement, ir.SetStack) and 0 <= statement.offset < cpu.current.return_address_bytes:
                    statement.offset -= OWN_PLACE

    def note(node):
        if isinstance(node, ir.Stack) and node.offset < 0:
            uses.add((node.offset, node.offset + node.bits // 8))
    for block in function.blocks.values():
        for statement in block.statements + [block.end]:
            if isinstance(statement, ir.SetStack) and statement.offset < 0:
                uses.add((statement.offset, statement.offset + statement.bits // 8))
            for expression in ir.statement_expressions(statement):
                for node in ir.walk(expression):
                    note(node)
    cuts = {}    # {(first, past the last) of an access: its parts}
    for first, past in uses:
        inside = sorted({edge for use in uses for edge in use if first < edge < past
                         and any(other != (first, past) and other[0] < past and other[1] > first
                                 and any(start == other[0] and end != other[1] for start, end in uses) for other in uses)})
        edges = [first, *inside, past]
        cuts[first, past] = list(zip(edges, edges[1:]))

    def read(node):
        if not isinstance(node, ir.Stack) or node.offset >= 0:
            return None
        parts = cuts[node.offset, node.offset + node.bits // 8]
        if len(parts) == 1:
            return None
        value = None
        for first, past in parts:
            part = ir.zext(ir.Stack(first, 8 * (past - first)), node.bits)
            if past < node.offset + node.bits // 8:
                part = ir.op("shl", (part, ir.const(8 * (node.offset + node.bits // 8 - past), 8)), node.bits)
            value = part if value is None else ir.op("or", (value, part), node.bits)
        return value
    for block in function.blocks.values():
        statements = []
        for statement in block.statements:
            ir.map_statement(statement, read)
            parts = cuts[statement.offset, statement.offset + statement.bits // 8] \
                if isinstance(statement, ir.SetStack) and statement.offset < 0 else ()
            if len(parts) < 2:
                statements.append(statement)
                continue
            # (the value once: a part of it may be what the next one is worked out from)
            # (t0 of its instruction for symbols.txt's "local" lines: the lift's temporaries start at t1)
            whole = ir.Temp(f"t{getattr(statement, 'origin', 0):06X}_0_slot{-statement.offset:X}_{len(statements)}", statement.bits)
            made = [ir.SetTemp(whole, statement.value)]
            for first, past in parts:
                shift = 8 * (statement.offset + statement.bits // 8 - past)
                value = ir.op("shr", (whole, ir.const(shift, 8)), statement.bits) if shift else whole
                made.append(ir.SetStack(first, ir.trunc(value, 8 * (past - first)), 8 * (past - first)))
            for part in made:
                if hasattr(statement, "origin"):
                    part.origin = statement.origin
            statements += made
        block.statements = statements
        ir.map_statement(block.end, read)


def separate_widths(function):
    """A place of the stack 'function' uses at two widths at different times (a PUSH AF's bytes, then a PUSH HL's word)
    is a slot for each width: the words' go OWN_PLACE bytes further down. Only when every read finds what a write of
    its own place and width left; True when it did."""
    blocks = function.blocks
    uses = {}

    def slots(statement):
        return [node for expression in ir.statement_expressions(statement) for node in ir.walk(expression)
                if isinstance(node, ir.Stack) and node.offset < 0]
    for block in blocks.values():
        for statement in block.statements + [block.end]:
            for node in slots(statement):
                uses.setdefault((node.offset, node.bits), 0)
            if isinstance(statement, ir.SetStack) and statement.offset < 0:
                uses.setdefault((statement.offset, statement.bits), 0)
    covered = {}
    for offset, bits in uses:
        for byte in range(offset, offset + bits // 8):
            covered.setdefault(byte, set()).add((offset, bits))
    moved = {use for places in covered.values() if len(places) > 1 for use in places if use[1] == 16}
    if not moved:
        return False
    sound = True

    def walk(label, state, checking=False):
        nonlocal sound
        state = dict(state)
        for statement in blocks[label].statements + [blocks[label].end]:
            if checking:
                for node in slots(statement):
                    if any(state.get(byte, frozenset(("entry",))) != {(node.offset, node.bits)}
                           for byte in range(node.offset, node.offset + node.bits // 8)):
                        sound = False
            if isinstance(statement, ir.SetStack) and statement.offset < 0:
                for byte in range(statement.offset, statement.offset + statement.bits // 8):
                    state[byte] = frozenset(((statement.offset, statement.bits),))
        return state
    start = {function.entry: {byte: frozenset(("entry",)) for byte in covered}}
    pending = [function.entry]
    while pending:
        label = pending.pop()
        state = walk(label, start[label])
        for successor in blocks[label].successors():
            old = start.get(successor)
            after = state if old is None else {byte: old[byte] | state[byte] for byte in covered}
            if after != old:
                start[successor] = after
                pending.append(successor)
    for label in start:
        walk(label, start[label], True)
    if not sound:
        return False

    def read(node):
        if isinstance(node, ir.Stack) and (node.offset, node.bits) in moved:
            return ir.Stack(node.offset - OWN_PLACE, node.bits)
        return None
    for block in blocks.values():
        for statement in block.statements + [block.end]:
            ir.map_statement(statement, read)
            if isinstance(statement, ir.SetStack) and (statement.offset, statement.bits) in moved:
                statement.offset -= OWN_PLACE
    return True


def sets_sp_first(block):
    """True when the block sets SP to a constant before anything in it reads SP (RESTARTS)."""
    for statement in block.statements:
        if isinstance(statement, ir.SetReg) and statement.index == cpu.current.sp:
            return isinstance(statement.value, ir.Const)
        if any(mentions_sp(expression) for expression in ir.statement_expressions(statement)):
            return False
    return False


def link_caller_exits(functions):
    """A function that drops its own return address and returns (exits_caller: "add.w #4, SP; rsr", 001544)
    goes back past its caller, to the caller's caller; so does one that ends by jumping to such a function.
    In C it sets LEFT_CALLER on that way out, and a call of it is followed by a return when it is set (the
    caller clears it before the call): {entry: function}, rewritten in place. With IMPLICIT_RETURN_ADDRESS, where
    a function drops its return address and jumps to another (Returns.leaves), the jump is a call and a return, and
    LEFT_CALLER is set between them, whatever the other function leaves in it: the two may share it, and the other
    may use it for calls of its own (01306E's jump to 013032, 0130DC, whose loop clears it before each call of
    01306E). One that leaves its caller too would go back past two, which LEFT_CALLER cannot say (Returns.problems).
    And the return of a caller that was left clears it: it comes back to its own caller, which may look at it for
    what another of its ways, or another function of the same call, does (01306E, left by 01382E but not leaving
    013032; 04B060, left by 04B7DE, beside 04B61A in 04AF92's call)."""
    exiting = {entry for entry, function in functions.items() if getattr(function, "exits_caller", False)}
    changed = True
    while changed:
        changed = False
        for entry, function in functions.items():
            if entry not in exiting and any(isinstance(block.end, ir.TailCall) and block.end.target & 0xFFFFFF in exiting
                                            for block in function.blocks.values()):
                exiting.add(entry)
                changed = True
    for function in functions.values():
        for block in function.blocks.values():
            if getattr(block.end, "leaves_caller", False):
                origin = getattr(block.end, "origin", None)
                if isinstance(block.end, ir.TailCall):
                    call = ir.Call(target=block.end.target)
                    call.origin = origin
                    block.statements.append(call)
                    block.end = ir.Return()
                    block.end.origin = origin
                    block.end.leaves_caller = True
                leave = ir.SetReg(LEFT_CALLER, ir.const(1))
                leave.origin = origin
                block.statements.append(leave)

    def targets(call):
        return [call.target] if call.target is not None else list(call.choices)

    for function in functions.values():
        pending = list(function.blocks)
        while pending:
            label = pending.pop()
            block = function.blocks[label]
            found = next((index for index, statement in enumerate(block.statements) if isinstance(statement, ir.Call)
                          and any(target & 0xFFFFFF in exiting for target in targets(statement))), None)
            if found is None:
                continue
            call = block.statements[found]
            origin = getattr(call, "origin", None)
            rest = type(block)(("after", label, found), block.statements[found + 1:], block.end)
            back = type(block)(("left", label, found), [], ir.Return())
            back.end.origin = origin
            if IMPLICIT_RETURN_ADDRESS and getattr(function, "memory_stack", False) and not any(
                    getattr(functions.get(target & 0xFFFFFF), "memory_stack", False) for target in targets(call)):
                # (a stack in memory whose room for the return address a callee that kept its own in slots has
                # not taken: the return takes it, as follow_memory_stack's do; one that kept it in memory has)
                taken = moved_sp(cpu.current.return_address_bytes, MEMORY_SP)
                taken.origin = origin
                back.statements.append(taken)
            if IMPLICIT_RETURN_ADDRESS:
                stays = ir.SetReg(LEFT_CALLER, ir.const(0))
                stays.origin = origin
                back.statements.append(stays)
            clear = ir.SetReg(LEFT_CALLER, ir.const(0))
            clear.origin = origin
            block.statements = block.statements[:found] + [clear, call]
            block.end = ir.Branch(ir.op("ne", (ir.Reg(LEFT_CALLER), ir.const(0)), 1), back.label, rest.label)
            block.end.origin = origin
            function.blocks[rest.label] = rest
            function.blocks[back.label] = back
            pending.append(rest.label)
    return exiting


def leftovers(function):
    """Statements that still read or set SP after analyse()."""
    found = []
    for block in function.blocks.values():
        for statement in block.statements + [block.end]:
            if isinstance(statement, ir.SetReg) and statement.index == cpu.current.sp:
                found.append(statement)
            elif any(mentions_sp(expression) for expression in ir.statement_expressions(statement)):
                found.append(statement)
    return found
