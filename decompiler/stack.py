"""
Name:        stack.py
Description: follows the V60 stack pointer through each function and turns stack memory into slots
Version:     0.2.1
Created:     11-10-2026
Modified:    10-12-2026
Author:      Sebastian Toyos

The game passes nothing on the stack: it saves registers there (PUSH, PUSHM) and the V60 keeps return
addresses there. Knowing how far SP is from where it stood when the function started, every push,
pop and [SP] access becomes a numbered slot (ir.Stack / ir.SetStack) that data flow treats like a
register, and SP itself drops out. A frontend that asks for it (analyse's 'addresses': the x86's, whose
compiled C hands the addresses of its locals on) gets a function whose stack addresses serve as values
lifted too: its slots as ever, each address an ir.Op FRAME_ADDRESS of its offset, which the frontend
turns into a place in memory for the slots those addresses reach. Slot 0 holds the caller's return address. A call leaves SP where
it was. Code that sets SP to an address of its own (boot) starts a new stack there. A function that
drops its own return address before returning (add.w #4, SP; rsr) returns from its caller as well:
link_caller_exits makes its callers return too.
"""
import copy

from v60 import ir

from . import cpu

NEW_STACK = -0x100000    # slot offsets after code sets SP itself: far from anything the caller's stack holds
MEMORY_SP = 32           # the register SP becomes in a function whose stack stays in memory (V60 only)
# how many return addresses a function may drop before it returns (its caller's, its caller's caller's...): a game's
# program that drops two (a Z80 sound driver's "pop af; pop af; ret") sets 2
MAX_LEAVE = 1
# a caller that returns because its callee went back past it counts LEFT_CALLER down as it does, so that what is
# left for its own caller is what the callee asked for (off: it is left as it was, which a caller that checks it
# after another call could take for its own; a Z80 sound driver's event reader, its main loop)
COUNT_LEFT_CALLER = False
LEFT_CALLER = 33         # a register the V60 does not have: set when the function just called returned for
                         # its caller too (link_caller_exits)
FRAME_ADDRESS = "frame_address"   # an ir.Op: the address of the stack slot at its offset (analyse's 'addresses')
# a temporary that holds a stack address is followed in the loads and stores that go through it too, not only where
# SP itself is read: a pop whose value an operation reads (the TLCS-900/H's "SUB BC,(XSP+)", lifted as "t = SP;
# SP = t + 2" and a load at t) is the slot's read, and the function's stack can be C variables (off: such a function's
# stack stays in memory, as before)
TEMP_ADDRESSES = False


class StackError(Exception):
    pass


def aligns(amount, bits):
    """True if the constant 'amount' is the mask of an alignment to 2 bytes up to a page: ~1, ~3, ~7... ~4095."""
    full = (1 << bits) - 1
    low = ~amount.value & full
    return low in (1, 3, 7, 15, 31, 63, 127, 255, 511, 1023, 2047, 4095)


def offset_of(expression, sp, temps=None, regs=None):
    """The stack offset 'expression' computes when SP is 'sp' bytes from the start, or None.
    'temps' maps temporaries already known to hold stack addresses to their offsets; 'regs' the registers
    that do (cpu.Profile.frame_registers: "mov ebp, esp"). Where the profile says the code aligns SP
    ("and esp, -8", aligned_sp), an alignment of a stack address leaves its offset as it was: the code that
    follows reaches the frame from the new SP and the arguments from the frame pointer, never by how far
    apart they stand."""
    bits = cpu.current.address_bits
    if isinstance(expression, ir.Reg):
        if expression.index == cpu.current.sp:
            return sp
        return regs.get(expression.index) if regs else None
    if isinstance(expression, ir.Temp) and temps:
        return temps.get(expression.name)
    if isinstance(expression, ir.Op) and expression.name in ("add", "sub") and expression.bits == bits:
        base, amount = expression.args
        if isinstance(amount, ir.Const):
            inner = offset_of(base, sp, temps, regs)
            if inner is not None:
                delta = amount.value if amount.value < 1 << (bits - 1) else amount.value - (1 << bits)
                return inner + delta if expression.name == "add" else inner - delta
    if cpu.current.aligned_sp and isinstance(expression, ir.Op) and expression.name == "and" \
            and expression.bits == bits and isinstance(expression.args[1], ir.Const) \
            and aligns(expression.args[1], bits):
        return offset_of(expression.args[0], sp, temps, regs)
    if regs and isinstance(expression, ir.Load) and expression.bits == bits:
        # a stack address put away in a slot ("push ebp") and taken back ("pop ebp"): the slot's key in 'regs'
        place = offset_of(expression.address, sp, temps, regs)
        if place is not None:
            return regs.get(("s", place))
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


def slot_reader(sp, temps=None, regs=None):
    """A rebuild() change that turns reads of stack memory into slots."""
    def change(node):
        if isinstance(node, ir.Load):
            offset = offset_of(node.address, sp, temps, regs)
            if offset is not None:
                return ir.Stack(offset, node.bits)
        return None
    return change


def frame_reader(sp, regs):
    """A map_statement change for the frame registers (cpu.Profile.frame_registers) read as values, not
    to reach a slot: the stack address they hold, written from SP as SP stands now. What reads them so is
    an address of the frame handed on ("lea eax, [ebp - 8]"), which analyse's 'addresses' follows like
    any other."""
    bits = cpu.current.address_bits

    def change(node):
        if isinstance(node, ir.Reg) and node.index in regs:
            delta = regs[node.index] - sp
            sp_reg = ir.Reg(cpu.current.sp, bits)
            return sp_reg if delta == 0 else ir.op("add", (sp_reg, ir.const(delta & ((1 << bits) - 1))), bits)
        return None
    return change


def mentions_sp(expression):
    return any(isinstance(node, ir.Reg) and node.index == cpu.current.sp for node in ir.walk(expression))


def analyse(function, addresses=False):
    """Rewrites 'function' in place; returns the SP offset at the start of each block. A function whose
    stack addresses serve as values (an address into the frame handed on, SP set to a register that walked
    the frame) keeps its stack in memory instead: SP becomes MEMORY_SP, a register the whole program
    shares, and pushes, pops and [SP] accesses go to memory, as on the V60. With 'addresses', one whose
    SP is known everywhere and serves only as such addresses (a local's handed to a callee: "lea ecx,
    [esp+8]") has its slots all the same, each address an ir.Op FRAME_ADDRESS of the slot's offset, and
    their offsets in function.frame_addresses: the frontend keeps the slots they reach in memory
    (tools/x86/arguments.py). Without it, or where that fails, the stack stays in memory as before."""
    if MEMORY_SP not in cpu.current.registers:
        return slots(function)
    saved = copy.deepcopy(function.blocks)
    function.frame_addresses = set()
    # (the frame registers followed first; where that leaves the function's stack in memory, a register that is
    # a frame pointer in one place and a pointer in another, once more with the registers as the code's own)
    for followed in ([cpu.current.frame_registers, ()] if cpu.current.frame_registers else [()]):
        try:
            found = slots(function, None, followed)
            if not leftovers(function):
                return found
            if addresses:
                function.blocks = copy.deepcopy(saved)
                taken = set()
                found = slots(function, taken, followed)
                if not leftovers(function) and taken:
                    function.frame_addresses = taken
                    return found
        except StackError:
            pass
        function.frame_addresses = set()
        retry = bool(followed) and bool(getattr(function, "frame_registers_followed", None))
        function.blocks = copy.deepcopy(saved) if retry else saved
        if not retry:
            break
    function.exits_caller = False
    function.memory_stack = True

    def change(node):
        if isinstance(node, ir.Reg) and node.index == cpu.current.sp:
            return ir.Reg(MEMORY_SP, node.bits)
        return None
    for block in function.blocks.values():
        for index, statement in enumerate(block.statements):
            if isinstance(statement, ir.SetReg) and statement.index == cpu.current.sp:
                block.statements[index] = statement = ir.SetReg(MEMORY_SP, statement.value)
            ir.map_statement(statement, change)
        ir.map_statement(block.end, change)
    return {label: 0 for label in function.blocks}


def frame_values(node, sp, temps, taken, regs=None):
    """'node' with every stack address in it, the largest part that is one (SP or a temporary that holds
    one, moved by a constant), a FRAME_ADDRESS of its offset, which goes into 'taken'. An address moved by
    an index and a constant ([esp + eax*4 + 8]) takes the constant into the slot's offset."""
    bits = cpu.current.address_bits
    offset = offset_of(node, sp, temps, regs)
    if offset is not None:
        taken.add(offset)
        return ir.op(FRAME_ADDRESS, (ir.const(offset & 0xFFFFFFFF),), bits)
    if isinstance(node, ir.Op) and node.name == "add" and node.bits == bits and isinstance(node.args[1], ir.Const) \
            and isinstance(node.args[0], ir.Op) and node.args[0].name == "add" and node.args[0].bits == bits:
        for base, index in (node.args[0].args, node.args[0].args[::-1]):
            if offset_of(base, sp, temps, regs) is not None:
                moved = frame_values(ir.op("add", (base, node.args[1]), bits), sp, temps, taken, regs)
                return ir.op("add", (moved, frame_values(index, sp, temps, taken, regs)), bits)
    if isinstance(node, ir.Load):
        address = frame_values(node.address, sp, temps, taken, regs)
        return node if address is node.address else ir.Load(address, node.bits)
    if isinstance(node, ir.Op):
        args = tuple(frame_values(arg, sp, temps, taken, regs) for arg in node.args)
        return node if all(new is old for new, old in zip(args, node.args)) else ir.Op(node.name, args, node.bits)
    return node


def frame_statement(statement, sp, temps, taken, regs=None):
    """frame_values() over what 'statement' reads, in place; but for the flags, which those of "add esp, 8"
    set from a stack address no one uses: they keep the marker slots() leaves."""
    if isinstance(statement, ir.SetFlag):
        return
    if not any(mentions_sp(expression) or any(isinstance(node, ir.Temp) and node.name in temps
                                              for node in ir.walk(expression))
               for expression in ir.statement_expressions(statement)):
        return
    if isinstance(statement, (ir.SetTemp, ir.SetReg, ir.SetStack)):
        statement.value = frame_values(statement.value, sp, temps, taken, regs)
    elif isinstance(statement, ir.Store):
        statement.address = frame_values(statement.address, sp, temps, taken, regs)
        statement.value = frame_values(statement.value, sp, temps, taken, regs)
    elif isinstance(statement, ir.Effect):
        statement.args = tuple(frame_values(arg, sp, temps, taken, regs) for arg in statement.args)
    elif isinstance(statement, ir.Call) and statement.address is not None:
        statement.address = frame_values(statement.address, sp, temps, taken, regs)
    elif isinstance(statement, ir.Branch):
        statement.condition = frame_values(statement.condition, sp, temps, taken, regs)
    elif isinstance(statement, (ir.Switch, ir.ComputedJump)):
        statement.address = frame_values(statement.address, sp, temps, taken, regs)


def slots(function, taken=None, frame_registers=None):
    """The stack as slots: see analyse(). 'taken': a set, for the offsets of the stack addresses that
    serve as values (analyse's 'addresses'), which become FRAME_ADDRESS ops; None, as they always were.
    'frame_registers': the registers followed as frame pointers (the profile's, when None)."""
    function.exits_caller = False
    stacks = 0
    start = {function.entry: 0}
    pending = [function.entry]
    done = set()
    if frame_registers is None:
        frame_registers = cpu.current.frame_registers
    function.frame_registers_followed = set()
    start_regs = {function.entry: {}}    # the frame registers that hold a stack address as a block starts: {register: offset}
    while pending:
        label = pending.pop()
        if label in done:
            continue
        done.add(label)
        block = function.blocks[label]
        sp = start[label]
        statements = []
        temps = {}
        regs = dict(start_regs[label])
        known = temps if taken is not None or TEMP_ADDRESSES else None    # stack temporaries followed in addresses too
        for statement in block.statements:
            if isinstance(statement, ir.SetTemp):
                offset = offset_of(statement.value, sp, temps, regs)
                if offset is not None:
                    # a stack address held for a moment: followed as an offset, the temporary goes away
                    temps[statement.temp.name] = offset
                    continue
            if isinstance(statement, ir.SetReg) and statement.index in frame_registers:
                offset = offset_of(statement.value, sp, temps, regs)
                if offset is not None:
                    # the register takes a stack address as a frame pointer ("mov ebp, esp"): followed as an
                    # offset while it holds it, the register goes away (its reads are the stack's)
                    regs[statement.index] = offset
                    function.frame_registers_followed.add(statement.index)
                    continue
                regs.pop(statement.index, None)
            if isinstance(statement, ir.SetReg) and statement.index == cpu.current.sp:
                new = offset_of(statement.value, sp, temps, regs)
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
                offset = offset_of(statement.address, sp, known, regs)
                if offset is not None:
                    if frame_registers:
                        # (a stack address put away in the slot is kept in 'regs' under ("s", offset), for the
                        # load that takes it back; any other value there leaves it)
                        held = offset_of(statement.value, sp, temps, regs) \
                            if statement.bits == cpu.current.address_bits else None
                        if held is not None:
                            regs[("s", offset)] = held
                        else:
                            regs.pop(("s", offset), None)
                    value = ir.rebuild(statement.value, slot_reader(sp, known, regs))
                    if regs:
                        value = ir.rebuild(value, frame_reader(sp, regs))
                    slot = ir.SetStack(offset, value, statement.bits)
                    if hasattr(statement, "origin"):
                        slot.origin = statement.origin    # the instruction that stores it ("local" lines)
                    if taken is not None:
                        frame_statement(slot, sp, temps, taken, regs)
                        slot.at_sp = offset == sp       # a push (or a store where SP stands), not a local
                    statements.append(slot)
                    continue
            ir.map_statement(statement, slot_reader(sp, known, regs))
            if regs:
                ir.map_statement(statement, frame_reader(sp, regs))
            if taken is not None:
                frame_statement(statement, sp, temps, taken, regs)
            statements.append(statement)
        block.statements = statements
        ir.map_statement(block.end, slot_reader(sp, known, regs))
        if regs:
            ir.map_statement(block.end, frame_reader(sp, regs))
        if taken is not None:
            frame_statement(block.end, sp, temps, taken, regs)
        # a stack address that still serves as a value (the flags of "add.w #4, SP") has none in C: it
        # becomes a marker the C writer refuses, so it has to turn out unused
        def opaque(node):
            if isinstance(node, ir.Temp) and node.name in temps:
                return ir.op("stack_address", (ir.const(temps[node.name] & 0xFFFFFFFF),), cpu.current.address_bits)
            return None
        for statement in statements + [block.end]:
            ir.map_statement(statement, opaque)
        if isinstance(block.end, ir.Return) and sp > 0 and sp % cpu.current.return_address_bytes == 0 \
                and sp // cpu.current.return_address_bytes <= MAX_LEAVE:
            function.exits_caller = True
            block.end.leaves_caller = sp // cpu.current.return_address_bytes    # (1: past its caller)
        elif isinstance(block.end, (ir.Return, ir.InterruptReturn)) and sp != 0 and sp != NEW_STACK * stacks:
            # (code that set up a stack of its own may hand over to its caller with that stack in place: the
            # Z80's reset gives the board its main loop)
            raise StackError(f"{function.name}: returns with SP {sp:+d} from where it started")
        for successor in block.successors():
            if successor in start_regs and start_regs[successor] != regs and successor in start and start[successor] == sp:
                raise StackError(f"{function.name}: the frame registers {start_regs[successor]} and {regs} meet at {successor}")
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
            start_regs[successor] = dict(regs)
            pending.append(successor)
    return start


def link_caller_exits(functions):
    """A function that drops its own return address and returns (exits_caller: "add.w #4, SP; rsr", 001544)
    goes back past its caller, to the caller's caller; so does one that ends by jumping to such a function.
    In C it sets LEFT_CALLER on that way out, and a call of it is followed by a return when it is set (the
    caller clears it before the call): {entry: function}, rewritten in place."""
    def targets(call):
        return [call.target] if call.target is not None else list(call.choices)

    # how many callers each function may go back past: its own ways out, a tail call's target's, and one fewer
    # than a callee's that goes back past more than its caller (MAX_LEAVE)
    levels = {}
    for entry, function in functions.items():
        found = [int(block.end.leaves_caller) for block in function.blocks.values()
                 if getattr(block.end, "leaves_caller", False)]
        if found:
            levels[entry] = max(found)
    changed = True
    while changed:
        changed = False
        for entry, function in functions.items():
            reached = levels.get(entry, 0)
            for block in function.blocks.values():
                if isinstance(block.end, ir.TailCall):
                    reached = max(reached, levels.get(block.end.target & 0xFFFFFF, 0))
                for statement in block.statements:
                    if isinstance(statement, ir.Call):
                        reached = max(reached, max((levels.get(target & 0xFFFFFF, 0) for target in targets(statement)),
                                                   default=0) - 1)
            if reached > levels.get(entry, 0):
                levels[entry] = reached
                changed = True
    exiting = set(levels)
    for function in functions.values():
        for block in function.blocks.values():
            if getattr(block.end, "leaves_caller", False):
                leave = ir.SetReg(LEFT_CALLER, ir.const(int(block.end.leaves_caller)))
                leave.origin = getattr(block.end, "origin", None)
                block.statements.append(leave)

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
            # (a callee that may go back past more callers than this one: one fewer to go when this one returns)
            deeper = COUNT_LEFT_CALLER or max(levels.get(target & 0xFFFFFF, 0) for target in targets(call)) > 1
            back = type(block)(("left", label, found),
                               [ir.SetReg(LEFT_CALLER, ir.op("sub", (ir.Reg(LEFT_CALLER), ir.const(1)), 32))] if deeper else [],
                               ir.Return())
            back.end.origin = origin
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
