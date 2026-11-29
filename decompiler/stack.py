"""
Name:        stack.py
Description: follows the V60 stack pointer through each function and turns stack memory into slots
Version:     0.1.0
Created:     11-10-2026
Modified:    20-10-2026
Author:      Sebastian Toyos

The game passes nothing on the stack: it saves registers there (PUSH, PUSHM) and the V60 keeps return
addresses there. Knowing how far SP is from where it stood when the function started, every push,
pop and [SP] access becomes a numbered slot (ir.Stack / ir.SetStack) that data flow treats like a
register, and SP itself drops out. Slot 0 holds the caller's return address. A call leaves SP where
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


def slot_reader(sp):
    """A rebuild() change that turns reads of stack memory into slots."""
    def change(node):
        if isinstance(node, ir.Load):
            offset = offset_of(node.address, sp)
            if offset is not None:
                return ir.Stack(offset, node.bits)
        return None
    return change


def mentions_sp(expression):
    return any(isinstance(node, ir.Reg) and node.index == cpu.current.sp for node in ir.walk(expression))


def analyse(function):
    """Rewrites 'function' in place; returns the SP offset at the start of each block. A function whose
    stack addresses serve as values (an address into the frame handed on, SP set to a register that walked
    the frame) keeps its stack in memory instead: SP becomes MEMORY_SP, a register the whole program
    shares, and pushes, pops and [SP] accesses go to memory, as on the V60 (code the game never calls is
    all that does it)."""
    if MEMORY_SP not in cpu.current.registers:
        return slots(function)
    saved = copy.deepcopy(function.blocks)
    try:
        found = slots(function)
        if not leftovers(function):
            return found
    except StackError:
        pass
    function.blocks = saved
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


def slots(function):
    """The stack as slots: see analyse()."""
    function.exits_caller = False
    stacks = 0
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
                offset = offset_of(statement.address, sp)
                if offset is not None:
                    value = ir.rebuild(statement.value, slot_reader(sp))
                    slot = ir.SetStack(offset, value, statement.bits)
                    if hasattr(statement, "origin"):
                        slot.origin = statement.origin    # the instruction that stores it ("local" lines)
                    statements.append(slot)
                    continue
            ir.map_statement(statement, slot_reader(sp))
            statements.append(statement)
        block.statements = statements
        ir.map_statement(block.end, slot_reader(sp))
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
