"""
Name:        register_constants.py
Description: registers the whole program shares whose value, or whose high half, the code never changes: no global
             of the C (memory.REGISTER_ADDRESSES, memory.REGISTER_ZERO_HIGH)
Version:     0.1.0
Created:     22-12-2026
Modified:    22-12-2026
Author:      Sebastian Toyos

Runs on the IR before the data flow, on registers the profile leaves out of signatures.CONTEXT.

REGISTER_ADDRESSES {register: (address, {function: other register})}: every write of the register is that address
(SegaSonic's R21, the free objects' stack), but in the functions named, which keep a value of their own in it (the
CRC's count of bytes): theirs is register 'other', which they do not use, and every other read is the address. The
decompile stops if a read can come after one of those functions with no write of the address between.

REGISTER_ZERO_HIGH: a register that starts at 0 and whose writes are its low halfword, or a whole value with the
high half 0 (SegaSonic's R26, what the string moves fill with): each halfword write is a write of the whole register,
so no function reads it to keep the other half.
"""
from v60 import ir

from . import cpu
from . import dataflow
from . import memory

SET, CHANGED = "set", "changed"


def reads(statement, register):
    return any(isinstance(node, ir.Reg) and node.index == register
               for expression in ir.statement_expressions(statement) for node in ir.walk(expression))


def temporaries(block):
    return {statement.temp.name: statement.value for statement in block.statements if isinstance(statement, ir.SetTemp)}


def known(value, temps):
    while isinstance(value, ir.Temp) and value.name in temps:
        value = temps[value.name]
    if isinstance(value, ir.Op) and value.name in ("add", "sub"):    # (a place from the variables' base, R25)
        left, right = (known(arg, temps) for arg in value.args)
        if isinstance(left, ir.Const) and isinstance(right, ir.Const):
            total = left.value + right.value if value.name == "add" else left.value - right.value
            return ir.Const(total & 0xFFFFFFFF, value.bits)
    return value


def restores(value, temps):
    """True for a value popped from the stack (an interrupt handler's end)."""
    return isinstance(known(value, temps), ir.Stack)


def high_half_zero(value, temps):
    value = known(value, temps)
    if isinstance(value, ir.Const):
        return not value.value & 0xFFFF0000
    return isinstance(value, ir.Op) and value.name == "zext" and value.args[0].bits <= 16


def drop_saves(built, register):
    """Takes out an interrupt handler's push of the register and its pop: nothing is left for them to keep, and the
    push would make everything that waits for the interrupt take the register."""
    for function in built.values():
        if not any(isinstance(block.end, ir.InterruptReturn) for block in function.blocks.values()):
            continue
        for block in function.blocks.values():
            temps = temporaries(block)
            block.statements = [statement for statement in block.statements
                                if not (isinstance(statement, ir.SetStack) and statement.value == ir.Reg(register, 32)
                                        or isinstance(statement, ir.SetReg) and statement.index == register
                                        and restores(statement.value, temps))]


def zero_high(built, names, register):
    drop_saves(built, register)
    for function in built.values():
        for block in function.blocks.values():
            temps = temporaries(block)
            held = {}      # register -> what the block last put there
            for statement in block.statements:
                if isinstance(statement, ir.SetReg) and statement.index != register:
                    held[statement.index] = known(statement.value, temps)
                if not isinstance(statement, ir.SetReg) or statement.index != register:
                    continue
                value = known(statement.value, temps)
                if isinstance(value, ir.Reg) and value.index in held:    # (mov.w R18, R26, R18 just cleared)
                    value = held[value.index]
                parts, rest, keep = dataflow.partial_write(statement)
                if keep == 0xFFFF0000 and high_half_zero(rest, temps):
                    statement.value = rest
                elif isinstance(value, ir.Op) and value.name == "and" and value.args[0] == ir.Reg(register, 32) \
                        and value.args[1] == ir.Const(0xFFFF0000, 32):
                    statement.value = ir.Const(0, 32)
                elif not high_half_zero(value, temps) and not restores(value, temps):
                    raise SystemExit(f"REGISTER_ZERO_HIGH: {names.get(function.entry)} writes R{register} with "
                                     f"{value}")


def check_order(built, names, flow, register, own, reset):
    """Stops the decompile where a read of the register, from the reset on, may find the value one of the 'own'
    functions left: forward over the call graph, each function from each state it is entered in."""
    entries = {names.get(entry): entry for entry in built}
    dirty = {entries[name] for name in own}
    out = {}        # (entry, state at its start) -> the states it may end in
    faults = set()

    def ends(entry, state):
        return out.setdefault((entry, state), set())

    def walk(entry, state):
        if entry in dirty:
            return {CHANGED}
        function = built[entry]
        before = {function.entry: {state}}
        work, result = [function.entry], set()
        while work:
            label = work.pop()
            states = set(before[label])
            block = function.blocks[label]
            for statement in block.statements + [block.end]:
                if reads(statement, register) and CHANGED in states \
                        and not isinstance(statement, ir.SetStack):
                    faults.add(names.get(entry))
                if isinstance(statement, ir.SetReg) and statement.index == register:
                    states = {SET}
                elif isinstance(statement, (ir.Call, ir.TailCall)):
                    targets = flow.call_targets(statement) if isinstance(statement, ir.Call) \
                        else [statement.target & 0xFFFFFF]
                    states = set().union(*[ends(target, each) for target in targets if target in built
                                           for each in states]) if targets else states
                    if isinstance(statement, ir.TailCall):
                        result |= states
            if isinstance(block.end, ir.Return):
                result |= states
            for successor in block.successors():
                if not states <= before.get(successor, set()):
                    before[successor] = before.get(successor, set()) | states
                    work.append(successor)
        return result

    ends(reset, CHANGED)
    changed = True
    while changed:
        changed = False
        count = len(out)
        for key in sorted(out):
            found = walk(*key)
            if not found <= out[key]:
                out[key] |= found
                changed = True
        changed = changed or len(out) != count
    if faults:
        raise SystemExit(f"REGISTER_ADDRESSES: R{register} is read after {sorted(own)} with no write of the address "
                         f"between, in {sorted(faults)}")


def address(built, names, register, value, own):
    """Every read of the register is 'value' and its writes of it go; the functions of 'own' take another."""
    entries = {names.get(entry): entry for entry in built}
    for name, other in own.items():
        function = built[entries[name]]
        for block in function.blocks.values():
            for statement in block.statements + [block.end]:
                if isinstance(statement, ir.SetReg) and statement.index == other or reads(statement, other):
                    raise SystemExit(f"REGISTER_ADDRESSES: {name} uses R{other}")
        for block in function.blocks.values():
            for statement in block.statements + [block.end]:
                if isinstance(statement, ir.SetReg) and statement.index == register:
                    statement.index = other
                ir.map_statement(statement, lambda node, other=other: ir.Reg(other, node.bits)
                                 if isinstance(node, ir.Reg) and node.index == register else None)
    drop_saves(built, register)
    for entry, function in built.items():
        for block in function.blocks.values():
            temps = temporaries(block)
            kept = []
            for statement in block.statements:
                if isinstance(statement, ir.SetReg) and statement.index == register:
                    if known(statement.value, temps) != ir.Const(value, 32) and not restores(statement.value, temps):
                        raise SystemExit(f"REGISTER_ADDRESSES: {names.get(entry)} writes R{register} with "
                                         f"{known(statement.value, temps)}")
                    continue
                ir.map_statement(statement, lambda node: ir.Const(value, node.bits)
                                 if isinstance(node, ir.Reg) and node.index == register else None)
                kept.append(statement)
            block.statements = kept
            ir.map_statement(block.end, lambda node: ir.Const(value, node.bits)
                             if isinstance(node, ir.Reg) and node.index == register else None)


def rewrite(program, built, interrupts, context, reset):
    """In place, once (analyse_after_stack runs again where it finds more code)."""
    if not (memory.REGISTER_ADDRESSES or memory.REGISTER_ZERO_HIGH) \
            or all(getattr(function, "register_constants", False) for function in built.values()):
        return
    for register in sorted(set(memory.REGISTER_ADDRESSES) | set(memory.REGISTER_ZERO_HIGH)):
        if register in context:
            raise SystemExit(f"REGISTER_ADDRESSES, REGISTER_ZERO_HIGH: R{register} is still in signatures.CONTEXT")
    flow = dataflow.Program(built, program.analysis, interrupts, context)
    cpu.current.variable_names.update(memory.REGISTER_NAMES)
    cpu.current.register_names.update(memory.REGISTER_NAMES)
    for register, (value, own) in sorted(memory.REGISTER_ADDRESSES.items()):
        check_order(built, program.names, flow, register, own, reset)
        address(built, program.names, register, value, own)
    for register in sorted(memory.REGISTER_ZERO_HIGH):
        zero_high(built, program.names, register)
    for function in built.values():
        function.register_constants = True
