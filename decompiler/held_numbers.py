"""
Name:        held_numbers.py
Description: the reads of a register some functions keep one number in all along, as the number (memory.HELD_NUMBERS)
Version:     0.1.0
Created:     12-12-2026
Modified:    12-12-2026
Author:      Sebastian Toyos

A few functions set a register to one address of the board's and read it on through the calls they make, as the place
what they reach is at a displacement from (OutRunners' network check: R12, the link board at 800000). The register is
one the functions they call may write in some other use of theirs, so no analysis proves it keeps the number; that it
does is what the profile's line says, with why.

What is proved here is the rest: forward over each of those functions, the register holds the number after it is set to
it and no longer after any other write of the function's own; a function starts with it where every call of it, from any
function, is made with the register holding it (the largest set of those that agrees with itself). Each read where the
register holds the number is the number; one of those functions that has none stops the decompile.

This runs before the data flow is worked out, so that what the functions take and hand back is without the register. A
read through the register is now one of a device's place, whose temporary stays a variable: in these functions it goes
straight into the statement after it (expressions.read_next).
"""
from v60 import ir

from . import expressions


def rewrite(functions, held):
    """Rewrites the functions 'held' names ('functions': entry -> Function; 'held': register -> (number, names))."""
    for register, (number, names) in sorted(held.items()):
        chosen = {entry: function for entry, function in functions.items() if function.name in names}
        for name in sorted(set(names) - {function.name for function in chosen.values()}):
            raise SystemExit(f"HELD_NUMBERS: {name}: no such function")
        calls = {entry: [(other, statement) for other, function in functions.items()
                         for statement in _statements(function) if _reaches(statement, entry)] for entry in chosen}
        start = {entry: bool(calls[entry]) for entry in chosen}
        while True:
            at = {}    # id(statement) -> whether the register holds the number where it runs
            for entry, function in chosen.items():
                at.update(_forward(function, register, number, start[entry]))
            agreed = {entry: start[entry] and all(at.get(id(statement), False) for _other, statement in calls[entry])
                      for entry in chosen}
            if agreed == start:
                break
            start = agreed
        for _entry, function in sorted(chosen.items()):
            expressions.DEVICE_READS_INLINE.add(function.name)
            if not sum(_replace(statement, register, number) for statement in _statements(function)
                       if at.get(id(statement))):
                raise SystemExit(f"HELD_NUMBERS: {function.name} reads no R{register} where it holds {number:X}")


def _statements(function):
    for block in function.blocks.values():
        yield from block.statements
        if block.end is not None:
            yield block.end


def _reaches(statement, entry):
    return isinstance(statement, (ir.Call, ir.TailCall)) and (
        getattr(statement, "target", None) == entry or entry in (getattr(statement, "choices", None) or ()))


def _forward(function, register, number, start):
    """{id(statement): True where the register holds the number when it runs}, coming in with it or not ('start')."""
    before, found = {function.entry: start}, {}
    pending = [function.entry]
    while pending:
        label = pending.pop()
        block, holds = function.blocks[label], before[label]
        for statement in block.statements + ([block.end] if block.end is not None else []):
            found[id(statement)] = holds
            if isinstance(statement, ir.SetReg) and statement.index == register:
                holds = isinstance(statement.value, ir.Const) and statement.value.value & 0xFFFFFFFF == number
        for successor in block.successors():
            if successor in function.blocks and (successor not in before or before[successor] and not holds):
                before[successor] = holds
                pending.append(successor)
    return found


def _replace(statement, register, number):
    """The reads of the register in 'statement' as the number, a displacement from it added; how many."""
    reads = []

    def change(node):
        if isinstance(node, ir.Reg) and node.index == register and node.bits == 32:
            reads.append(node)
            return ir.Const(number, 32)
        if reads and isinstance(node, ir.Op) and node.name == "add" and node.bits == 32 \
                and all(isinstance(arg, ir.Const) for arg in node.args):
            return ir.Const(sum(arg.value for arg in node.args) & 0xFFFFFFFF, 32)
        return None
    ir.map_statement(statement, change)
    return len(reads)
