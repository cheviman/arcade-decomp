"""
Name:        closed_lists.py
Description: the walk of a list of links closed by 0, whose last record lies after it, as the walk of the pointers the
             game's loader makes of the list
Version:     0.1.0
Created:     01-12-2026
Modified:    01-12-2026
Author:      Sebastian Toyos

A list of links closed by 0 may have one more record of the kind its links lead to right after the 0 (symbols.txt's
elements ... closed: OutRunners' lines of traffic, the records of the vehicles behind the leader, then the leader's
own). Where the records before such a list are native (memory.ROM_LINK_RECORDS), the list is an array of pointers: the
links', a NULL, then the one to that last record. The original's register is at the record itself once it has read
the 0; the C's pointer is at the array's last element, which is the pointer to the record.

rewrite() finds the one way a walk of such a list ends: a block that reads the link the register is at, moves the
register by one and tests the link for 0, with nothing else done to either of them, and the block it goes to on 0,
which nothing else goes to. There the link is 0, so the block starts by giving its register that number (the variable
that held the pointers ends with the walk, and code that runs later reads a 0 where the original left one), and what
the block does with the place past the 0 it does with the pointer read there. Anything else done past the 0 stops
the decompile, as does a walk that ends in some other way.
"""
from v60 import ir

from . import pointers


def walkers(function, site_hints):
    """{register: the kind of the list} of the registers symbols.txt's local lines say walk a closed list."""
    found = {}
    for block in function.blocks.values():
        for statement in block.statements:
            if isinstance(statement, ir.SetReg):
                kind = site_hints.get((getattr(statement, "origin", None), statement.index))
                if kind is not None and kind[0] in pointers.CLOSED_LISTS and kind[1] == 0:
                    found[statement.index] = kind[0]
    return found


def tested(condition):
    """(the register, whether the condition holds for 0) where 'condition' tests a whole register for 0; else None."""
    if isinstance(condition, ir.Op) and condition.name in ("eq", "ne") and condition.args[1] == ir.Const(0, 32) \
            and isinstance(condition.args[0], ir.Reg) and condition.args[0].bits == 32:
        return condition.args[0].index, condition.name == "eq"
    return None


def mentions(statement, index):
    """True when 'statement' reads or writes register 'index'."""
    if isinstance(statement, ir.SetReg) and statement.index == index:
        return True
    return any(isinstance(node, ir.Reg) and node.index == index
               for expression in ir.statement_expressions(statement) for node in ir.walk(expression))


def rewrite(functions, names, signatures, site_hints):
    """Rewrites the functions that walk a list of pointers.CLOSED_LISTS ('site_hints': (instruction address, register)
    -> the kind symbols.txt says it points at)."""
    for entry, function in functions.items():
        for walker in walkers(function, site_hints):
            closing(function, names[entry], signatures, walker)


def closing(function, name, signatures, walker):
    """Rewrites the end of the walk of register 'walker'."""
    def refuse(text):
        raise SystemExit(f"ROM_LINK_RECORDS: {name}: R{walker} walks a closed list {text}")

    ends = []
    for label, block in function.blocks.items():
        found = tested(block.end.condition) if isinstance(block.end, ir.Branch) else None
        if found is None:
            continue
        link, zero = found
        used = [statement for statement in block.statements if mentions(statement, walker) or mentions(statement, link)]
        if len(used) == 2 and all(isinstance(statement, ir.SetReg) for statement in used) \
                and (used[0].index, used[0].value) == (link, ir.Load(ir.Reg(walker), 32)) \
                and (used[1].index, used[1].value) == (walker, ir.op("add", (ir.Reg(walker), ir.Const(4, 32)), 32)):
            ends.append((label, link, block.end.target if zero else block.end.otherwise))
    if len(ends) != 1:
        refuse(f"that ends in {len(ends)} places, not one")
    label, link, after = ends[0]
    if [other for other, block in function.blocks.items() if after in block.successors()] != [label]:
        refuse("whose end is reached another way too")
    block = function.blocks[after]
    if not isinstance(block.end, ir.TailCall) or block.end.target not in signatures \
            or ("r", walker) in signatures[block.end.target].params:
        refuse("and goes on with it after its end")
    if any(isinstance(statement, ir.SetReg) and statement.index in (walker, link) or isinstance(statement, ir.Call)
           for statement in block.statements):
        refuse("and does something else with it after its end")

    def past(node):
        return ir.Load(node, 32) if isinstance(node, ir.Reg) and node.index == walker else None

    taken = 0
    for statement in block.statements:
        if not mentions(statement, walker):
            continue
        if not isinstance(statement, ir.Store) or statement.bits != 32 or statement.value != ir.Reg(walker) \
                or any(isinstance(node, ir.Reg) and node.index == walker for node in ir.walk(statement.address)):
            refuse("and does something else with the place after its end than store it")
        statement.value = past(statement.value)
        taken += 1
    if taken != 1:
        refuse("and does not store the place after its end once")
    cleared = ir.SetReg(link, ir.Const(0, 32))
    cleared.origin = getattr(function.blocks[label].statements[-1], "origin", None)
    block.statements.insert(0, cleared)
