"""
Name:        page_walks.py
Description: a register that walks places of one 256-byte page by their low byte, as the page's start plus the byte
Version:     0.1.0
Created:     12-12-2026
Modified:    12-12-2026
Author:      Sebastian Toyos

The original loads a register with an address whose low byte is 0 and then replaces that byte alone ("mov.b [R10+],
R20"): the register points at a place of the page by its number in it. Where every value the register can hold where
the byte is replaced is in that one page, (R & FFFFFF00) | byte is the page's start plus the byte, which the C writes as
the byte's element of the page (memory.STATE_PAGE_WALKS), and a test of the register's low byte against 0 is whether it
points at the page's start. Where the function comes in with the register in the page, the one function that calls it
is named, and every call of it the analysis knows is checked to be that one's, made with the register there.
"""
from v60 import ir

PAGE = 0xFFFFFF00


def rewrite(functions, names, walks):
    """Rewrites the functions 'walks' names ('functions': entry -> Function; 'names': entry -> name; 'walks': function
    name -> (register, the page's start, the function that calls it with the register in the page, or None where it puts
    it there itself))."""
    found = {names[entry]: (entry, function) for entry, function in functions.items() if entry in names}
    for name, (index, page, caller) in sorted(walks.items()):
        for each in (name, caller):
            if each is not None and each not in found:
                raise SystemExit(f"STATE_PAGE_WALKS: {each}: no such function")
        if caller is not None:
            _called_inside(functions, names, found, name, index, page, caller)
        walk(found[name][1], name, index, page, caller is not None)


def _called_inside(functions, names, found, name, index, page, caller):
    """Stops where 'caller' may call 'name' with the register outside the page, or never calls it, or another function
    does: by its address, or through a table of functions the analysis knows that has it."""
    entry, calls = found[name][0], 0

    def reaches(statement):
        return isinstance(statement, (ir.Call, ir.TailCall)) and (
            getattr(statement, "target", None) == entry or entry in (getattr(statement, "choices", None) or ()))

    for other, function in functions.items():
        inside = _held(function, index, page, False) if names.get(other) == caller else None
        for label, block in function.blocks.items():
            held = inside is not None and inside.get(label, True)    # (one no way leads to calls nothing)
            for statement in block.statements + [block.end]:
                if reaches(statement):
                    if inside is None:
                        raise SystemExit(f"STATE_PAGE_WALKS: {name}: {names.get(other, other)} calls it too")
                    if not held:
                        raise SystemExit(f"STATE_PAGE_WALKS: {name}: {caller} may call it with a place of another page, "
                                         f"at {label:X}")
                    calls += 1
                held = _after(statement, index, page, held)
    if not calls:
        raise SystemExit(f"STATE_PAGE_WALKS: {name}: {caller} does not call it")


def _after(statement, index, page, held):
    """Whether the register points into the page after 'statement', where 'held' says it before."""
    if isinstance(statement, ir.SetReg):
        if statement.index != index:
            return held
        value = statement.value
        return isinstance(value, ir.Const) and value.value & PAGE == page or held and _low_byte(value, index) is not None
    return held and isinstance(statement, (ir.SetTemp, ir.SetFlag, ir.Store))    # (a call may write the register)


def _held(function, index, page, entering):
    """{block: whether the register points into the page at its start, whatever the way there}; 'entering' says it where
    the function starts."""
    blocks = function.blocks
    entry = next(iter(blocks))
    inside, pending = {entry: entering}, [entry]
    while pending:
        label = pending.pop()
        out = inside[label]
        for statement in blocks[label].statements:
            out = _after(statement, index, page, out)
        for successor in blocks[label].successors():
            if successor not in blocks:
                continue
            merged = out if successor not in inside else inside[successor] and out
            if successor not in inside or merged != inside[successor]:
                inside[successor] = merged
                pending.append(successor)
    return inside


def _low_byte(node, index):
    """The byte that replaces the low one of the register 'index' in 'node' ((R & FFFFFF00) | byte), or None."""
    if not (isinstance(node, ir.Op) and node.name == "or" and node.bits == 32):
        return None
    for kept, byte in (node.args, node.args[::-1]):
        if isinstance(kept, ir.Op) and kept.name == "and" and isinstance(kept.args[0], ir.Reg) \
                and kept.args[0].index == index and kept.args[1] == ir.Const(PAGE, 32) \
                and isinstance(byte, ir.Op) and byte.name == "zext" and byte.args[0].bits == 8:
            return byte
    return None


def walk(function, name, index, page, entering=False):
    """One function's walk."""
    def refuse(text):
        raise SystemExit(f"STATE_PAGE_WALKS: {name}: {text}")

    if page & 0xFF:
        refuse(f"{page:X} is no page's start")
    blocks = function.blocks
    inside = _held(function, index, page, entering)
    moved = 0
    for label, block in blocks.items():
        if label not in inside:
            continue
        held = inside[label]
        for statement in block.statements:
            if held:
                _tests(statement, index, page)
            if isinstance(statement, ir.SetReg) and statement.index == index:
                byte = _low_byte(statement.value, index)
                if byte is not None:
                    if not held:
                        refuse(f"at {label:X} the register may hold a place of another page")
                    statement.value = ir.op("add", (byte, ir.Const(page, 32)), 32)
                    moved += 1
                    continue    # (the register still in the page)
            held = _after(statement, index, page, held)
        if held and block.end is not None:
            _tests(block.end, index, page)
    if not moved:
        refuse("the register's low byte is replaced nowhere")


def _tests(statement, index, page):
    """Writes 'statement''s test of the register's low byte against 0 as one of the register against the page's start."""
    def low(node):
        return isinstance(node, ir.Op) and node.name == "trunc" and node.bits == 8 and isinstance(node.args[0], ir.Reg) \
            and node.args[0].index == index

    def change(node):
        if isinstance(node, ir.Op) and node.name in ("eq", "ne") and low(node.args[0]) and node.args[1] == ir.Const(0, 8):
            return ir.op(node.name, (node.args[0].args[0], ir.Const(page, 32)), node.bits)
        return node

    ir.map_statement(statement, change)
