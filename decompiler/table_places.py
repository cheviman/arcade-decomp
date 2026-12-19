"""
Name:        table_places.py
Description: a register that walks either a table of the program's data or a place that is no data's, as a number of
             bytes into the table where it is the table's (memory.TABLE_PLACES)
Version:     0.1.0
Created:     01-12-2026
Modified:    01-12-2026
Author:      Sebastian Toyos

The code walks halfwords through a register that it sets to a table of the program's data on one way and to a place of
the board's memory or of the state on the other, and from there moves it the same way whichever it is: by adding to
its low half, or masking it (OutRunners' road rows: where each item's sprite was the frame before, in a ring of the
work RAM, or the blank places when nothing was drawn then). A number in the C for that table's address would be a place
of the program's data. Where the table starts a page (its address's low half is 0), what the moves do to its low half
is the bytes walked into it, so the register can hold that number instead, 0 at first, below any other place it
holds. Where the walk is read, the C makes one pointer, to the table's own value by its name or to the other place:
    previous_words = previous_sprites < 0x10000u ? &blank_sprite_places[previous_sprites / 2u] : SPRITE_WORDS(previous_sprites);

rewrite() does it on the code as it was lifted, before the data flow, and stops the decompile where the register that
comes from the table is used in any other way, is moved by its high half too, or is read where the pointer is not made
from what it holds. That the walk stays inside the table, and that no other place is below 10000, is the profile's word.
"""
from v60 import ir

from . import memory
from . import pointers
from . import signatures
from . import stack
from .jump_indexes import whole

PAGE = 0x10000


def stop(name, reason):
    raise SystemExit(f"TABLE_PLACES: {name}: {reason}")


def read_through(node, register):
    """Whether 'node' is a halfword read at what 'register' holds, or a few bytes on."""
    if not isinstance(node, ir.Load) or node.bits != 16:
        return False
    address = node.address
    if isinstance(address, ir.Op) and address.name == "add" and isinstance(address.args[1], ir.Const) \
            and address.args[1].value < PAGE and not address.args[1].value % 2:
        address = address.args[0]
    return address == ir.Reg(register)


def other_uses(expression, register, own):
    """Whether 'expression' uses 'register' other than in a read through it or by its low half; 'own': it is what the
    register is set to, so it may keep its high half."""
    if read_through(expression, register):
        return False
    if isinstance(expression, ir.Reg):
        return expression.index == register
    if isinstance(expression, ir.Op):
        if expression.name == "trunc" and expression.bits <= 16 and expression.args[0] == ir.Reg(register):
            return False
        if own and expression.name == "and" and expression.args[0] == ir.Reg(register) \
                and expression.args[1] == ir.Const(0xFFFF0000):
            return False
    return any(other_uses(child, register, own) for child in ir.children(expression))


def walk(function, block, start, visit):
    """Goes through the statements from number 'start' of 'block' on, in every way the code can go. visit(block, number,
    statement) says whether to go on past that one."""
    seen, pending = set(), [(block, start)]
    while pending:
        current, first = pending.pop()
        statements = current.statements + [current.end]
        for number in range(first, len(statements)):
            if not visit(current, number, statements[number]):
                break
        else:
            for label in current.successors():
                if label not in seen:
                    seen.add(label)
                    pending.append((function.blocks[label], 0))


def reads_of(statement, register):
    return [node for expression in ir.statement_expressions(statement) for node in ir.walk(expression)
            if read_through(node, register)]


def rewrite(built, names):
    """The walks of memory.TABLE_PLACES by numbers of bytes into their tables."""
    for name, (spot, read, register, other, _kind) in sorted(memory.TABLE_PLACES.items()):
        function = next((function for entry, function in built.items() if names.get(entry) == name), None)
        if function is None or register in signatures.CONTEXT or other <= stack.MEMORY_SP:
            stop(name, f"no function, R{register} is one the program shares, or R{other} one the processor has")
        if getattr(function, "table_place", False):
            continue    # (analyse_after_stack runs again where it finds more code)
        blocks = list(function.blocks.values())
        settings = [(block, at) for block in blocks for at, statement in enumerate(block.statements)
                    if isinstance(statement, ir.SetReg) and getattr(statement, "origin", None) == spot
                    and statement.index == register]
        place = whole(settings[0][0].statements, settings[0][1],
                      settings[0][0].statements[settings[0][1]].value) if len(settings) == 1 else None
        if not isinstance(place, ir.Const) or not memory.program_rom(place.value & 0xFFFFFF) or place.value % PAGE:
            stop(name, f"{spot:06X} does not set R{register} to a place of the program's that starts a page")
        (block, at), = settings

        def moved(_block, _number, statement):
            mine = isinstance(statement, ir.SetReg) and statement.index == register
            if any(other_uses(expression, register, mine) for expression in ir.statement_expressions(statement)):
                stop(name, f"at {getattr(statement, 'origin', 0) or 0:06X}, what {spot:06X} sets R{register} to is used as "
                           "more than a place that is read, or that its low half moves")
            if isinstance(statement, (ir.Call, ir.TailCall, ir.Effect)):
                stop(name, f"the walk calls something at {getattr(statement, 'origin', 0) or 0:06X}")
            return not mine or any(isinstance(node, ir.Reg) and node.index == register
                                   for node in ir.walk(statement.value))

        walk(function, block, at + 1, moved)
        starts = [(each, next(number for number, statement in enumerate(each.statements)
                              if getattr(statement, "origin", None) == read))
                  for each in blocks if any(getattr(statement, "origin", None) == read for statement in each.statements)]
        if len(starts) != 1:
            stop(name, f"no one place to make the pointer at {read:06X}")
        (where, number), = starts
        every = {id(node) for each in blocks for statement in each.statements + [each.end]
                 for node in reads_of(statement, register)}
        after, before = set(), set()

        def follow(_block, _number, statement):
            after.update(id(node) for node in reads_of(statement, register))
            return not (isinstance(statement, ir.SetReg) and statement.index == register)

        def avoid(current, at_number, statement):
            if current is where and at_number == number:
                return False
            before.update(id(node) for node in reads_of(statement, register))
            return True

        walk(function, where, number, follow)
        walk(function, function.blocks[function.entry], 0, avoid)
        for each in blocks:
            for at_number, statement in enumerate(each.statements):
                if isinstance(statement, ir.SetReg) and statement.index == register:
                    walk(function, each, at_number + 1, avoid)
        if not every or after != every or before:
            stop(name, f"R{register} is read where the pointer made at {read:06X} is not to what it holds")

        def through(node, register=register, other=other):
            if not read_through(node, register):
                return None
            return ir.Load(ir.rebuild(node.address, lambda part: ir.Reg(other) if part == ir.Reg(register) else None), 16)

        for each in blocks:
            for statement in each.statements + [each.end]:
                ir.map_statement(statement, through)
        block.statements[at].value = ir.Const(0, place.bits)
        pointer = ir.SetReg(other, ir.op(ir.TABLE_PLACE, (ir.Reg(register), ir.Const(place.value & 0xFFFFFF)), 32))
        pointer.origin = read
        where.statements.insert(number, pointer)
        function.table_place = True


def pointer(writer, node, struct):
    """The C of the pointer to a 'struct' (the halfwords the walk reads) that an ir.TABLE_PLACE is."""
    place, table = node.args
    function = writer.function.name
    kind = memory.TABLE_PLACES[function][4]
    if kind not in pointers.BOARD_STRUCTS or pointers.ELEMENTS.get(kind) != "u16":
        stop(function, f"{kind} is no halfwords of the board's")
    name, held = pointers.RECORD_TABLES.get(memory.own_copy(table.value), (None, None))
    if held != struct or struct not in pointers.ROM_STRUCTS or pointers.ELEMENTS.get(struct) != "u16":
        stop(function, f"{table.value:06X} is no table of {struct}, or that is no halfwords of the program's")
    walked = writer.exact(place)
    return f"{walked} < 0x{PAGE:X}u ? &{name}[{walked} / 2u] : {kind.upper()}({walked})"
