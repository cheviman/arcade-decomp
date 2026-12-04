"""Records of a block of the board's areas by their number (memory.BOARD_BLOCKS).

The original reaches a record of an array of records in one of the board's memories as the array's address plus the
record's number shifted by the record's size, the shifted number kept in a variable of its own
("sound_page = screen->index << 8", then SOUND_RAM + 0x700 + sound_page + 0x10). Where every value that reaches such a
variable is a number so shifted, and every read of it is such a place, the variable holds the number and the C reaches
the record by it (shared->screen_sound_pages[sound_page].engine_revs): the definitions write the number without the
shift (definition), and the places print as the record's (record, place)."""
from v60 import ir

from . import memory
from . import pointers
from .state_tables import sum_parts


def _blocks():
    """{record size: [(start, member, struct, count)]} of BOARD_BLOCKS' arrays (more than one record)."""
    found = {}
    for start, member, struct, count in memory.all_blocks():
        if (start, member, struct, count) not in memory.BOARD_BLOCKS:
            continue
        size = pointers.STRUCTS.get(struct, 0) if struct is not None else 0
        if size and count > 1 and size & (size - 1) == 0:
            found.setdefault(size, []).append((start, member, struct, count))
    return found


def _shifted(value):
    """(the number, the shift) of a value that is a number shifted left by a constant, or None."""
    while isinstance(value, ir.Op) and value.name in ("zext", "fits") and value.bits >= 32:
        value = value.args[0]
    if isinstance(value, ir.Op) and value.name == "shl" and isinstance(value.args[1], ir.Const):
        return value.args[0], value.args[1].value
    return None


def _block_at(blocks, constant, shift):
    """(start, member, struct, count) of the array of records of size 1 << 'shift' whose first record holds the
    address 'constant', or None."""
    for start, member, struct, count in blocks.get(1 << shift, ()):
        if start <= constant < start + (1 << shift):
            return start, member, struct, count
    return None


def _register(term):
    """(the register read, the bits the address cuts it to or None) of an address's variable part: the register, or
    the register cut to its low bits and extended (a 16-bit index); None for any other."""
    cut = None
    while isinstance(term, ir.Op) and term.name in ("zext", "fits"):
        if term.name == "fits":
            cut = term.bits if cut is None else min(cut, term.bits)
        term = term.args[0]
    return (term, cut) if isinstance(term, ir.Reg) else None


def _fits(largest, shift, bits):
    """Whether a number no larger than 'largest' (None: not bounded) shifted by 'shift' fits 'bits' bits, so that an
    address's cut to them does nothing."""
    return largest is not None and largest << shift < 1 << bits


def _addresses(function):
    """Every address the function reads or writes memory at: the loads' anywhere, the stores'."""
    for block in function.blocks.values():
        for statement in block.statements:
            if isinstance(statement, ir.Store):
                yield statement.address
            for expression in ir.statement_expressions(statement):
                for node in ir.walk(expression):
                    if isinstance(node, ir.Load):
                        yield node.address


def numbers(writer):
    """{id(definition): (the number, shift)} and {id(register read): (start, member, struct, count)} of the variables
    of 'writer''s function that hold a record's number shifted and are read only as places of its records (cached)."""
    if hasattr(writer, "_block_numbers"):
        return writer._block_numbers
    if not hasattr(writer, "vars"):
        return {}, {}    # (before the function's variables are known: nothing yet, and nothing kept)
    writer._block_numbers = ({}, {})
    blocks = _blocks() if memory.BOARD_BLOCKS else {}
    if not blocks:
        return writer._block_numbers
    definitions = {}
    for block in writer.function.blocks.values():
        for statement in block.statements:
            if isinstance(statement, ir.SetReg) and statement.index not in writer.context:
                found = _shifted(statement.value)
                if found is not None and (1 << found[1]) in blocks:
                    definitions[id(statement)] = found
    if not definitions:
        return writer._block_numbers
    places = {}    # id(register read) -> (the address's constant, its cut), where the read is its variable part
    for address in _addresses(writer.function):
        parts = sum_parts(address)
        found = _register(parts[1]) if parts is not None else None
        if found is not None:
            places[id(found[0])] = (parts[0], found[1])
    reads = {}     # id(register read) -> its definitions, for every read any of them reaches
    for block in writer.function.blocks.values():
        for statement in block.statements:
            for expression in ir.statement_expressions(statement):
                for node in ir.walk(expression):
                    if isinstance(node, ir.Reg):
                        reached = {definition[1] for definition in writer.reaching(node)
                                   if isinstance(definition, tuple) and definition[0] == "def"}
                        everything = writer.reaching(node)
                        if reached & set(definitions):
                            reads[id(node)] = (reached, len(reached) == len(everything))
    good = dict(definitions)
    # (a register a call reads, or the end hands back, reads the shifted value: no number there)
    for reaching in getattr(writer.vars, "implicit", {}).values():
        for definition in reaching:
            if isinstance(definition, tuple) and definition[0] == "def":
                good.pop(definition[1], None)
    changed = True
    while changed:
        changed = False
        for read, (reached, only_definitions) in reads.items():
            shifts = {good[definition][1] for definition in reached if definition in good}
            place = places.get(read)
            array = _block_at(blocks, place[0], next(iter(shifts))) if place is not None and len(shifts) == 1 else None
            fits = place is not None and (place[1] is None or all(
                _fits(writer.largest(good[definition][0]), good[definition][1], place[1])
                for definition in reached if definition in good))
            if only_definitions and reached <= set(good) and array is not None and fits:
                continue
            for definition in reached & set(good):
                del good[definition]
                changed = True
    arrays = {}
    for read, (reached, _only) in reads.items():
        if reached <= set(good):
            arrays[read] = _block_at(blocks, places[read][0], good[next(iter(reached))][1])
    writer._block_numbers = (good, arrays)
    return writer._block_numbers


def definition(writer, statement):
    """The number a definition of such a variable writes, without the shift, or None for any other statement."""
    found = numbers(writer)[0].get(id(statement))
    return found[0] if found is not None else None


def record(writer, node, struct):
    """C for a pointer to the record 'node' reaches, an array's address plus such a variable: &shared->member[number];
    None for any other value or another structure."""
    parts = sum_parts(node)
    found = _register(parts[1]) if parts is not None else None
    array = numbers(writer)[1].get(id(found[0])) if found is not None else None
    if array is None or array[2] != struct or parts[0] != array[0]:
        return None
    return f"&{memory.block_owner(array[0])}->{array[1]}[{number_text(writer, found[0])}]"


def place(writer, address, bits):
    """(text, signed, True) for the value of 'bits' at 'address', an array's address and a place in its first record
    plus such a variable: shared->screen_sound_pages[command_offset].command; None for any other."""
    parts = sum_parts(address)
    found = _register(parts[1]) if parts is not None else None
    array = numbers(writer)[1].get(id(found[0])) if found is not None else None
    if array is None:
        return None
    start, member, struct, _count = array
    prefix = f"{memory.block_owner(start)}->{member}[{number_text(writer, found[0])}]."
    found = writer.layout_lvalue(struct, parts[0] - start, bits // 8, prefix)
    if found is None or found[1][0] != "scalar" or found[1][1] != bits:
        return None
    return found[0], found[1][2], True


def number_text(writer, node):
    """C of the read 'node' of a variable that holds a record's number, as the number (read() lets it through)."""
    writer._block_number_read = id(node)
    try:
        return writer.printer.any(node).text
    finally:
        writer._block_number_read = None


def read(writer, node):
    """Stops the decompile where the C would read a variable that holds a record's number as anything but the
    number of a record of its array (the offset the original keeps there): every read of one has to be a place
    that place() or record() prints."""
    if not getattr(writer, "printing", False) or getattr(writer, "_block_number_read", None) == id(node):
        return
    if id(node) in numbers(writer)[1]:
        raise SystemExit(f"BOARD_BLOCKS: {writer.function.name}: a variable that holds a record's number is read "
                         f"as something else than a place of its records")
