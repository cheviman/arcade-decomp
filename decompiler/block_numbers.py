"""Records of a block of the board's areas by their number (memory.BOARD_BLOCKS).

The original reaches a record of an array of records in one of the board's memories as the array's address plus the
record's number shifted by the record's size, the shifted number kept in a variable of its own
("sound_page = screen->index << 8", then SOUND_RAM + 0x700 + sound_page + 0x10). Where every value that reaches such a
variable is a number so shifted, and every read of it is such a place, the variable holds the number and the C reaches
the record by it (shared->screen_sound_pages[sound_page].engine_revs): the definitions write the number without the
shift (definition), and the places print as the record's (record, place)."""
from v60 import ir

from . import cprint
from . import memory
from . import pointers
from .state_tables import sum_parts


def _blocks():
    """{record size: [(start, member, struct, count)]} of BOARD_BLOCKS' arrays (more than one record)."""
    found = {}
    for start, member, struct, count in memory.all_blocks():
        if (start, member, struct, count) not in memory.BOARD_BLOCKS and member not in memory.STATE_BLOCK_NUMBERS:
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


def _based(value):
    """memory.STATE_BLOCK_NUMBERS: (the number, the shift, the constant) of a value that is a constant plus a number
    shifted left by a constant (or multiplied by a power of two), or None."""
    parts = sum_parts(value)
    if parts is None:
        return None
    term = parts[1]
    if isinstance(term, ir.Op) and term.name == "mul" and isinstance(term.args[1], ir.Const) \
            and term.args[1].value & 0xFFFFFFFF and not term.args[1].value & (term.args[1].value - 1):
        return term.args[0], (term.args[1].value & 0xFFFFFFFF).bit_length() - 1, parts[0]
    found = _shifted(term)
    return (found[0], found[1], parts[0]) if found is not None else None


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


def _statements(block):
    """A block's statements, and its end with memory.STATE_BLOCK_NUMBERS (a condition reads a record's field too)."""
    return block.statements + ([block.end] if memory.STATE_BLOCK_NUMBERS and block.end is not None else [])


def _addresses(function):
    """Every address the function reads or writes memory at: the loads' anywhere, the stores'."""
    for block in function.blocks.values():
        for statement in _statements(block):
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
    blocks = _blocks() if memory.BOARD_BLOCKS or memory.STATE_BLOCK_NUMBERS else {}
    if not blocks:
        return writer._block_numbers
    definitions = {}
    for block in writer.function.blocks.values():
        for statement in block.statements:
            if isinstance(statement, ir.SetReg) and statement.index not in writer.context:
                found = _shifted(statement.value)
                found = found + (0,) if found is not None else None
                if found is None and memory.STATE_BLOCK_NUMBERS:
                    found = _based(statement.value)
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
        for statement in _statements(block):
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
            shifts = {good[definition][1:] for definition in reached if definition in good}
            place = places.get(read)
            array = _block_at(blocks, (place[0] + next(iter(shifts))[1]) & 0xFFFFFFFF, next(iter(shifts))[0]) \
                if place is not None and len(shifts) == 1 else None
            if array is not None and next(iter(shifts))[1] and array[1] not in memory.STATE_BLOCK_NUMBERS:
                array = None    # (a constant added to the number: STATE_BLOCK_NUMBERS' arrays only)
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
            _number, shift, base = good[next(iter(reached))]
            arrays[read] = _block_at(blocks, (places[read][0] + base) & 0xFFFFFFFF, shift)
            arrays[read] = arrays[read] + (base,) if arrays[read] is not None else None
            if arrays[read] is not None and arrays[read][1] in memory.STATE_BLOCK_NUMBERS:
                USED.add(arrays[read][1])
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
    counted = counted_record(writer, node) if array is None else None
    if counted is not None and counted[1:] == (struct, 0):
        return f"&{counted[0]}"
    if array is None or array[2] != struct or (parts[0] + array[4]) & 0xFFFFFFFF != array[0]:
        return None
    return f"&{memory.block_owner(array[0])}->{array[1]}[{number_text(writer, found[0])}]"


def place(writer, address, bits):
    """(text, signed, True) for the value of 'bits' at 'address', an array's address and a place in its first record
    plus such a variable: shared->screen_sound_pages[command_offset].command; None for any other."""
    counted = counted_value(writer, address, bits)
    if counted is not None:
        return counted
    parts = sum_parts(address)
    found = _register(parts[1]) if parts is not None else None
    array = numbers(writer)[1].get(id(found[0])) if found is not None else None
    if array is None:
        return counted_place(writer, parts, bits) if memory.STATE_BLOCK_NUMBERS and parts is not None else None
    start, member, struct, _count, base = array
    prefix = f"{memory.block_owner(start)}->{member}[{number_text(writer, found[0])}]."
    offset = ((parts[0] + base) & 0xFFFFFFFF) - start
    found = writer.layout_lvalue(struct, offset, bits // 8, prefix)
    if (found is None or found[1][0] != "scalar" or found[1][1] != bits) and member in memory.STATE_BLOCK_NUMBERS \
            and tiling(writer, address, bits) is not None:
        # (wider than the field there, over the fields after it: that field's part access, which split_store
        # writes as each field's)
        width = writer.emitter.layouts.fields[struct][offset]
        first = writer.layout_lvalue(struct, offset, width // 8, prefix)
        return cprint.part(bits, first[0], 0, width, first[1][2]), False, True
    if found is None or found[1][0] != "scalar" or found[1][1] != bits:
        return None
    return found[0], found[1][2], True


def _low_zeros(writer, node, seen):
    """How many low bits of 'node' are 0 by its own expression: a product by a power of two (a cut to 8 or 16 bits
    keeps them), a register every definition of which reaching it is one."""
    while isinstance(node, ir.Op) and node.name in ("zext", "fits", "trunc"):
        node = node.args[0]
    if isinstance(node, ir.Op) and node.name in ("mul", "shl") and isinstance(node.args[1], ir.Const):
        factor = node.args[1].value & 0xFFFFFFFF
        own = (factor & -factor).bit_length() - 1 if node.name == "mul" and factor else factor
        return own + _low_zeros(writer, node.args[0], seen)
    if isinstance(node, ir.Reg):
        definitions = writer.vars.uses.get(id(node))
        if not definitions or any(definition[0] != "def" for definition in definitions):
            return 0
        found = []
        for definition in definitions:
            statement = writer.vars.statement_of(definition[1])
            if not isinstance(statement, ir.SetReg) or definition in seen:
                return 0
            found.append(_low_zeros(writer, statement.value, seen | {definition}))
        return min(found)
    return 0


def counted_place(writer, parts, bits):
    """(text, signed, True) for the value of 'bits' at an array of memory.STATE_BLOCK_NUMBERS' address plus a byte
    count the code works out that is a multiple of the record's size by its own expression ('parts': sum_parts'):
    game->checkpoint_lamps[screen_index / 4u].state; None for any other."""
    constant, count = parts
    for start, member, struct, number in memory.STATE_BLOCKS:
        size = pointers.STRUCTS.get(struct, 0) if struct is not None else 0
        if member not in memory.STATE_BLOCK_NUMBERS or not size or not start <= constant < start + size:
            continue
        if _low_zeros(writer, count, frozenset()) < size.bit_length() - 1 or size & (size - 1):
            return None
        index = ir.op("udiv", (count, ir.Const(size, count.bits)), count.bits)
        prefix = f"{memory.block_owner(start)}->{member}[{writer.expr(index)}]."
        found = writer.layout_lvalue(struct, constant - start, bits // 8, prefix)
        if found is None or found[1][0] != "scalar" or found[1][1] != bits:
            return None
        USED.add(member)
        return found[0], found[1][2], True
    return None


def _product(node):
    """(the factor, the multiplier) of a number worked out as a product by constants, cut or not: (n * 3) * 2 is (n, 6),
    and a byte count halved and doubled again ((n >> 1) * 2) itself, as it is even where a multiple of its record's
    even size (memory.STATE_COUNTED_RECORDS); (node, 1) for any other."""
    multiplier = 1
    while True:
        while isinstance(node, ir.Op) and node.name in ("zext", "fits", "trunc"):
            node = node.args[0]
        if not isinstance(node, ir.Op) or node.name not in ("mul", "shl", "shr") or not isinstance(node.args[1], ir.Const):
            return node, multiplier
        amount = node.args[1].value
        if node.name == "shr":
            if multiplier % (1 << amount):
                return node, multiplier
            multiplier >>= amount
        else:
            multiplier *= amount if node.name == "mul" else 1 << amount
        node = node.args[0]


def _whole(writer, node, size, seen):
    """Whether 'node' is a number times 'size' by its own expression, cut or not (memory.STATE_COUNTED_RECORDS: the
    cut cuts nothing), or a register every definition of which reaching it is one."""
    node, multiplier = _product(node)
    if multiplier % size == 0:
        return True
    if not isinstance(node, ir.Reg) or multiplier != 1:
        return False
    definitions = writer.reaching(node)
    if not definitions or any(definition[0] != "def" for definition in definitions):
        return False
    for definition in definitions:
        statement = writer.vars.statement_of(definition[1])
        if not isinstance(statement, ir.SetReg) or definition in seen \
                or not _whole(writer, statement.value, size, seen | {definition}):
            return False
    return True


def counted_record(writer, address):
    """(C of the record, its structure, the offset in it) of the place 'address' reaches in an array of
    memory.STATE_COUNTED_RECORDS: the address of its first record, or of a place in it, plus a number of records times
    their size: (game->course_records[record_offset / 6u], kept_course_record, 4); None for any other."""
    parts = sum_parts(address) if memory.STATE_COUNTED_RECORDS else None
    if parts is None:
        return None
    constant, count = parts
    for start, member, struct, _number in memory.STATE_BLOCKS:
        size = pointers.STRUCTS.get(struct, 0) if struct is not None else 0
        if member not in memory.STATE_COUNTED_RECORDS or not size or not start <= constant < start + size \
                or not _whole(writer, count, size, frozenset()):
            continue
        number, multiplier = _product(count)
        index = ir.op("udiv", (number, ir.Const(size, 32)), 32) if multiplier == 1 else number \
            if multiplier == size else ir.op("mul", (number, ir.Const(multiplier // size, 32)), 32)
        COUNTED.add(member)
        return f"{memory.block_owner(start)}->{member}[{writer.expr(index)}]", struct, constant - start
    return None


def counted_value(writer, address, bits):
    """(text, signed, True) for the value of 'bits' at 'address' where counted_record says it is a field's."""
    found = counted_record(writer, address)
    if found is None:
        return None
    text, struct, offset = found
    place_ = writer.layout_lvalue(struct, offset, bits // 8, text + ".")
    if place_ is None or place_[1][0] != "scalar" or place_[1][1] != bits:
        raise SystemExit(f"STATE_COUNTED_RECORDS: {writer.function.name}: {bits} bits at {offset:X} of {text}, no field")
    return place_[0], place_[1][2], True


def tiling(writer, address, bits):
    """[(byte in the access, bits, C)] of the fields of a record of an array of memory.STATE_BLOCK_NUMBERS an access
    of 'bits' at 'address' covers exactly, one after the other, where 'address' is the array's address and a place
    in its first record plus a variable that holds a record's number (writer.tiling's); None for any other."""
    parts = sum_parts(address)
    found = _register(parts[1]) if parts is not None else None
    array = numbers(writer)[1].get(id(found[0])) if found is not None else None
    if array is None or array[1] not in memory.STATE_BLOCK_NUMBERS:
        return None
    start, member, struct, _count, base = array
    prefix = f"{memory.block_owner(start)}->{member}[{number_text(writer, found[0])}]."
    offset = ((parts[0] + base) & 0xFFFFFFFF) - start
    pieces, position = [], offset
    while position < offset + bits // 8:
        width = writer.emitter.layouts.fields.get(struct, {}).get(position)
        if width is None or position + width // 8 > offset + bits // 8:
            return None
        piece = writer.layout_lvalue(struct, position, width // 8, prefix)
        if piece is None or piece[1][0] != "scalar" or piece[1][1] != width:
            return None
        writer.signed_pieces[piece[0]] = piece[1][2]
        pieces.append((position - offset, width, piece[0]))
        position += width // 8
    return pieces if len(pieces) > 1 else None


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


COUNTED = set()    # (the arrays of memory.STATE_COUNTED_RECORDS a place reaches)
USED = set()    # (the arrays of memory.STATE_BLOCK_NUMBERS a place reaches)


def check_used():
    """Stops where an array of memory.STATE_BLOCK_NUMBERS is no array of records of STATE_BLOCKS, or no place
    reaches one by its number."""
    uncounted = sorted(memory.STATE_COUNTED_RECORDS - COUNTED)
    if uncounted:
        raise SystemExit(f"STATE_COUNTED_RECORDS: no place reaches a record of {uncounted[0]} by a number of them")
    arrays = {member for _start, member, struct, count in memory.STATE_BLOCKS
              if struct is not None and count > 1 and struct in pointers.STRUCTS}
    for member in sorted(memory.STATE_BLOCK_NUMBERS):
        if member not in arrays:
            raise SystemExit(f"STATE_BLOCK_NUMBERS: {member} is no array of records of the state's blocks")
        if member not in USED:
            raise SystemExit(f"STATE_BLOCK_NUMBERS: no variable reaches a record of {member} by its number")
