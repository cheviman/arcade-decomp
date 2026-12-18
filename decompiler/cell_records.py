"""
Name:        cell_records.py
Description: records of the program's data that are two cells of the text layer, as the loader's native records of
             their characters and colours, and a store of one into the layer as the layer's calls
             (memory.CELL_RECORDS)
Version:     0.1.0
Created:     17-12-2026
Modified:    17-12-2026
Author:      Sebastian Toyos

A cell of the text layer is a halfword in the chip's format, the character in its low bits and the colour from the
layer's shift up (memory.TEXT_CELL_CALLS, text_cells.py). OutRunners' input and output tests show each switch's or
output's state as two cells, On or Off, which they take whole from a table of such pairs by the state's bit
(input_test_on_off_cells, output_test_on_off_cells: "mov.w 1D3C0[PC](R1), [R10]", one 32-bit move from the table into
the two cells). The C read the pair as one 32-bit value and wrote its two halves into the cells.

An entry "KIND.MEMBER" -> (characters, colours): KIND a kind of ROM_LINK_RECORDS whose records are two cells and nothing
else, MEMBER those two (u16[2] at the record's start, symbols.txt). The loader makes two members of them, each an
array of two: the characters (the halfword's bits below the shift) and the colours (the bits from the shift up),
ROM_MEMBER_CELL_BITS (runtime/include/game/assets.h). A store of 32 bits into two cells of the layer, in a function of
TEXT_CELL_CALLS, of a whole record of the kind read from a table of them by a number is the layer's call for each cell
with its character and colour: video_text(&cell[1], input_test_on_off_cells[carry].characters[1],
input_test_on_off_cells[carry].colours[1]). The PC's back-end packs character + (colour << shift), the halfword the
data hold, so the cells get the same words as before.

What stops the decompile: an entry that is no such member, or with names that are no C names or the same; with no
TEXT_CELL_CALLS of one kind (the shift); a record of the kind printed in any other way (a member read, a pointer to one
kept): nothing else reads the cells as words; after the C, an entry whose records no store took.

Big-endian: the pieces hold the data in the host's order (the units: the member is halfwords), and the loader reads
each halfword as a number, so the characters and colours are the same on any processor."""
from v60 import ir

from . import memory, pointers

MEMBERS = {}     # kind -> (entry, offset, the characters' name, the colours', the shift)
TAKEN = set()    # the entries a store took


def stop(text):
    raise SystemExit(f"CELL_RECORDS: {text}")


def shift():
    """The colour's first bit in a cell: the one kind of TEXT_CELL_CALLS'."""
    shifts = {entry["shift"] for entry in memory.TEXT_CELL_CALLS.values()}
    if len(shifts) != 1:
        stop("needs TEXT_CELL_CALLS of one kind of cells (the colour's first bit)")
    return shifts.pop()


def check_options():
    """Stops where memory.CELL_RECORDS is not of its shape (decompile.py, before the native records are made)."""
    for entry, names in sorted(memory.CELL_RECORDS.items()):
        kind, dot, member = entry.partition(".")
        if not dot or kind not in memory.ROM_LINK_RECORDS or not member or not isinstance(names, tuple) \
                or len(names) != 2 or not all(isinstance(name, str) and name.isidentifier() for name in names) \
                or names[0] == names[1]:
            stop(f"{entry!r} is no member of a kind of ROM_LINK_RECORDS with two names, its characters' and its "
                 f"colours'")
    if memory.CELL_RECORDS:
        shift()


def split(kind, size, members):
    """The native record kind's members with an entry's two cells as their characters and colours (decompile.py, as
    ROM_LINK_RECORDS' kinds are made): each an array of two, "cell" members whose detail is (16 bits, unsigned) and the
    loader's row says where the bits are (row)."""
    for entry, (characters, colours) in sorted(memory.CELL_RECORDS.items()):
        if entry.partition(".")[0] != kind:
            continue
        member = entry.partition(".")[2]
        found = [each for each in members if each[0] == member]
        if not found or len(members) != 1 or size != 4 or found[0][1:] != (0, "value", (16, False), 2):
            stop(f"{entry} is no two cells (u16[2]) that are the whole of a record of {kind}'s")
        MEMBERS[kind] = (entry, 0, characters, colours, shift())
        return [(characters, 0, "cell", (16, False), 2), (colours, 0, "cell", (16, False), 2)]
    return members


def row(kind, name, offset, place):
    """table.c's descriptor row of a "cell" member: ROM_MEMBER_CELL_BITS, two halfwords, the bits from 'unit' up kept
    by 'closing' (the characters': 0 and below the shift; the colours': the shift and the rest)."""
    _entry, _offset, characters, _colours, first = MEMBERS[kind]
    unit, closing = (0, (1 << first) - 1) if name == characters else (first, 0xFFFF >> first)
    return (f"\t{{ 0x{offset:02X}u, {place}, ROM_MEMBER_CELL_BITS, 2u, 2u, ROM_RECORD_NONE, {memory.no_object_place()}0u, {unit}u, "
            f"0x{closing:X}u }},")


def takes(struct, offset, bits):
    """True for a 32-bit read of a whole record of an entry's kind (emit's check of a native record's widths): the
    store's value the rule takes; printed, it stops (member_read)."""
    return struct in MEMBERS and offset == 0 and bits == 32


def member_read(writer, struct):
    """Stops where the C prints a read of a record of an entry's kind: the rule's stores print none."""
    if struct in MEMBERS:
        stop(f"{writer.function.name}: a record of {struct}'s read otherwise than as two cells the layer's calls take")


def pair(writer, statement):
    """(the kind, the table's name, the record's number) of a 32-bit store into two cells of the value of a whole record
    of an entry's kind read from a table of them by a number (table + number * 4); None for a store of any other
    value."""
    value = statement.value
    while isinstance(value, ir.Op) and value.name in ("trunc", "fits") and value.bits == 32:
        value = value.args[0]
    if not isinstance(value, ir.Load) or value.bits != 32:
        return None
    field = writer.fields.get(id(value))
    address = value.address
    table = None
    if isinstance(address, ir.Op) and address.name == "add" and len(address.args) == 2:
        constant, scaled = address.args if isinstance(address.args[0], ir.Const) else address.args[::-1]
        if isinstance(constant, ir.Const) and isinstance(scaled, ir.Op) and scaled.name == "mul" \
                and isinstance(scaled.args[1], ir.Const) and scaled.args[1].value == 4:
            table = pointers.RECORD_TABLES.get(constant.value & 0xFFFFFF)
            number = scaled.args[0]
    if table is None or table[1] not in MEMBERS:
        if field is not None and field[0] in MEMBERS:
            stop(f"{writer.function.name}: a record of {field[0]}'s stored into cells from no table of them by a "
                 f"number")
        return None
    TAKEN.add(MEMBERS[table[1]][0])
    return table[1], table[0], number


def lines(writer, statement, found, call):
    """The layer's call for each of the two cells a store of a record takes (text_cells.store)."""
    kind, table, number = found
    _entry, _offset, characters, colours, _shift = MEMBERS[kind]
    pieces = writer.covering(statement.address, 32, id(statement))
    if pieces is None or [(position, count, width, within) for position, count, _t, width, _s, within in pieces] \
            != [(0, 2, 16, 0), (2, 2, 16, 0)]:
        stop(f"{writer.function.name}: a record of {kind}'s stored into what is no two cells")
    record = f"{table}[{writer.expr(number)}]"
    from .text_cells import cell_place
    return [f"{call}({cell_place(target)}, {record}.{characters}[{index}], {record}.{colours}[{index}]);"
            for index, (_p, _c, target, _w, _s, _i) in enumerate(pieces)]


def check_used():
    """Stops where an entry's records went into no cells (decompile.py, after the C)."""
    for entry in sorted(set(memory.CELL_RECORDS) - TAKEN):
        stop(f"{entry}: no store of its records into two cells the layer's calls take")
