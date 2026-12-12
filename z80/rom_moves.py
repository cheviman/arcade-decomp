# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        rom_moves.py
Description: the sound program's LDIRs from its ROM's data into the state, as copies from the pointer the C keeps
Version:     0.1.0
Created:     05-12-2026
Modified:    05-12-2026
Author:      Sebastian Toyos

A move_block (the Z80's LDIR: source HL, destination DE, count BC, upward) whose source is a pointer the C keeps into
bytes of the program ROM's data (an elements kind of u8 of the ROM's, such as the sound sets that part_templates,
a table of links, leads to) is a copy of those bytes into the state: copy_from_data(&sound->midi_parts[0],
sound_set, 0x50u), the destination the start of a record of an array of the state (struct sound's), the count a
constant. The runtime's copy_from_data takes the LDIR's time (move_block's). memory.STATE_ROM_MOVES turns it on;
FunctionWriter.pointer_locals counts the source as a read through the pointer (sources), so that a variable only
an LDIR reads is a pointer too (init_parts' sound set).
"""
from decompiler import memory
from decompiler import pointers
from v60 import ir


def is_move(statement):
    """True for the IR's move_block (an LDIR or LDDR)."""
    return isinstance(statement, ir.Effect) and statement.name == "move_block"


def source_register(move):
    """(the ir.Reg, the number added to it) of a move_block's source that is a register, or one plus a constant;
    None for any other source."""
    node, extra = move.args[0], 0
    if isinstance(node, ir.Op) and node.name == "add" and isinstance(node.args[0], ir.Reg) \
            and isinstance(node.args[1], ir.Const):
        node, extra = node.args[0], node.args[1].value
    return (node, extra) if isinstance(node, ir.Reg) else None


def rom_bytes(kind):
    """True for a kind (pointers.py's) that is an elements kind of bytes of the program ROM's data."""
    return kind in pointers.ELEMENTS and kind in pointers.ROM_STRUCTS and pointers.ELEMENTS[kind] in ("u8", "s8")


def sources(writer, statement):
    """[(name, kind)] of the function's own variable a move_block reads its source from, where pointers.py's notes
    say it points into bytes of the ROM's data; [] for any other statement, and without memory.STATE_ROM_MOVES."""
    if not memory.STATE_ROM_MOVES or not is_move(statement):
        return []
    found = source_register(statement)
    if found is None:
        return []
    moves = getattr(writer.fields, "moves", None) or {}
    kind = moves.get(id(statement), ({}, None))[0].get(found[0].index)
    name = writer.vars.use_name(found[0])
    if name is None or kind is None or not rom_bytes(kind[0]):
        return []
    return [(name, kind[0])]


def text(writer, statement):
    """The C of a move_block from a pointer the C keeps into bytes of the ROM's data (writer.kept_node), or None
    for any other move. SystemExit for one downward, by a count that is no constant from 1 to FFFF, or to a place
    that is not the start of a record of an array of the state with the count's bytes inside the array."""
    if not memory.STATE_ROM_MOVES or not is_move(statement):
        return None
    found = source_register(statement)
    kept = writer.kept_node(found[0]) if found is not None else None
    if kept is None or not rom_bytes(kept[1]):
        return None
    destination, count, upward = statement.args[1:]
    where = f"STATE_ROM_MOVES: {writer.function.name}: a move from {kept[0]}"
    if not (isinstance(upward, ir.Const) and upward.value == 1):
        raise SystemExit(f"{where} downward")
    if not (isinstance(count, ir.Const) and 0 < count.value <= 0xFFFF):
        raise SystemExit(f"{where} by a count worked out")
    place = None
    if isinstance(destination, ir.Const):
        for struct, (first, records) in pointers.ARRAYS.items():
            size = pointers.STRUCTS[struct]
            offset = destination.value - first
            if 0 <= offset < records * size and offset % size == 0 and offset + count.value <= records * size:
                place = writer.pointer_value(destination, struct)
                break
    if place is None or place.startswith(("pointer_to(", "rom_pointer(")):
        raise SystemExit(f"{where} to no record of the state's arrays")
    source = kept[0] + (f" + 0x{found[1]:X}u" if found[1] >= 10 else f" + {found[1]}u" if found[1] else "")
    writer.emitter.rom_moves_used += 1
    return f"copy_from_data({place}, {source}, 0x{count.value:X}u);"


def check(emitter):
    """The guard: with memory.STATE_ROM_MOVES, at least one move written as copy_from_data, else SystemExit."""
    if memory.STATE_ROM_MOVES and not emitter.rom_moves_used:
        raise SystemExit("STATE_ROM_MOVES: no move of the ROM's data into the state")
