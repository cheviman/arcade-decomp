"""
Name:        board_jumps.py
Description: the program's jump words of a list of the board's records as pointers to the records (memory.BOARD_JUMP_MEMBERS)
Version:     0.1.0
Created:     14-12-2026
Modified:    14-12-2026
Author:      Sebastian Toyos

A 16-bit member of a native record (memory.ROM_LINK_RECORDS) may hold a jump word of a list of an array of
BOARD_RECORD_ARRAYS: the chip's 0x8000 or-ed with the number of the record the list goes on at (OutRunners'
sprite_list_switch.end_entry, entry_2_target, entry_3_target: 8003, 8004, the sprite entries a frame's lists end and
start at). The program keeps them in the chip's form; the game only ever copies one into a record's first field (an
entry's jump). So the loader puts the pointer to the record there (ROM_MEMBER_BOARD_JUMP: none where the word is no
jump to a record of the array, and then the assets do not load), and a store of it into a record's first field is the
layer's call, call(entry, to), whose back-end writes the jump (video_sprite_jump_to). Any other read of the member
stops the decompile.
"""
from v60 import ir

from . import memory
from . import record_variants

taken = set()        # (kind.member taken by a call)
loads_taken = set()  # (id of a load of such a member a call took: the function's check)


def member(emitter, kind, name, offset, bits, signed, count, target):
    """The member of a native record that member 'name' of 'kind' is when it is one of memory.BOARD_JUMP_MEMBERS:
    (name, offset, "board_jump", (the array's member, the C type of a pointer to its records, the call)); None for
    any other."""
    found = memory.BOARD_JUMP_MEMBERS.get(f"{kind}.{name}")
    if found is None:
        return None
    array, _call = found
    records = [block for block in memory.board_record_arrays() if block[1] == array] \
        if memory.BOARD_RECORD_ARRAYS else []
    if bits != 16 or signed or count is not None or target is not None or kind in record_variants.RECORDS \
            or len(records) != 1:
        raise SystemExit(f"BOARD_JUMP_MEMBERS: {kind}.{name}: no single unsigned 16-bit value of a record of one size "
                         f"that holds jumps to records of an array of BOARD_RECORD_ARRAYS ({array})")
    taken.add(f"{kind}.{name}")
    return name, offset, "board_jump", (array, emitter.pointer_ctype(records[0][2]), found[1]), None


def struct_line(name, detail):
    """The struct's line of such a member (pointers.py)."""
    return f"\t{detail[1]}{name};"


def row(offset, place, detail):
    """table.c's row of such a member: 2 bytes, the array by its number (or its first and last addresses)."""
    start, _member, kind, count = next(block for block in memory.board_record_arrays() if block[1] == detail[0])
    if memory.BOARD_ARRAY_NUMBERS:
        return (f"\t{{ 0x{offset:02X}u, {place}, ROM_MEMBER_BOARD_JUMP, 2u, 1u, ROM_RECORD_NONE, 0u, 0u, 0u, 0u, "
                f"{memory.board_array_text(detail[0], start)}, 0u }},")
    last = start + memory.element_bytes(kind) * (count - 1)
    return (f"\t{{ 0x{offset:02X}u, {place}, ROM_MEMBER_BOARD_JUMP, 2u, 1u, ROM_RECORD_NONE, 0u, 0u, 0u, 0u, "
            f"0x{start:08X}u, 0x{last:08X}u }},")


def _jump_load(writer, node):
    """(the member's detail, its C) of a 16-bit load that reads a member of BOARD_JUMP_MEMBERS whole, else None."""
    while isinstance(node, ir.Op) and node.name in ("zext", "fits", "trunc") and node.bits >= 16:
        node = node.args[0]
    if not isinstance(node, ir.Load) or node.bits != 16:
        return None
    field = writer.fields.get(id(node))
    if field is None:
        return None
    for _name, offset, what, detail, _count in writer.emitter.link_records.get(field[0], ()):
        if what == "board_jump" and offset == field[1]:
            place = writer.memory(node.address, node.bits, id(node))
            if place is None:
                return None
            return node, detail, place[0]
    return None


def store(writer, statement, first_field_place):
    """The call of a store of such a member into a record's first field (an entry's jump), else None.
    'first_field_place' is record_links.first_field_place."""
    if not memory.BOARD_JUMP_MEMBERS:
        return None
    found = _jump_load(writer, statement.value)
    if found is None:
        return None
    node, detail, text = found
    kind = next(block[2] for block in memory.board_record_arrays() if block[1] == detail[0])
    place = first_field_place(writer, statement, kind)
    if place is None or statement.bits != 16:
        raise SystemExit(f"BOARD_JUMP_MEMBERS: {writer.function.name}: {text}, a jump to a {kind} record, is written "
                         f"into what is no {kind} record's first field of 16 bits")
    loads_taken.add(id(node))
    return [f"{detail[2]}({place}, {text});"]


def check_function(writer):
    """Stops where the function reads a member of BOARD_JUMP_MEMBERS as anything but a call's (its pointer is the
    loader's, no number)."""
    if not memory.BOARD_JUMP_MEMBERS:
        return
    for block in writer.function.blocks.values():
        for statement in block.statements + ([block.end] if block.end is not None else []):
            for expression in ir.statement_expressions(statement):
                for node in ir.walk(expression):
                    found = _jump_load(writer, node) if isinstance(node, ir.Load) else None
                    if found is not None and id(node) not in loads_taken:
                        raise SystemExit(f"BOARD_JUMP_MEMBERS: {writer.function.name}: {found[2]}, a jump to a record "
                                         "of the board's, is read as a number")


def check_options():
    """Stops where memory.BOARD_JUMP_MEMBERS is not of its shape (decompile.py, before the C)."""
    for name, found in sorted(memory.BOARD_JUMP_MEMBERS.items()):
        if not (isinstance(found, tuple) and len(found) == 2 and isinstance(found[1], str) and found[1].isidentifier()):
            raise SystemExit(f"BOARD_JUMP_MEMBERS: {name}: no (array of BOARD_RECORD_ARRAYS, call of the C)")
        if "." not in name or name.partition(".")[0] not in memory.ROM_LINK_RECORDS:
            raise SystemExit(f"BOARD_JUMP_MEMBERS: {name} is no member of a kind of ROM_LINK_RECORDS")


def check_used():
    """Stops where a member of memory.BOARD_JUMP_MEMBERS is none of a native record's, or no call took it
    (decompile.py, after the C)."""
    for name in sorted(memory.BOARD_JUMP_MEMBERS):
        if name not in taken:
            raise SystemExit(f"BOARD_JUMP_MEMBERS: {name} is no member of a native record's")
    if memory.BOARD_JUMP_MEMBERS and not loads_taken:
        raise SystemExit("BOARD_JUMP_MEMBERS: no store of a jump of the program's into a record took it")
