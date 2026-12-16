"""Copies of a record of the state into a record of the board's as the layer's call (memory.DRAW_RECORD_COPIES, step 9,
v9i).

An object may keep a ready record of the sprite list in its own fields and have the list take it whole (OutRunners'
crest_clip: its clip command, 7000 and the drawing area's bottom, left and right, a structure of the state's,
sprite_clip_command, that draw mode 6's draw_object_command copies into the list and its halfway copy, 8 halfwords
each). In a function of memory.DRAW_RECORD_COPIES, a move of halfwords (MOVCU, the same constant count both ways,
upward, nothing reading its ends) of a whole record of the board's (BOARD_STRUCTS: sprite_entry) from a link the C
keeps to a record of the state's of the same size (a field of RAM_FIELDS: host_of(object)->draw_object_command.entry)
into the function's pointer to such records, moved by whole records (sprite_entry, &sprite_entry[SPRITE_HALFWAY]),
is the call the option names, call(record, kept), video_sprite_command(sprite_entry, entry): the layer takes the
record the game keeps, and the PC's back-end writes the board's words from its fields. A move in such a function of
another shape, into another place or from another source stops the decompile; a function of the option that copies
nothing so stops it too (check_used)."""
import re

from v60 import ir

from . import memory
from . import pointers

taken = set()      # functions whose copy was printed: check_used's guard


def refuse(writer, what):
    raise SystemExit(f"DRAW_RECORD_COPIES: {writer.function.name}: {what}")


def parts(node):
    """(base, constant offset) of an address node: a sum of a node and a constant, or the node and 0."""
    while isinstance(node, ir.Op) and node.name in ("trunc", "fits", "zext") and node.bits >= 32:
        node = node.args[0]
    if isinstance(node, ir.Op) and node.name == "add" and len(node.args) == 2 and isinstance(node.args[1], ir.Const):
        return node.args[0], node.args[1].value
    return node, 0


def record_text(writer, dest):
    """C of the record of the board's the move's destination is (the function's pointer moved by whole records), its
    kind and size; refused for any other destination."""
    base, offset = parts(dest)
    held = writer.kept_node(base) if isinstance(base, ir.Reg) else None
    if held is None or held[1] not in pointers.BOARD_STRUCTS:
        refuse(writer, "a copy into what is no pointer the C keeps to a record of the board's")
    name, kind = held
    size = pointers.STRUCTS.get(kind, 0)
    if not size or offset % size:
        refuse(writer, f"a copy into {name} plus {offset} bytes, no whole number of {kind}'s")
    number = offset // size
    if not number:
        return name, kind, size
    named = memory.record_distance(kind, number) if memory.BOARD_RECORD_DISTANCES else None
    return f"&{name}[{named or number}]", kind, size


def kept_text(writer, source, size):
    """C of the link the move copies from: a load of a field of RAM_FIELDS that links to a record of the state's of
    'size' bytes (the field's own C, the pointer); refused for any other source."""
    field = writer.fields.get(id(source)) if isinstance(source, ir.Load) else None
    target = None
    if field is not None and writer.state_link_field(field):
        if field[0] == pointers.OBJECT and len(field) >= 5:
            family = writer.field_family(field)
            target = pointers.SCOPED_TARGETS.get((field[0], family, field[1])) if family is not None else None
        else:
            target = pointers.TARGETS.get((field[0], field[1]))
    kind = pointers.link_kind(target[0])[0] if target is not None else None
    if kind is None or kind not in pointers.STRUCTS or kind in pointers.ROM_STRUCTS or kind in pointers.BOARD_STRUCTS \
            or pointers.STRUCTS[kind] != size:
        refuse(writer, f"a copy from what is no link to a record of the state's of {size} bytes")
    text = writer.expr(source)
    matched = re.fullmatch(r"address_of\((.*)\)", text)
    return matched.group(1) if matched else text


def emit(writer, statement):
    """C lines for the copy, or None where 'statement' is no move or the function is none of the option's."""
    name = memory.DRAW_RECORD_COPIES.get(writer.function.name)
    if name is None or not isinstance(statement, ir.Effect) or statement.name != "move_string":
        return None
    source, length1, dest, length2, size, fill, downward = statement.args
    if not (isinstance(size, ir.Const) and size.value == 2 and isinstance(fill, ir.Const) and not fill.value
            and isinstance(downward, ir.Const) and not downward.value and isinstance(length1, ir.Const)
            and length1 == length2):
        refuse(writer, "a move that is no upward copy of a constant count of halfwords")
    if any(variable[0] == "r" and variable[1] in (27, 28) for variable in writer.after.get(id(statement), set())):
        refuse(writer, "a copy whose ends the code reads")
    record, kind, record_size = record_text(writer, dest)
    if length1.value * 2 != record_size:
        refuse(writer, f"a copy of {length1.value * 2} bytes into a {kind} of {record_size}")
    taken.add(writer.function.name)
    return [f"{name}({record}, {kept_text(writer, source, record_size)});"]


def check_options():
    """Stops where memory.DRAW_RECORD_COPIES names no C call (decompile.py, before the C)."""
    for function, name in memory.DRAW_RECORD_COPIES.items():
        if not isinstance(function, str) or not isinstance(name, str) or not name.isidentifier():
            raise SystemExit(f"DRAW_RECORD_COPIES: {function!r}: {name!r} is no C call's name")


def check_used():
    """Stops where a function of DRAW_RECORD_COPIES copied nothing so (decompile.py, after the C)."""
    missing = sorted(set(memory.DRAW_RECORD_COPIES) - taken)
    if missing:
        raise SystemExit(f"DRAW_RECORD_COPIES: {', '.join(missing)} copies no record of the state's into one of the "
                         "board's")
