"""The writes of an array of the board's the C prints as a layer's calls (memory.BLOCK_CALLS, step 9, v9b).

The video's registers (31FF00-31FFFF: the control register, the line control, the tile layers' scrolls, the page
selects...) are the video chip's, and since step 9 the layer's memory (video->registers). The game keeps their values
itself, in its own copy (game->video_registers, the work RAM's), and hands them to the layer; how they reach the chip is
the back-end's. In the C the writes are the layer's calls, with the register's number as the game names it and the
value as the game keeps it:
  - a halfword: the call of "write16" (video_register(video_control, video_control_default));
  - a halfword or-ed or and-ed with a constant in place: the calls of "or16" and "and16" (video_register_or(
    video_control, 0x200u)): the register's value is the layer's, never read by the game;
  - a word, two registers from the first (a tile layer's 16.16 scroll, its fraction's halfword first): "write32";
  - a byte, the high or the low byte of a register at a constant place: "write8_high", "write8_low";
  - a copy of halfwords from the game's copy or the program's table into registers one after the other: "copy",
    (first register, values, count).
What stops: a write the option gives no call, a read of the array (the layer's values are not the game's), a byte
written at a place the C does not name, a copy of other values than halfwords; and, after the C, a call that takes
nothing. The PC's back-end (runtime/src/video_devices.c) writes the board's registers with the same words."""
import re

from v60 import ir

from . import memory

ROLES = ("write8_high", "write8_low", "write16", "write32", "or16", "and16", "copy")
taken = set()      # ((kind, role)) the C prints: decompile.py's guard


def unwrap(node):
    while isinstance(node, ir.Op) and node.name in ("zext", "fits", "trunc"):
        node = node.args[0]
    return node


def block_of(address_node):
    """(start, member, kind, count, number) of the array of BLOCK_CALLS 'address_node' is in (a constant address, or a
    constant base and the rest), or None."""
    address = memory.constant_address(address_node)
    if address is None:
        found = memory.based(address_node)
        address = found[0] if found is not None else None
    if address is None:
        return None
    value = memory.array_value(address & ~1)
    return value if value is not None and value[2] in memory.BLOCK_CALLS else None


def stop(writer, message):
    raise SystemExit(f"BLOCK_CALLS: {writer.function.name}: {message}")


def index_text(writer, text, block):
    """The register's number in the C of a value of the array (video->registers[nbg0_scroll_x + layer * 2u])."""
    array = f"{memory.block_owner(block[0])}->{block[1]}"
    found = re.fullmatch(rf"&?{re.escape(array)}\[(.+)\]", text or "")
    if found is None:
        stop(writer, f"a write of {block[2]} at {text or 'a place with no name'}, no value of {array}")
    return found.group(1)


def call(writer, block, role):
    entry = memory.BLOCK_CALLS[block[2]]
    if role not in entry:
        stop(writer, f"a {role} of {block[2]}, which BLOCK_CALLS gives no call")
    taken.add((block[2], role))
    return entry[role]


def bare(text):
    """'text' without the parentheses around the whole of it (an argument needs none)."""
    while text.startswith("(") and text.endswith(")"):
        depth = 0
        for at, character in enumerate(text):
            depth += {"(": 1, ")": -1}.get(character, 0)
            if not depth and at < len(text) - 1:
                return text
        text = text[1:-1]
    return text


def same_place(load, statement):
    return isinstance(load, ir.Load) and load.bits == statement.bits and str(load.address) == str(statement.address)


def store(writer, statement):
    """The lines of 'statement' (a Store) where memory.BLOCK_CALLS makes it a call, else None."""
    block = block_of(statement.address)
    if block is None:
        return None
    address = memory.constant_address(statement.address)
    if statement.bits == 8:
        if address is None:
            stop(writer, f"a byte of {block[2]} written at a place the C does not name")
        index = index_text(writer, memory.array_place(address & ~1), block)
        role = "write8_high" if address & 1 else "write8_low"
        return [f"{call(writer, block, role)}({index}, {writer.stored(statement.value, 8)});"]
    pieces = writer.tiling(statement.address, statement.bits, id(statement)) if address is None else None
    index = index_text(writer, memory.array_place(address) if address is not None else pieces[0][2] if pieces
                       else None, block)
    value = unwrap(statement.value)
    if statement.bits == 16 and isinstance(value, ir.Op) and value.name in ("or", "and") and len(value.args) == 2:
        for load, mask in (value.args, value.args[::-1]):
            if same_place(unwrap(load), statement) and isinstance(mask, ir.Const):
                return [f"{call(writer, block, value.name + '16')}({index}, {writer.stored(mask, 16)});"]
    if any(isinstance(sub, ir.Load) and block_of(sub.address) is not None for sub in ir.walk(statement.value)):
        stop(writer, f"reads {block[2]}, whose values the layer's calls only write")
    if statement.bits not in (16, 32):
        stop(writer, f"a write{statement.bits} of {block[2]}, which BLOCK_CALLS gives no call")
    return [f"{call(writer, block, f'write{statement.bits}')}({index}, {bare(writer.stored(statement.value, statement.bits))});"]


def copy(writer, dest, source_text, count, width):
    """The line of a copy of 'count' values 'width' bytes wide from 'source_text' into the array of BLOCK_CALLS 'dest'
    is in, as its call; None where 'dest' is in none."""
    block = block_of(dest)
    if block is None:
        return None
    if width != 2:
        stop(writer, f"a copy into {block[2]} of values other than halfwords")
    address = memory.constant_address(dest)
    if address is None:
        stop(writer, f"a copy into {block[2]} at a place the C does not name")
    index = index_text(writer, memory.array_place(address), block)
    return f"{call(writer, block, 'copy')}({index}, {source_text}, 0x{count:X}u);"


def table_copy(writer, text, width, dest, count, other):
    """copy_table's line where it copies into an array of BLOCK_CALLS (rom_copies.py's values()), as its call; None
    where 'dest' is in none. 'other': the copy goes down, or the code reads where it ends."""
    block = block_of(dest)
    if block is None:
        return None
    if other or not isinstance(count, ir.Const):
        stop(writer, f"a copy from {text} into {block[2]} down, or whose end the code reads, or of a count not known")
    return copy(writer, dest, text, count.value, width)


def read(writer, load):
    """Stops at a read of an array of BLOCK_CALLS (the expressions' printer)."""
    block = block_of(load.address) if memory.BLOCK_CALLS else None
    if block is not None:
        stop(writer, f"reads {block[2]}, whose values the layer's calls only write")


def check_options():
    """Stops where memory.BLOCK_CALLS names what is not there (decompile.py, before the C)."""
    # (a value's own width: element_bytes is its span of addresses, two for a byte of a memory of HALF_AREAS)
    arrays = {kind: None if memory.half_kind(kind) else memory.element_bytes(kind)
              for _start, _member, kind, _count in memory.board_arrays()} if memory.BLOCK_CALLS else {}
    for kind, entry in sorted(memory.BLOCK_CALLS.items()):
        if kind not in arrays:
            raise SystemExit(f"BLOCK_CALLS: {kind} is no array of BOARD_BLOCKS")
        if arrays[kind] != 2:
            raise SystemExit(f"BLOCK_CALLS: {kind}: its values are not halfwords")
        for role, name in sorted(entry.items()):
            if role not in ROLES:
                raise SystemExit(f"BLOCK_CALLS: {kind}: {role} is none of {', '.join(ROLES)}")
            if not isinstance(name, str) or not name.isidentifier():
                raise SystemExit(f"BLOCK_CALLS: {kind}: the {role} call {name!r} is no name of the C")


def check_used():
    """Stops where a call of memory.BLOCK_CALLS takes nothing of the C (decompile.py, after the C)."""
    for kind, entry in sorted(memory.BLOCK_CALLS.items()):
        for role, name in sorted(entry.items()):
            if (kind, role) not in taken:
                raise SystemExit(f"BLOCK_CALLS: {name}, the {role} call of {kind}, takes nothing")
