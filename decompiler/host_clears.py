"""memory.HOST_CLEARS: a fill with 0 from the block of zeros over a constant range of the work RAM that holds variables
HOST keeps in the host's memory (HOST_VARIABLES) as what it clears: each variable of the range its own assignment of
0 (world->link_off = 0u, game->machine_count = 0u; an array a memset of its own), in the order of their addresses,
where the helper's line (set_halfwords(machine_count_ADDRESS, 0x20u, 0u)) writes the state's bytes and brackets them
with the host's. Nothing moves between the host and the state. The bytes no variable names (the holes) get no write:
it holds only where nothing the decompiler sees reaches them, so they stay 0 from the boot's clears on: no name
over them (a narrower one, a family's own), no read or write of the program at a constant address or through a
register it knows (Memory.reached), and no string move with a constant destination that is not itself a clear from
the block of zeros. A variable the range takes in part, or a hole something reaches, stops the decompile."""
from v60 import ir

from . import memory, pointers


def stop(writer, reason):
    raise SystemExit(f"HOST_CLEARS: {writer.function.name}: {reason}")


def size_of(item):
    """The item's bytes, or None for an array with no count of its own."""
    count = item.count if item.indexed else 1
    return None if count is None else item.bits // 8 * count


def moves_into(writer, holes):
    """The first string move of the program with a constant destination whose bytes may reach 'holes' and that is
    no clear from the block of zeros: (the function's name, the destination), or None."""
    high = max(holes)
    for function in writer.emitter.functions.values():
        for block in function.blocks.values():
            for statement in block.statements:
                if not isinstance(statement, ir.Effect) or statement.name != "move_string":
                    continue
                source, length1, dest, length2, size = statement.args[:5]
                if not isinstance(dest, ir.Const):
                    continue
                start = dest.value & memory.ADDRESS_MASK
                lengths = [length.value for length in (length1, length2) if isinstance(length, ir.Const)]
                if isinstance(size, ir.Const) and lengths:
                    end = start + max(lengths) * size.value
                    if not any(start <= byte < end for byte in holes):
                        continue
                elif start > high:
                    continue
                if isinstance(source, ir.Const) and memory.ZERO_BLOCK is not None \
                        and memory.ZERO_BLOCK[0] <= source.value < memory.ZERO_BLOCK[1]:
                    continue    # (a clear: the holes stay 0)
                if restore(function, statement):
                    continue    # (the bytes as they were: the memory test's)
                return function.name, start
    return None


def restore(function, statement):
    """True where the move puts back what another move of the same function saved: one from this move's destination
    to its source, of the same lengths and units (test_mode_memory_test: the work RAM into the sprites' memory, and
    back after its test)."""
    source, length1, dest, length2, size = statement.args[:5]
    for block in function.blocks.values():
        for other in block.statements:
            if other is not statement and isinstance(other, ir.Effect) and other.name == "move_string" \
                    and other.args[:5] == (dest, length1, source, length2, size):
                return True
    return False


def clear(writer, dest, count, unit):
    """The C of the fill with 0 of 'count' units at 'dest' as the assignments of its variables, where it is a constant
    range of the work RAM with a variable of HOST's in it; None for any other fill."""
    if not isinstance(dest, ir.Const) or not isinstance(count, ir.Const) or memory.HOST is None:
        return None
    start = dest.value & memory.ADDRESS_MASK
    end = start + count.value * unit
    if not memory.work_ram(start) or not memory.work_ram(end - 1):
        return None
    named = writer.emitter.memory
    inside = lambda item: item.address < end and start < item.address + (size_of(item) or 1)
    tops = sorted((item for item in named.variables.values() if inside(item)), key=lambda item: item.address)
    if not any(item.host for item in tops):
        return None
    if writer.function.name in memory.HOST_SYNCED:
        stop(writer, "a clear of the host's variables in a function whose body the projection brackets")
    lines, covered = [], set()
    for item in tops:
        size = size_of(item)
        if size is None or item.address < start or item.address + size > end:
            stop(writer, f"a clear that takes a part of {item.name}")
        lines.append(f"memset({item.c}, 0, sizeof {item.c});" if item.indexed else f"{item.c} = 0u;")
        covered.update(range(item.address, item.address + size))
    holes = set(range(start, end)) - covered
    if not holes:
        return lines
    for item in named.state_items():
        size = size_of(item) or 1
        if item not in tops and any(item.address <= byte < item.address + size for byte in holes):
            stop(writer, f"a clear over a hole that {item.name} names")
    for address, widths in named.reached.items():
        if any(address <= byte < address + max(widths) // 8 for byte in holes):
            stop(writer, f"a clear over a hole the program reaches at 0x{address:X}")
    found = moves_into(writer, holes)
    if found is not None:
        stop(writer, f"a clear over a hole that {found[0]} moves bytes into (at 0x{found[1]:X})")
    writer.emitter.__dict__.setdefault("host_clears_used", set()).add(writer.entry)
    return lines


def place_of(writer, dest):
    """(structure, offset in it, the C before a member's name) where 'dest' is a place of a structure of the state's a
    pointer the C keeps points at (screen->), or of the one below it (pointers.BELOW: object_area_of(screen)->);
    None for anything else."""
    from .emit import constant_parts
    base, offset = constant_parts(dest)
    if not isinstance(base, ir.Reg):
        return None
    if offset >= 0x80000000:
        offset -= 0x100000000
    found = writer.kept_node(base)
    if found is None or found[1] not in pointers.STRUCTS or found[1] in pointers.ROM_STRUCTS \
            or found[1] in pointers.BOARD_STRUCTS or found[1] in pointers.ELEMENTS:
        return None
    name, struct = found
    if offset >= 0:
        return struct, offset, f"{name}->"
    if not memory.STATE_BELOW or struct not in pointers.BELOW:
        return None
    size, under = pointers.BELOW[struct]
    if -offset > size:
        return None
    writer.emitter.below_used.add(under)
    return under, size + offset, f"{under}_of({name})->"


def named(writer, struct, offset):
    """The name of 'struct' that holds the byte at 'offset' (a field, an array's value, one of a family's view, a
    structure inside it and its own), or None."""
    layouts = writer.emitter.layouts
    for start, (_, inner, count) in layouts.nested.get(struct, {}).items():
        size = pointers.STRUCTS.get(inner, 0)
        if size and start <= offset < start + size * count:
            return named(writer, inner, (offset - start) % size)
    found = layouts.lookup(struct, offset) or pointers.array_holding(struct, offset)
    if found is not None:
        return layouts.names.get(struct, {}).get(found[0], "?")
    for family in layouts.scoped.get(struct, {}):
        if layouts.scoped_field(struct, family, offset) is not None:
            return family
    for (start, bits), (name, _) in layouts.overlays.get(struct, {}).items():
        if start <= offset < start + bits // 8:
            return name
    return None


def members(writer, dest, count, unit):
    """memory.MEMBER_CLEARS: the C of a fill with 0 of 'count' units at 'dest', a place of a structure of the state's
    a pointer the C keeps points at or is above (place_of), as what it clears: each member of the range its own
    assignment of 0 (a value) or memset (an array of values, a structure with no host part), in their order, and no
    write to the bytes no name of the structure holds (clear_objects' 7C halfwords from the slots: the slots, then the
    spare object's first four fields). A member the range takes in part stops the decompile; None for any other fill."""
    from . import rom_copies
    if not isinstance(count, ir.Const):
        return None
    found = place_of(writer, dest)
    if found is None:
        return None
    struct, start, prefix = found
    length = count.value * unit
    if start + length > pointers.STRUCTS[struct] or writer.typed_lvalue(dest, length) is not None:
        return None    # (past the structure, or one thing: the fill's other ways)
    lines, holes, at = [], [], 0
    while at < length:
        typed = None
        for size in range(length - at, 0, -1):
            typed = writer.layout_lvalue(struct, start + at, size, prefix)
            if typed is not None:
                break
        if typed is None:
            name = named(writer, struct, start + at)
            if name is not None:
                stop(writer, f"a clear that takes a part of {name}")
            holes.append(start + at)
            at += 1
            continue
        text, key, _ = typed
        if key[0] == "scalar":
            lines.append(f"{text} = 0u;")
        elif key[0] == "array" and key[1][0] == "scalar":
            lines.append(f"memset({text}, 0, sizeof {text});")
        elif key[0] == "struct" and not rom_copies.host_part(writer, key[1]):
            lines.append(f"memset(&{text}, 0, sizeof {text});")
        else:
            return None
        at += size
    if not holes and len(lines) < 2:
        return None
    writer.emitter.__dict__.setdefault("member_clears_used", set()).add(writer.entry)
    return lines
