"""memory.STRING_END_POINTERS: a forward string move of bytes (MOVCU, a copy or a fill) along an array of bytes of the
game's state that a pointer the C keeps points into, whose ends (R27 past the destination, R28 past the source) the
code reads, as the C's own: memmove or memset through the pointer, and each end the code reads as that pointer on by
the count, a pointer of the array's kind too (lcd_update: memmove(text_place, text_place + 1, scroll_width);
text_end = text_place + scroll_width;). The original moves the bytes one at a time from the first up, which is what
memmove does where the destination is not after the source; it is so only where both are the one pointer, the
destination at or before the source. Bytes into bytes: the same on a big-endian processor. With it, a copy of a table
of bytes into values of an array of bytes the C names whose end the code reads (table_copy), and a search of bytes
along one (search) whose stop it reads as a pointer.

memory.KEPT_POINTER_COPIES: a copy of halfwords into an array of the board's areas through a pointer the C keeps as
the loop of its values (pointer_copy)."""
import re

from v60 import ir

from . import pointers

# the register a move leaves each end in: R27 past the destination's last byte, R28 past the source's
ENDS = (27, 28)


def shape(statement, sizes=(1,)):
    """(source or None, destination, count) of a forward move of elements of one of 'sizes' bytes (bytes alone where
    the C writes the move itself) that copies (the same count both ways, or with no fill the shorter of two constant
    ones) or only fills (no source), or None."""
    if not isinstance(statement, ir.Effect) or statement.name != "move_string":
        return None
    source, length1, dest, length2, size, fill, downward = statement.args
    if not all(isinstance(arg, ir.Const) for arg in (size, fill, downward)) or size.value not in sizes or downward.value:
        return None
    if length1 == length2:
        return source, dest, length1
    if not fill.value and isinstance(length1, ir.Const) and isinstance(length2, ir.Const):
        return source, dest, ir.Const(min(length1.value, length2.value), 32)    # (no fill: the shorter count)
    if fill.value and length1 == ir.Const(0, length1.bits):
        return None, dest, length2
    return None


def byte_kind(kind):
    """True for the place of a value of an array of bytes of the state's ("elements NAME u8 ram")."""
    return kind is not None and kind[0] in pointers.ELEMENTS and pointers.ELEMENTS[kind[0]] in ("u8", "s8") \
        and kind[0] not in pointers.ROM_STRUCTS and kind[0] not in pointers.BOARD_STRUCTS


def places(statement, state, zeros):
    """{register: place} for the ends of a move shape() takes along an array of bytes of the state's (pointers.py's
    places): where the move leaves R27 and R28, each on the array's kind. Empty for any other statement."""
    from . import memory
    found = shape(statement) if memory.STRING_END_POINTERS else None
    if found is None:
        return {}
    source, dest, count = found
    ends = {}
    for index, node in zip(ENDS, (dest, source)):
        kind = pointers.kind_of(node, state, zeros) if node is not None else None
        if byte_kind(kind):
            ends[index] = (kind[0], 0)    # (a value of an array of bytes: no record to point into)
    return ends


def search_shape(statement):
    """(address, count, value, until_equal) of a search of bytes (SCHCU.B, SKPCU.B) of a constant count for a constant
    byte, or None. It leaves the number of bytes it passed in R27 and the address of the byte it stopped at in R28."""
    if not isinstance(statement, ir.Effect) or statement.name != "search_bytes":
        return None
    address, length, value, until_equal = statement.args[:4]
    if not all(isinstance(arg, ir.Const) for arg in (length, value, until_equal)):
        return None
    return address, length.value, value.value & 0xFF, until_equal.value


def recorded(statement):
    """True for a statement whose ends pointers.py notes for end_of: a move shape() takes, bytes or halfwords, or a
    search of bytes."""
    return shape(statement, (1, 2)) is not None or search_shape(statement) is not None


def end_of(fields, statement, index):
    """The kind of array of bytes register 'index' points into after 'statement', a move shape() takes or the byte
    a search stopped at (R28), by the places pointers.py notes there (its 'fields': places() above, or a local line
    of symbols.txt at the move); None for any other."""
    if not recorded(statement) or index not in ENDS or (search_shape(statement) is not None and index != ENDS[1]):
        return None
    kind = getattr(fields, "string_ends", {}).get(id(statement), {}).get(index)
    return kind[0] if byte_kind(kind) else None


def kept_ends(writer, statement):
    """The ends (R27, R28) the code reads after 'statement' into a pointer of the function's own (end_of's)."""
    live = {variable[1] for variable in writer.after.get(id(statement), set()) if variable[0] == "r"}
    return [index for index in ENDS
            if index in live and writer.register_set(index) in getattr(writer, "local_pointers", {})]


def refuse(writer, statement, what):
    """None where the code reads no end of 'statement' into a pointer of its own (the helper's line writes it, a
    number); else the decompile stops: the helper takes no pointer of the C's."""
    if kept_ends(writer, statement):
        raise SystemExit(f"STRING_END_POINTERS: {writer.function.name}: {what}")
    return None


def pointer_text(writer, node):
    """(C for 'node' as a pointer the C keeps to a value of an array of bytes of the state's plus a constant, the
    pointer's name, the constant), or None."""
    from .emit import constant_parts
    base, offset = constant_parts(node)
    held = writer.kept_node(base) if base is not None else None
    if held is None or not byte_kind((held[1], 0)):
        return None
    if not offset:
        return held[0], held[0], 0
    return (f"{held[0]} + {offset}" if offset > 0 else f"{held[0]} - {-offset}"), held[0], offset


def table_copy(writer, text, width, dest, count, ends):
    """rom_copies.values' line for a copy of a table of bytes of the program's data, 'text', whose destination end
    (R27, alone) the code reads, into values of an array of bytes of the state's that the C names (typed_slice) with
    room for the end in it: memcpy, and the end as a pointer to the value after the last (car_select_entries_run:
    memcpy(&screen->lcd_text[2], entry_lcd_text, 6u); lcd_text_end = &screen->lcd_text[8];). None for any other."""
    if width != 1 or not isinstance(count, ir.Const) or count.value <= 0 or set(ends) != {ENDS[0]} \
            or isinstance(dest, (str, tuple)):
        return refuse(writer, writer.current, "a copy of a table whose end is a pointer the C keeps, of other than "
                                              "a constant count of bytes")
    values_at = writer.typed_slice(dest, count.value, 1)
    end_at = writer.typed_slice(ir.op("add", (dest, ir.Const(count.value, 32)), 32), 1, 1)
    name = writer.register_set(ENDS[0])
    if values_at is None or end_at is None or name not in getattr(writer, "local_pointers", {}):
        return refuse(writer, writer.current, "a copy of a table whose end is a pointer the C keeps, into no array of "
                                              "bytes the C names with room for the end")
    writer.emitter.__dict__.setdefault("string_ends_used", set()).add(writer.entry)
    return [f"memcpy({values_at}, {text}, 0x{count.value:X}u);", f"{name} = {end_at};"]


def emit(writer, statement):
    """The C for a move shape() takes through pointers the C keeps (pointer_text), each end the code reads after it
    being a pointer of the function's own of that kind; None for any other."""
    if shape(statement, (1, 2)) is not None and shape(statement) is None:
        return refuse(writer, statement, "a move of halfwords whose end is a pointer the C keeps")
    found = shape(statement)
    if found is None:
        return None
    source, dest, count = found
    target = pointer_text(writer, dest)
    if target is None:
        return refuse(writer, statement, "a move whose end is a pointer the C keeps, along no pointer it keeps to an "
                                         "array of bytes")
    length = writer.exact(count)
    if source is None:
        lines = [f"memset({target[0]}, {writer.fill_register()}, {length});"]
    else:
        origin = pointer_text(writer, source)
        if origin is None or origin[1] != target[1] or target[2] > origin[2]:
            # (memmove copies as the original does only with the destination at or before the source)
            return refuse(writer, statement, "a copy whose end is a pointer the C keeps, from another pointer or "
                                             "into a place after its source")
        lines = [f"memmove({target[0]}, {origin[0]}, {length});"]
    live = writer.after.get(id(statement), set())
    for index, place in zip(ENDS, (target, origin if source is not None else None)):
        if not any(variable[0] == "r" and variable[1] == index for variable in live):
            continue
        name = writer.register_set(index)
        if place is None or name not in getattr(writer, "local_pointers", {}):
            return refuse(writer, statement, "a move whose ends are a pointer the C keeps and a number")
        lines.append(f"{name} = {place[0]} + {length};")
    writer.emitter.__dict__.setdefault("string_ends_used", set()).add(writer.entry)
    return lines


def byte_array(writer, node, count):
    """The C of an array of bytes of the state's 'node' is the first value of, with 'count' values from there (its
    first and its last are NAME[0] and NAME[count - 1]): one the C names (typed_slice), or one of the structure
    below a pointer the C keeps (kept_place: object_area_of(screen)->slots). None for any other."""
    from .emit import constant_parts
    first = writer.typed_slice(node, count, 1)
    start = re.fullmatch(r"&(.+)\[0\]", first) if first is not None else None
    if start is not None:
        return start.group(1)
    base, offset = constant_parts(node)
    if not isinstance(base, ir.Reg):
        return None
    if offset >= 0x80000000:
        offset -= 0x100000000
    places = [writer.kept_place(base, offset), writer.kept_place(base, offset + count - 1)]
    found = [re.fullmatch(r"address_of\(&(.+)\[(\d+)\]\)", place) if place is not None else None for place in places]
    if None in found or found[0].group(1) != found[1].group(1) or int(found[0].group(2)) != 0             or int(found[1].group(2)) != count - 1:
        return None
    return found[0].group(1)


def search(writer, statement):
    """The C for a search of bytes (search_shape) along values of an array of bytes of the state's the C names
    (typed_slice), as long as the array, whose count of bytes passed the code reads (R27) and whose stop, where it
    reads it (R28), a pointer of the function's own: the loop it is and the pointer to where it stopped
    (start_object: while (free_index < 0x7Cu && object_area_of(screen)->slots[free_index] != 0u) free_index++;
    free_flag = &object_area_of(screen)->slots[free_index];). None for any other."""
    found = search_shape(statement)
    if found is None:
        return None
    address, count, value, until_equal = found
    live = {variable[1] for variable in writer.after.get(id(statement), set()) if variable[0] == "r"}
    array = byte_array(writer, address, count) if count > 0 and ENDS[0] in live else None
    if array is None:
        return refuse(writer, statement, "a search whose stop is a pointer the C keeps, along no array of bytes the "
                                         "C names as long as the search")
    index = writer.register_set(ENDS[0])
    stop = writer.register_set(ENDS[1])
    if ENDS[1] in live and stop not in getattr(writer, "local_pointers", {}):
        return None
    compare = "!=" if until_equal else "=="
    byte = f"0x{value:X}u" if value > 9 else f"{value}u"
    lines = [f"{index} = 0u;", f"while ({index} < 0x{count:X}u && {array}[{index}] {compare} {byte})",
             f"\t{index}++;"]
    if ENDS[1] in live:
        lines.append(f"{stop} = &{array}[{index}];")
    writer.emitter.__dict__.setdefault("string_ends_used", set()).add(writer.entry)
    return lines


def pointer_copy(writer, text, width, dest, count, unit):
    """memory.KEPT_POINTER_COPIES: rom_copies.values' lines for a copy of a constant count of halfwords from 'text', a
    pointer the C keeps or a table of the program's data by its name, into values of an array of the board's areas a
    pointer the C keeps points at: the loop of the values, one at a time from the first up as the original copies
    them, which is what it does whatever the two overlap (bookkeeping_copy: for (uint32_t repeat = 0; repeat < 0x3Eu;
    repeat++) destination[repeat] = source[repeat];). The C's own writes: the byte-order check sees each value. None
    for any other."""
    from . import memory
    if width != 2 or unit != 2 or not isinstance(count, ir.Const) or count.value <= 0 or not re.fullmatch(r"\w+", text):
        return None
    held = writer.kept_node(dest)
    if held is None or held[1] not in memory.array_kinds() or memory.element_bytes(held[1]) != 2:
        return None
    writer.emitter.__dict__.setdefault("pointer_copies_used", set()).add(writer.entry)
    return [f"for (uint32_t repeat = 0; repeat < 0x{count.value:X}u; repeat++)",
            f"\t{held[0]}[repeat] = {text}[repeat];"]
