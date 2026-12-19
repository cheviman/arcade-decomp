"""
Name:        rom_copies.py
Description: the string moves out of the program's data (memory.ROM_COPIES) as what they do in C: a fill, a
             structure's assignment or a copy of a table's values; and the table of the interrupts' handlers
             (memory.INTERRUPT_TABLE)
Version:     0.1.0
Created:     01-12-2026
Modified:    01-12-2026
Author:      Sebastian Toyos

A string move (MOVCU, MOVCD) whose source is the program's data names that data as its table, never by its
address, and takes its values from there (nothing turns the table back into an address):
- from a block of zeros (memory.ZERO_BLOCK), it is a fill of the destination with 0, in the same units. The
  count has to stay inside the block: a constant one, or one whose largest value is known (most). What a
  constant count copies past the block's end is a copy of the table that starts there, to where the fill ends
  (copy_table(set_halfwords(...), table, count): the fills give the address past their last value);
- from a record that is a structure of the state's (memory.ROM_STATE_RECORDS), whole, over one of the same kind,
  it is an assignment. The assets lay the record out by the structure's fields, as the C has them, so the
  bytes that go are each field's on any processor;
- from a table of values, it is copy_table(destination, table, count) (game/support.h), which writes each
  value whole, at its own width, where the original's bytes of it go: into the work RAM in the host's order,
  as the C keeps it there; into the board's memories through the bus, which splits a wide value into
  halfwords, the low one first, as the move's. So a table whose values are wider than the move's units goes
  anywhere (upwards), and one whose values are narrower only into the work RAM: the board's devices would see
  bytes where the original writes halfwords;
- from a link that the C reads out of a table of links, the same: the elements it leads to are the values;
- from a pointer that the function takes to values of the program's data or of the board's (memory.BOARD_KIN), too.
copy_table's result is the address past the last value (R27), where the code reads it. What fits none of
these stops the decompiler, and so does a copy past its table's end, or of a count nothing bounds.

The program loads the address of its table of interrupts' handlers in a privileged register (SBR): with
INTERRUPT_TABLE, its name, the table is one of functions' numbers (memory.CODE_TABLES) and the C hands it to
the runtime (set_interrupt_table(NAME)), which calls the handler of each vector by its number.
"""
import re

from v60 import ir

from . import block_calls
from . import device_calls
from . import memory
from . import task_starts
from . import pointers
from . import host_clears, string_ends
from . import table_calls

SYSTEM_BASE = 5             # LDPR's number of the register that holds the table's address (SBR)
INTERRUPT_VECTORS = 0x140   # an interrupt's vector: 40 + the byte that the board's controller gives
HELPERS = ("copy_table", "copy_table_backward", "set_interrupt_table")    # of game/support.h


def stop(writer, reason):
    raise SystemExit(f"ROM_COPIES: {writer.function.name}: {reason}")


def parts_of(node):
    """(the rest, the constants added to it) of an address."""
    total = 0
    while isinstance(node, ir.Op) and node.name in ("add", "sub") and isinstance(node.args[1], ir.Const):
        total += node.args[1].value if node.name == "add" else -node.args[1].value
        node = node.args[0]
    if isinstance(node, ir.Const):
        return None, (node.value + total) & 0xFFFFFFFF
    total &= 0xFFFFFFFF
    return node, total - (1 << 32) if total & 0x80000000 else total


def most(writer, node, seen=frozenset()):
    """The largest value 'node' can have where the code reads it: from its constants, its masks, the values its
    registers are set to and the program's data at constant addresses; the largest of its width where nothing
    says."""
    full = ir.MASKS[node.bits]
    if isinstance(node, ir.Const):
        return node.value
    if isinstance(node, ir.Load):
        address = node.address.value & 0xFFFFFF if isinstance(node.address, ir.Const) else None
        return writer.emitter.read32(address) & full if address is not None and memory.program_rom(address) else full
    if isinstance(node, ir.Reg):
        largest = 0
        definitions = writer.vars.uses.get(id(node), ())
        for definition in definitions:
            statement = writer.vars.statement_of(definition[1]) if definition[0] == "def" else None
            if not isinstance(statement, ir.SetReg) or id(statement) in seen:
                return full    # (what the function was called with, what a call leaves, a value worked out from itself)
            largest = max(largest, most(writer, statement.value, seen | {id(statement)}))
        return largest if definitions else full
    if not isinstance(node, ir.Op):
        return full
    name, args = node.name, node.args
    if name in ("zext", "fits", "trunc"):
        found = most(writer, args[0], seen)
    elif name == "and":
        found = min(most(writer, arg, seen) for arg in args)
    elif name == "or":
        found = (1 << max(most(writer, arg, seen) for arg in args).bit_length()) - 1
    elif name == "shr" and isinstance(args[1], ir.Const):
        found = most(writer, args[0], seen) >> (args[1].value & 31)
    elif name == "add" and isinstance(args[1], ir.Const):
        found = most(writer, args[0], seen) + args[1].value
    else:
        return full
    return min(found, full)


def named_places(writer):
    """The addresses in the program's ROM that something is named at, in order: each ends the one before it."""
    emitter = writer.emitter
    if not hasattr(emitter, "copy_places"):
        emitter.copy_places = sorted({*emitter.memory.tables, *pointers.RECORD_TABLES, *emitter.data_labels,
                                      *emitter.functions})    # (and STATE_RECORDS', which are data labels)
    return emitter.copy_places


def live_after(writer, statement):
    """The registers a string move leaves addresses in (R27, R28) that the code reads after it."""
    return {variable[1] for variable in writer.after.get(id(statement), ())
            if variable[0] == "r" and variable[1] in (27, 28)}


def in_shared_record(writer, dest, length):
    """True when 'length' bytes at 'dest' are the work RAM's: a place there, or a place of the record that one of
    the registers the program shares points at (screen, current_object), which is always there."""
    base, offset = parts_of(dest)
    if base is None:
        return memory.work_ram(offset & 0xFFFFFF) and memory.work_ram((offset + length - 1) & 0xFFFFFF)
    if not isinstance(base, ir.Reg) or base.index not in writer.context or base.index not in pointers.CONTEXT_KINDS:
        return False
    size = pointers.STRUCTS[pointers.CONTEXT_KINDS[base.index][0]]
    return 0 <= offset and offset + length <= size


def copy(writer, statement):
    """The C of string move 'statement' out of the program's data, or None when it moves something else."""
    source, length1, dest, length2, size, fill, downward = statement.args
    if isinstance(length1, ir.Const) and not length1.value:
        return None    # (a fill with R26: nothing is copied)
    link = None
    if isinstance(source, ir.Const) and memory.program_rom(source.value & 0xFFFFFF):
        address = memory.own_copy(source.value & 0xFFFFFF)
    else:
        link = writer.link_element(source) or pointed(writer, source)
        if link is None:
            return None
        address = None
    if not all(isinstance(arg, ir.Const) for arg in (size, fill, downward)) or fill.value:
        stop(writer, "a string move from the program's data that fills, or of units not known")
    count = length1
    if length1 != length2:
        if not isinstance(length1, ir.Const) or not isinstance(length2, ir.Const):
            stop(writer, "a string move from the program's data of two lengths, not both known")
        count = length1 if length1.value < length2.value else length2
    largest = most(writer, count)
    ends = live_after(writer, statement)
    if 28 in ends:
        stop(writer, "the code reads where a string move from the program's data ends in it")
    unit = size.value
    if link is not None:
        return from_link(writer, link, dest, count, unit, downward.value, ends)
    if memory.ZERO_BLOCK is not None and memory.ZERO_BLOCK[0] <= address < memory.ZERO_BLOCK[1]:
        return from_zeros(writer, address, dest, count, largest, unit, downward.value, ends)
    return from_table(writer, address, dest, count, largest, unit, downward.value, ends)


def pointed(writer, source):
    """(its name, its kind) where 'source' is a pointer of the function's own to values of a kind of memory.BOARD_KIN
    (a parameter that is also given places of the board's); None for anything else."""
    if not memory.BOARD_KIN or not isinstance(source, ir.Reg):
        return None
    name = writer.vars.use_name(source)
    kind = writer.local_pointers.get(name)
    return (name, kind) if kind in memory.BOARD_KIN else None


def from_zeros(writer, address, dest, count, largest, unit, downward, ends):
    """The fills with 0 of a copy from the block of zeros, with the copy of what comes after the block."""
    if downward or ends:
        stop(writer, "a copy from the block of zeros that goes down, or whose end the code reads")
    sliced = zero_slice(writer, address, dest, count, unit) if memory.TYPED_ZERO_SLICES else None
    if sliced is not None:
        return sliced
    cleared = host_clears.clear(writer, dest, count, unit) if memory.HOST_CLEARS else None
    if cleared is not None:
        return cleared
    cleared = host_clears.members(writer, dest, count, unit) if memory.MEMBER_CLEARS else None
    if cleared is not None:
        return cleared
    if memory.TYPED_MOVES and isinstance(count, ir.Const):
        typed = writer.typed_move(ir.Const(address), dest, count.value * unit)
        if typed is not None:
            return [typed]
    helper = "set_bytes" if unit == 1 else "set_halfwords"
    zeros = (memory.ZERO_BLOCK[1] - address) // unit
    if largest > zeros and (not isinstance(count, ir.Const) or (memory.ZERO_BLOCK[1] - address) % unit):
        stop(writer, f"a copy of up to 0x{largest:X} units from the block of zeros, which has 0x{zeros:X}")
    more = max(largest - zeros, 0)    # (a constant count's)
    # (a fill of an array of the board's areas, where no host part of a record is made again after it)
    synced = (writer.function.name, helper) in memory.ROM_FIELD_SYNCS
    typed = writer.typed_array_fill(dest, unit, count, "0u") if not more and not synced else None
    if typed is not None:
        return [typed]
    if more and not synced and isinstance(dest, ir.Const) and isinstance(count, ir.Const):
        # (over an array of bytes of a memory of HALF_AREAS, the link board's: memset for the zeros, then each of
        # the table's halfwords as the bus writes it, its low byte one byte of the array)
        fill = writer.typed_array_fill(dest, unit, ir.Const(zeros, count.bits), "0u")
        rest = (dest.value + zeros * unit) & 0xFFFFFF
        found = memory.array_value(rest, 16)
        if fill is not None and fill.startswith("memset(") and found is not None and memory.half_kind(found[2]) \
                and found[4] + more <= found[3]:
            return [fill] + from_table(writer, memory.ZERO_BLOCK[1], ("low bytes", f"&{memory.array_place(rest, 16)}"),
                                       ir.Const(more, count.bits), more, unit, 0, ends)
    # (into a device's places: the helper takes the place and gives back the place past the fill, device_places.py)
    place = writer.device_places.move_place(dest)
    called = device_calls.call(writer, f"{helper}_at", place=dest) if place is not None else None
    if called is not None and more:
        stop(writer, "a fill of a device of DEVICE_CALLS out of the block of zeros that goes on with a copy")
    line = (f"{called or helper + '_at'}({place}, " if place is not None else f"{helper}({writer.address_argument(dest)}, ") \
        + f"{writer.exact(ir.Const(zeros, count.bits) if more else count)}, 0u)"
    syncs = writer.call_syncs(helper, line)
    if not more:
        return [f"{line};"] + syncs
    if syncs:
        stop(writer, "a clear of a record's bytes that goes on past the block of zeros")
    return from_table(writer, memory.ZERO_BLOCK[1], ("place", line) if place is not None else line,
                      ir.Const(more, count.bits), more, unit, 0, ends)


def host_part(writer, struct, seen=frozenset()):
    """True when a record of 'struct' holds a field the C keeps in a host part (ROM_FIELDS, RAM_FIELDS), itself or
    in a structure inside it: an object, a record of emitter.record_structs."""
    if struct == "object" or struct in writer.emitter.record_structs:
        return True
    nested = writer.emitter.layouts.nested.get(struct, {})
    return any(inner not in seen and host_part(writer, inner, seen | {struct}) for _, inner, _ in nested.values())


def zero_slice(writer, address, dest, count, unit):
    """memory.TYPED_ZERO_SLICES: the C of a fill with 0 of 'count' units at 'dest' from the block of zeros at
    'address', where they are whole values of one array the C names, one after the other (memset(&NAME[i], 0,
    bytes)), or one record with a host part that the C makes again after the clear (memset(name, 0, sizeof *name)
    and its sync); None for any other, which the fill's other ways take."""
    if not isinstance(count, ir.Const) or count.value * unit > memory.ZERO_BLOCK[1] - address:
        return None
    length = count.value * unit
    helper = "set_bytes" if unit == 1 else "set_halfwords"
    syncs = writer.call_syncs(helper, f"{helper}({writer.address_argument(dest)}, {writer.exact(count)}, 0u)") \
        if (writer.function.name, helper) in memory.ROM_FIELD_SYNCS else []
    used = writer.emitter.__dict__.setdefault("zero_slices_used", set())
    whole = writer.typed_lvalue(dest, length)
    if whole is not None and whole[1][0] == "struct" and not whole[2] and host_part(writer, whole[1][1]):
        # (a record a pointer the C keeps points at, with the sync ROM_FIELD_SYNCS names after the clear)
        # (typed_move would write it as a memset with no sync, and leave the host part as it was)
        if not syncs or not re.fullmatch(r"\*\w+", whole[0]) or syncs != [f"{whole[1][1]}_sync({whole[0][1:]});"]:
            stop(writer, f"a clear of a whole {whole[1][1]}, which has a host part, with no sync of it after it "
                         f"(ROM_FIELD_SYNCS)")
        used.add(writer.entry)
        return [f"memset({whole[0][1:]}, 0, sizeof {whole[0]});"] + syncs
    if whole is not None or syncs:
        return None    # (one thing: typed_move's; a fill the program syncs after: the helper's)
    for width in sorted({1, 2, 4, *pointers.STRUCTS.values()} - {0}, reverse=True):
        if width >= length or length % width:
            continue
        first = writer.typed_lvalue(dest, width)
        start = re.fullmatch(r"(.+)\[(\d+)\]", first[0]) if first is not None and not first[2] else None
        if start is None or first[1][0] not in ("scalar", "struct"):
            continue
        last = writer.typed_lvalue(ir.op("add", (dest, ir.Const(length - width, 32)), 32), width)
        end = re.fullmatch(r"(.+)\[(\d+)\]", last[0]) if last is not None and last[1] == first[1] else None
        if end is None or end.group(1) != start.group(1) \
                or int(end.group(2)) != int(start.group(2)) + length // width - 1:
            continue
        member = re.split(r"->|\.", start.group(1))[-1]
        if first[1][0] == "struct" and host_part(writer, first[1][1]) \
                or any(field[1] == member for field in writer.emitter.record_fields + writer.emitter.rom_fields):
            return None
        used.add(writer.entry)
        return [f"memset(&{first[0]}, 0, 0x{length:X}u);"]
    return None


def array_slice(writer, dest, count, width):
    """memory.TYPED_ARRAY_COPIES: C for a pointer to the first of 'count' values 'width' bytes wide at 'dest', where
    they are values of an array of the family of the object a pointer the C keeps points at, all inside it
    (&current_object->road_surface.page_table[0]); None for any other."""
    base, offset = parts_of(dest)
    held = writer.kept_node(base) if base is not None else None
    if held is None or held[1] != pointers.OBJECT or count <= 0:
        return None
    family = writer.family_through(base, writer.current)
    found = writer.emitter.layouts.scoped_field(pointers.OBJECT, family, offset) if family is not None else None
    if found is None or found[3] != width * 8:
        return None
    for (struct, array_family, start), (bits, number) in pointers.SCOPED_ARRAYS.items():
        if (struct, array_family) == (pointers.OBJECT, family) and bits == width * 8 \
                and start <= offset and (offset - start) % width == 0 and offset + count * width <= start + width * number:
            writer.emitter.__dict__.setdefault("array_copies_used", set()).add(writer.entry)
            return f"&{held[0]}->{found[0]}.{found[1]}[{(offset - start) // width}]"
    return None


def from_table(writer, address, dest, count, largest, unit, downward, ends):
    """The copy of 'count' units from the table at 'address'."""
    places = named_places(writer)
    after = next((place for place in places if place > address), None)
    if address in pointers.STATE_RECORDS:
        name, struct = pointers.STATE_RECORDS[address]
        if ends or downward or count != ir.Const(pointers.STRUCTS[struct] // unit, count.bits) or after is None \
                or address + pointers.STRUCTS[struct] > after:
            stop(writer, f"a copy from {name} that is not the whole {struct}")
        destination = writer.typed_lvalue(dest, pointers.STRUCTS[struct])
        if destination is None or destination[1] != ("struct", struct) or destination[2]:
            stop(writer, f"a copy of {name}'s {struct} over something else")
        return [f"{destination[0]} = {name};"]
    item = writer.emitter.memory.tables.get(address)
    if item is None or address in writer.emitter.memory.code_tables or item.name in pointers.LINK_TABLES:
        stop(writer, f"a copy from {address:06X}, where there is no table of values (table NAME[COUNT] TYPE)")
    if not item.indexed:
        stop(writer, f"a copy from {item.name}, which is one value (table NAME[COUNT] TYPE)")
    end = address + item.count * item.bits // 8 if item.count else after
    if end is None or after is not None and end > after or address + largest * unit > end:
        stop(writer, f"a copy of up to 0x{largest * unit:X} bytes from {item.name}, past its end")
    return values(writer, item.name, item.bits // 8, dest, count, unit, downward, ends)


def from_link(writer, link, dest, count, unit, downward, ends):
    """The copy of 'count' units from what 'link' ((C, structure): writer.link_element) leads to."""
    text, struct = link
    if struct not in pointers.ELEMENTS or not isinstance(count, ir.Const):
        stop(writer, f"a copy through {text} of something other than so many values")
    return values(writer, text, pointers.STRUCTS[struct], dest, count, unit, downward, ends)


def values(writer, text, width, dest, count, unit, downward, ends):
    """copy_table's line: the values 'width' bytes wide that 'count' units from the table 'text' are. 'dest' is an
    address, or the C of one that is even as the units are (where a fill ends), or ("low bytes", C of a pointer into
    an array of bytes of a memory of HALF_AREAS) for copy_table_low_bytes."""
    if memory.TASK_START_FRAMES and text in memory.TASK_START_FRAMES:
        return task_starts.copy_line(writer, text, unit, dest, count, downward, ends)
    if memory.TABLE_CALLS and text in memory.TABLE_CALLS:
        return table_calls.copy_line(writer, text, width, dest, count, unit, downward, ends)    # (TABLE_CALLS)
    at = ""
    if isinstance(dest, tuple) and dest[0] == "low bytes":
        if width != 2 or unit != 2 or downward or ends:
            stop(writer, f"a copy from {text} into an array of bytes of something other than halfwords")
        return [f"copy_table_low_bytes({dest[1]}, {text}, {writer.exact(count)});"]
    if isinstance(dest, tuple):    # ("place", the C of a device's place where a fill ends)
        place, at = dest[1], "_at"
    elif isinstance(dest, str):
        place = dest
    else:
        found = writer.device_places.move_place(dest)
        place, at = (found, "_at") if found is not None else (writer.address_argument(dest), "")
    if at and width != unit:
        stop(writer, f"a copy from {text} into a device's places of other values than its units")
    if downward and (width != 2 or unit != 2 or ends):
        stop(writer, f"a copy down from {text} of something other than halfwords, or whose end the code reads")
    if width != unit:
        if not isinstance(count, ir.Const) or count.value * unit % width:
            stop(writer, f"a copy from {text} of a part of its values, or of a count not known")
        if not in_shared_record(writer, dest, count.value * unit):
            base, offset = parts_of(dest)
            if width < unit or base is not None or offset % 2:
                stop(writer, f"a copy from {text}, whose values are not its units, to a place that may not take them")
        count = ir.Const(count.value * unit // width, 32)
    called = block_calls.table_copy(writer, text, width, dest, count, downward or ends) \
        if memory.BLOCK_CALLS and not at and not isinstance(dest, (str, tuple)) else None
    if called is not None:
        return [called]    # (the program's values into the video's registers: memory.BLOCK_CALLS)
    if memory.TYPED_TABLE_COPIES and not at and not downward and not ends and isinstance(count, ir.Const) \
            and not isinstance(dest, (str, tuple)):
        values_at = writer.typed_slice(dest, count.value, width)
        if values_at is not None:
            writer.emitter.table_copies_used.add(writer.entry)
            return [f"memcpy({values_at}, {text}, 0x{count.value * width:X}u);"]
    record = record_copy(writer, text, width, dest, count) if memory.TYPED_RECORD_COPIES and not at \
        and not downward and not ends and isinstance(count, ir.Const) and not isinstance(dest, (str, tuple)) else None
    if record is not None:
        return record    # (a structure of values as wide as the table's: memory.TYPED_RECORD_COPIES)
    values_at = array_slice(writer, dest, count.value, width) if memory.TYPED_ARRAY_COPIES and not at \
        and not downward and not ends and isinstance(count, ir.Const) and not isinstance(dest, (str, tuple)) else None
    if values_at is not None:
        return [f"memcpy({values_at}, {text}, 0x{count.value * width:X}u);"]
    ended = string_ends.table_copy(writer, text, width, dest, count, ends) \
        if memory.STRING_END_POINTERS and not at and not downward and ends else None
    if ended is not None:
        return ended
    looped = string_ends.pointer_copy(writer, text, width, dest, count, unit)         if memory.KEPT_POINTER_COPIES and not at and not downward and not ends else None
    if looped is not None:
        return looped
    helper = ("copy_table_backward" if downward else "copy_table") + at
    called = device_calls.call(writer, helper, place=dest) if at and not isinstance(dest, (str, tuple)) else None
    line = f"{called or helper}({place}, {text}, {writer.exact(count)});"
    syncs = writer.call_syncs(helper, line)
    return [f"{writer.register_set(27)} = {line}" if 27 in ends else line] + syncs


def state_records(symbols, names):
    """{address: (name, structure)} of memory.ROM_STATE_RECORDS, each a data label and a structure of the state's."""
    records = {}
    for name, struct in sorted(memory.ROM_STATE_RECORDS.items()):
        address = next((place for place, symbol in symbols.items() if symbol.name == name and symbol.kind == "data"), None)
        if address is None or address in names.tables or address in names.record_tables:
            raise SystemExit(f"ROM_STATE_RECORDS: {name} is no data label, or a table too")
        if struct not in {block[2] for block in memory.STATE_BLOCKS}:
            raise SystemExit(f"ROM_STATE_RECORDS: {struct} is no structure of STATE_BLOCKS")
        records[address] = (name, struct)
    return records


def interrupt_functions(program, names):
    """The functions the table of the interrupts' handlers leads to (memory.INTERRUPT_TABLE), for the code table."""
    if memory.INTERRUPT_TABLE is None:
        return set()
    address = next((place for place, (name, _) in names.tables.items() if name == memory.INTERRUPT_TABLE), None)
    if address is None or names.counts.get(address) != INTERRUPT_VECTORS:
        raise SystemExit(f"INTERRUPT_TABLE: symbols.txt has no table {memory.INTERRUPT_TABLE}"
                         f"[{INTERRUPT_VECTORS}], one for each vector an interrupt can have")
    return {program.mem.r32(address + 4 * vector) & 0xFFFFFF for vector in range(INTERRUPT_VECTORS)}


def load_privileged(writer, register, value):
    """The C of LDPR where it loads the address of the table of the interrupts' handlers, or None."""
    if memory.INTERRUPT_TABLE is None or register != ir.Const(SYSTEM_BASE, register.bits):
        return None
    tables = writer.emitter.memory.code_tables
    address = value.value & 0xFFFFFF if isinstance(value, ir.Const) else None
    if address not in tables or tables[address][0] != memory.INTERRUPT_TABLE:
        raise SystemExit(f"INTERRUPT_TABLE: {writer.function.name} loads another value in the system base register, "
                         f"or {memory.INTERRUPT_TABLE} is no table of code")
    return [f"set_interrupt_table({memory.INTERRUPT_TABLE});"]


RECORD_COPIES = set()    # (the functions with a copy over a structure of values: memory.TYPED_RECORD_COPIES)


def values_record(writer, struct, width):
    """True where 'struct' is made only of values 'width' bytes wide (arrays of them too), one after the other from its
    start to its end, with no gap, no part inside another or in a view, no structure inside it and no host part
    (mixer_register_set: halfwords only)."""
    layouts = writer.emitter.layouts
    size = pointers.STRUCTS.get(struct)
    if not size or layouts.nested.get(struct) or layouts.overlays.get(struct) or layouts.scoped.get(struct) \
            or host_part(writer, struct):
        return False
    fields = layouts.fields.get(struct, {})
    at = 0
    for offset in sorted(fields):
        count = layouts.array_count(struct, offset)
        if offset != at or fields[offset] != width * 8 or count == 0:
            return False
        at += width * (count or 1)
    return at == size


def record_copy(writer, text, width, dest, count):
    """memory.TYPED_RECORD_COPIES: the memcpy of 'count' values 'width' bytes wide from the table 'text' where they
    are the whole of a structure of the state's made only of such values at 'dest' (values_record); None for any
    other copy."""
    found = writer.typed_lvalue(dest, count.value * width)
    if found is None or found[1][0] != "struct" or found[2] or not values_record(writer, found[1][1], width):
        return None
    if pointers.STRUCTS.get(found[1][1]) != count.value * width:
        return None    # (a part of the structure, or more than it)
    RECORD_COPIES.add(writer.function.name)
    return [f"memcpy(&{found[0]}, {text}, sizeof {found[0]});"]


def check_record_copies():
    """Stops the decompile where memory.TYPED_RECORD_COPIES is set and no copy is one of a structure of values."""
    if memory.TYPED_RECORD_COPIES and not RECORD_COPIES:
        raise SystemExit("TYPED_RECORD_COPIES: no copy of the program's data over the whole of a structure of the "
                         "state's made only of values as wide as the table's")
