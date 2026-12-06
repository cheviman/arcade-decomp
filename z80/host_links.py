# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        host_links.py
Description: the sound program's state variables that hold a record's address as typed pointers in a host part
Version:     0.2.0
Created:     05-12-2026
Modified:    06-12-2026
Author:      Sebastian Toyos

The state is struct sound over the board's shared RAM (memory.STATE, "sound"); the C reaches its bytes as
sound->member. A few of those bytes hold the address of a record of an array of the state (next_voice at E028,
a u16 that holds the address of a struct voice of sound->voices[30]). The C keeps a typed pointer for each in
struct sound_host, reached through the pointer sound_host (sound_host->next_voice), and the bytes in struct
sound stay the board's: sound_project / sound_unproject (src/sound/host.c) put the pointer's address into them
and take it back. LINKS maps the address of each link to (name, struct, offset); configure fills it from
memory.STATE_HOST_LINKS, the rest reads and writes through it. With memory.STATE_HOST_ROM_LINKS a link may hold a
place of a table of the program's data instead (engine_sweep_position at E784, a place of engine_sweep_revs, whose
elements sound_symbols.txt names as its target): a const pointer into the table, &engine_sweep_revs[0x268] for its
constant addresses; ROM maps those links' addresses to their table.
"""
from decompiler import cprint
from decompiler import memory
from decompiler import pointers
from v60 import ir

LINKS = {}    # address -> (name, struct, offset) of each link
ROM = {}      # address -> (table, address, count) of each link into a table of the program's data
TYPES = {}    # kind -> the C type of its elements, for those links' kinds


def configure(names, arrays):
    """Fills LINKS from memory.STATE_HOST_LINKS: for each name, the one variable of that name whose target
    names.targets types as a record of an array of the state, maybe OFFSET bytes into it with
    memory.STATE_HOST_LINK_OFFSETS (the type text is uPOINTER_BITS, the target's struct is in arrays), else
    SystemExit; LINKS[address] = (name, struct, offset). With memory.STATE_HOST_ROM_LINKS, a target that is the
    elements of one table of the program's data with a count (rom_table) too: ROM[address] = that table, and the
    guard: at least one such link, else SystemExit."""
    LINKS.clear()
    ROM.clear()
    for name in sorted(memory.STATE_HOST_LINKS):
        addresses = [address for address, (variable, _) in names.variables.items() if variable == name]
        if len(addresses) != 1:
            raise SystemExit(f"SOUND_HOST_LINKS: {name} is no variable of sound_symbols.txt")
        address = addresses[0]
        target = names.targets.get(("global", address))
        kind = pointers.link_kind(target[0]) if target is not None else None
        table = rom_table(names, kind[0]) if memory.STATE_HOST_ROM_LINKS and target is not None \
            and len(kind) == 2 and not kind[1] and kind[0] not in arrays else None
        if (names.variables[address][1] != f"u{pointers.POINTER_BITS}"
                or target is None or len(kind) != 2 or (kind[0] not in arrays and table is None)):
            raise SystemExit(f"SOUND_HOST_LINKS: {name} is no u{pointers.POINTER_BITS} that sound_symbols.txt "
                             f"types as a record of an array of the state" + (
                                 " or as the elements of one table of the program's data with a count"
                                 if memory.STATE_HOST_ROM_LINKS else ""))
        struct, offset = kind
        if table is not None:
            ROM[address] = table
            TYPES[struct] = pointers.element_ctype(struct, pointers.Layouts.TYPES)
            LINKS[address] = (name, struct, 0)
            continue
        if offset and not memory.STATE_HOST_LINK_OFFSETS:
            raise SystemExit(f"SOUND_HOST_LINKS: {name} is no u{pointers.POINTER_BITS} that sound_symbols.txt "
                             f"types as a record of an array of the state")
        if not 0 <= offset < pointers.STRUCTS[struct]:
            raise SystemExit(f"SOUND_HOST_LINKS: {name} points {offset:X} bytes into a {struct}, past its end")
        LINKS[address] = (name, struct, offset)
    if memory.STATE_HOST_ROM_LINKS and not ROM:
        raise SystemExit("SOUND_HOST_ROM_LINKS: no link holds a place of a table of the program's data")


def rom_table(names, kind):
    """(name, address, count) of the one table of the program's data whose elements are 'kind' (symbols.txt: a
    table line with that type and a count, NAME[COUNT]: names.record_tables), or None."""
    found = [(table, address, names.counts[address]) for address, (table, element) in names.record_tables.items()
             if element == kind and address in names.counts]
    return found[0] if len(found) == 1 and kind in pointers.ELEMENTS else None


def rom_place(writer, name, address, value):
    """The C for the constant address 'value' a link into a table of the program's data (ROM[address]) is
    stored: &table[n], or the table at its start; another address raises SystemExit."""
    table, first, count = ROM[address]
    if not first <= value < first + count:
        raise SystemExit(f"SOUND_HOST_LINKS: {writer.function.name}: {name} stored from {value:04X}, out of {table}")
    return table if value == first else f"&{table}[{number(value - first)}]"


def host(name):
    """The C name of the pointer 'name' in the host part: sound_host->NAME."""
    return f"{memory.STATE}_host->{name}"


def covered(first, size):
    """The list of (address, name, struct, offset) of LINKS whose bytes [address, address + POINTER_BITS // 8)
    overlap [first, first + size)."""
    width = pointers.POINTER_BITS // 8
    found = []
    for address, (name, struct, offset) in LINKS.items():
        if address < first + size and first < address + width:
            found.append((address, name, struct, offset))
    return found


def load(writer, node, struct, shift):
    """The C for the pointer to 'struct' read from a link (FunctionWriter.pointer_value's case), or None. None
    unless LINKS and node is an ir.Load whose address is an ir.Const in LINKS; a load of another width, to
    another struct or as far into it as the link is not raises SystemExit; else the pointer's name in the host
    part, marked as read."""
    if not LINKS or not isinstance(node, ir.Load) or not isinstance(node.address, ir.Const) \
            or node.address.value not in LINKS:
        return None
    name, target, offset = LINKS[node.address.value]
    if node.bits != pointers.POINTER_BITS or target != struct or shift != -offset:
        raise SystemExit(f"SOUND_HOST_LINKS: {writer.function.name}: {name} read as a pointer to {struct}")
    writer.emitter.host_links_used.add((name, "read"))
    return host(name)


def store(writer, statement):
    """The C lines of a store into a link, or None. None unless LINKS, statement is an ir.Store with an ir.Const
    address and covered(address, statement.bits // 8) is not empty; a store that is not exactly one link of
    POINTER_BITS raises SystemExit; else the pointer's value through writer.pointer_value (a number raises
    SystemExit), marked as stored."""
    if not LINKS or not isinstance(statement, ir.Store) or not isinstance(statement.address, ir.Const):
        return None
    address = statement.address.value
    found = covered(address, statement.bits // 8)
    if not found:
        return None
    if len(found) != 1 or found[0][0] != address or statement.bits != pointers.POINTER_BITS:
        raise SystemExit(f"SOUND_HOST_LINKS: {writer.function.name}: a store of {statement.bits} bits at "
                         f"{address:04X} over {found[0][1]}")
    _, name, struct, offset = found[0]
    if address in ROM and isinstance(statement.value, ir.Const):
        writer.emitter.host_links_used.add((name, "store"))
        return [f"{host(name)} = {rom_place(writer, name, address, statement.value.value)};"]
    text = writer.pointer_value(statement.value, struct, -offset)
    if text.startswith(("pointer_to(", "record_in_page(", "rom_pointer(")):
        raise SystemExit(f"SOUND_HOST_LINKS: {writer.function.name}: {name} stored from a number ({text})")
    writer.emitter.host_links_used.add((name, "store"))
    return [f"{host(name)} = {text};"]


def reached(writer, node):
    """Called for a load printed as a number: raises SystemExit when LINKS and node is an ir.Load with an
    ir.Const address whose bytes cover a link; returns None otherwise."""
    found = covered(node.address.value, node.bits // 8) \
        if LINKS and isinstance(node, ir.Load) and isinstance(node.address, ir.Const) else []
    if found:
        raise SystemExit(f"SOUND_HOST_LINKS: {writer.function.name}: {found[0][1]} read as a number")
    return None


def cleared(store, move):
    """The C lines after a fill (a byte stored at a constant address, then a move_block that copies it upward:
    move.args = (source, destination, count, upward), the fill covers count.value + 1 bytes from
    store.address.value). [] unless LINKS and store.address is an ir.Const and move.args[2] is an ir.Const; for
    each covered link: a zero fill clears the pointer to NULL, another value raises SystemExit."""
    if not LINKS or not isinstance(store.address, ir.Const) or not isinstance(move.args[2], ir.Const):
        return []
    address = store.address.value
    length = move.args[2].value + 1
    found = covered(address, length)
    if not found:
        return []
    lines = []
    for _, name, _, _ in found:
        if isinstance(store.value, ir.Const) and store.value.value == 0:
            lines.append(f"{host(name)} = NULL;")
        else:
            raise SystemExit(f"SOUND_HOST_LINKS: a fill of {address:04X}-"
                             f"{address + length - 1:04X} over {name} with another value than 0")
    return lines


def moved(writer, move):
    """A move_block (move.args as in cleared) whose destination and count are ir.Const and whose destination
    bytes cover a link: raises SystemExit; else None."""
    if not LINKS:
        return None
    if not (isinstance(move.args[1], ir.Const) and isinstance(move.args[2], ir.Const)):
        return None
    destination = move.args[1].value
    count = move.args[2].value
    found = covered(destination, count)
    if found:
        raise SystemExit(f"SOUND_HOST_LINKS: {writer.function.name}: a move over {found[0][1]}")
    return None


def low_byte_test(writer, node):
    """A cprint.Value or None: for an ir.Op named "eq" or "ne" with two args, in either order (low, constant)
    where low is ir.Op named "trunc" with bits 8 and constant an ir.Const: the pointer writer.kept_node holds,
    when its struct is one of the LINKS' and the array has exactly one record whose low byte matches the
    constant, the C of the comparison against that record's pointer, marked as a test."""
    if not LINKS or not isinstance(node, ir.Op) or node.name not in ("eq", "ne") or len(node.args) != 2:
        return None
    for low, constant in (node.args, node.args[::-1]):
        if not (isinstance(low, ir.Op) and low.name == "trunc" and low.bits == 8
                and isinstance(constant, ir.Const)):
            continue
        kept = writer.kept_node(low.args[0])
        if kept is None:
            continue
        name, struct = kept
        if struct not in {kind for address, (_, kind, _) in LINKS.items() if address not in ROM}:
            continue
        first, count = pointers.ARRAYS[struct]
        size = pointers.STRUCTS[struct]
        numbers = [n for n in range(count + 1) if (first + n * size) & 0xFF == constant.value]
        if len(numbers) != 1:
            raise SystemExit(f"SOUND_HOST_LINKS: {writer.function.name}: the low byte {constant.value:02X} of "
                             f"{name} is {len(numbers)} records' of {struct}s")
        place = writer.pointer_value(ir.Const(first + numbers[0] * size, pointers.POINTER_BITS), struct)
        if place.startswith("pointer_to("):
            raise SystemExit(f"SOUND_HOST_LINKS: {writer.function.name}: the low byte {constant.value:02X} of "
                             f"{name} is past the array")
        writer.emitter.host_links_used.add((struct, "test"))
        return cprint.Value(f"{name} {'==' if node.name == 'eq' else '!='} {place}", cprint.EQUALITY, True, "int")
    return None


def check(emitter):
    """The guard: when memory.STATE_HOST_LINKS, every link needs both (name, "read") and (name, "store") in
    emitter.host_links_used; with memory.STATE_HOST_LINK_OFFSETS, a link with an offset; else SystemExit."""
    if not memory.STATE_HOST_LINKS:
        return
    for name, _, _ in LINKS.values():
        if (name, "read") not in emitter.host_links_used:
            raise SystemExit(f"SOUND_HOST_LINKS: {name} is never read as a pointer")
        if (name, "store") not in emitter.host_links_used:
            raise SystemExit(f"SOUND_HOST_LINKS: {name} is never stored as a pointer")
    if memory.STATE_HOST_LINK_OFFSETS and not any(offset for _, _, offset in LINKS.values()):
        raise SystemExit("SOUND_HOST_LINK_OFFSETS: no link holds an address past its record's start")


def declarations():
    """The lines for sound.h: [] without LINKS; else the comment, struct sound_host with one pointer per link,
    the extern sound_host, and sound_project / sound_unproject."""
    if not LINKS:
        return []
    state = memory.STATE
    lines = [
        "/* the links into the state the C keeps as pointers where the original holds an address",
        f"   (memory.STATE_HOST_LINKS): {state}_project puts their addresses into the state's bytes, where the board",
        f"   and the V70 read them, and {state}_unproject takes them back (runtime/src/sound_cpu.c, around each run",
        "   of the program) */",
        f"struct {state}_host",
        "{",
    ]
    for address, (name, struct, offset) in sorted(LINKS.items()):
        if address in ROM:
            lines.append(f"\tconst {TYPES[struct]} *{name};    /* {address:04X}: into {ROM[address][0]} */")
        elif offset:
            lines.append(f"\tstruct {struct} *{name};    /* {address:04X}: {offset:X} bytes into it */")
        else:
            lines.append(f"\tstruct {struct} *{name};    /* {address:04X} */")
    lines += [
        "};",
        "",
        f"extern struct {state}_host *{state}_host;",
        "",
        f"void {state}_project(void);",
        f"void {state}_unproject(void);",
    ]
    return lines


def number(value):
    """A small number as the C writes it: 4u, 0xDu."""
    return f"{value}u" if value < 10 else f"0x{value:X}u"


def unproject_rom(name):
    """sound_unproject's line for the link 'name' into a table of the program's data (the place of the table
    whose address the state's bytes hold, by the same helper as the state's records), or None for a link into the
    state."""
    found = [address for address, (link, _, _) in LINKS.items() if link == name and address in ROM]
    if not found:
        return None
    table, _, count = ROM[found[0]]
    if not memory.STATE_HOST_LINK_OFFSETS:
        return (f"\t{host(name)} = record_at({memory.STATE}->{name}, {table}, sizeof {table}[0],\n"
                f"\t\t{number(count)});\n")
    return (f"\t{host(name)} = link_record({memory.STATE}->{name}, 0u, {table},\n"
            f"\t\tsizeof {table}[0], {number(count)});\n")


def source(header):
    """The text of host.c: None without LINKS; else the header, the includes, the static first_sound_host and
    the pointer sound_host, the helpers (record_at and the two functions, or link_address and link_record with
    memory.STATE_HOST_LINK_OFFSETS), and sound_project / sound_unproject with one line per link, in the
    project's C style (tabs, Allman braces)."""
    if not LINKS:
        return None
    text = header("host.c", "the links into the state the C keeps as pointers, and their addresses in the "
                 "state's bytes")
    text += '#include "sound.h"\n\n'
    state = memory.STATE
    text += f"/* the host part, the runtime's one */\nstatic struct {state}_host first_{state}_host;\n"
    text += f"struct {state}_host *{state}_host = &first_{state}_host;\n\n"
    # (with links into the program's data, the helper takes their tables too: 'first' const, as strchr's)
    first = "const void *first" if ROM else "void *first"
    data = " (the array, or a table of the program's data)" if ROM else ""
    if not memory.STATE_HOST_LINK_OFFSETS:
        text += ("/* the record of the array at 'first' ('count' records of 'size' bytes) whose start is "
                 f"'address'; none for\n")
        text += f"   any other address{data} */\n"
        text += f"static void *record_at(uint16_t address, {first}, size_t size, size_t count)\n"
        text += "{\n"
        text += "\tconst uint16_t offset = (uint16_t)(address - address_of(first));\n\n"
        text += "\tif (offset % size == 0 && offset / size < count)\n"
        text += "\t\treturn (uint8_t *)first + offset;\n"
        text += "\treturn NULL;\n"
        text += "}\n\n"
        text += ("/* Puts each link's pointer's address into the state's bytes, where the board and the V70 "
                 "read it (none: the\n")
        text += "   bytes stay as they are) */\n"
        text += f"void {state}_project(void)\n"
        text += "{\n"
        for name, _, _ in sorted(LINKS.values()):
            text += f"\tif ({host(name)} != NULL)\n"
            text += f"\t\t{state}->{name} = address_of({host(name)});\n"
        text += "}\n\n"
        text += ("/* Takes each link's pointer back from the state's bytes: the record whose address they hold, "
                 "or none */\n")
        text += f"void {state}_unproject(void)\n"
        text += "{\n"
        for name, struct, _ in sorted(LINKS.values()):
            if unproject_rom(name) is not None:
                text += unproject_rom(name)
                continue
            array = f"{struct}s"
            text += f"\t{host(name)} = record_at({state}->{name}, {state}->{array}, sizeof {state}->{array}[0],\n"
            text += f"\t\tsizeof {state}->{array} / sizeof {state}->{array}[0]);\n"
        text += "}\n"
    else:
        text += ("/* the address the state's bytes hold for a link: 'bias' bytes into the record 'pointer' "
                 "points at; for none, what\n")
        text += "   the bytes hold ('held') */\n"
        text += "static uint16_t link_address(const void *pointer, uint16_t bias, uint16_t held)\n"
        text += "{\n"
        text += "\treturn pointer != NULL ? address_of(pointer) + bias : held;\n"
        text += "}\n\n"
        text += ("/* the record of the array at 'first' ('count' records of 'size' bytes) whose start is 'bias' "
                 "bytes before\n")
        text += f"   'address'; none for any other address{data} */\n"
        text += f"static void *link_record(uint16_t address, uint16_t bias, {first}, size_t size, size_t count)\n"
        text += "{\n"
        text += "\tconst uint16_t offset = (uint16_t)(address - bias - address_of(first));\n\n"
        text += "\tif (offset % size == 0 && offset / size < count)\n"
        text += "\t\treturn (uint8_t *)first + offset;\n"
        text += "\treturn NULL;\n"
        text += "}\n\n"
        text += ("/* Puts each link's pointer's address into the state's bytes, where the board and the V70 "
                 "read it (none: the\n")
        text += "   bytes stay as they are) */\n"
        text += f"void {state}_project(void)\n"
        text += "{\n"
        for name, _, offset in sorted(LINKS.values()):
            text += f"\t{state}->{name} = link_address({host(name)}, {number(offset)}, {state}->{name});\n"
        text += "}\n\n"
        text += ("/* Takes each link's pointer back from the state's bytes: the record whose address they hold, "
                 "or none */\n")
        text += f"void {state}_unproject(void)\n"
        text += "{\n"
        for name, struct, offset in sorted(LINKS.values()):
            if unproject_rom(name) is not None:
                text += unproject_rom(name)
                continue
            array = f"{struct}s"
            text += f"\t{host(name)} = link_record({state}->{name}, {number(offset)}, {state}->{array},\n"
            text += f"\t\tsizeof {state}->{array}[0], sizeof {state}->{array} / sizeof {state}->{array}[0]);\n"
        text += "}\n"
    return text
