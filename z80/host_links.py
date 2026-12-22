# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        host_links.py
Description: the sound program's state variables that hold a record's address as typed pointers in a host part
Version:     0.3.0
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
constant addresses; ROM maps those links' addresses to their table. With memory.STATE_HOST_FIELD_LINKS a field
of the records of an array of the state may hold a place of the program's data too (the sequence players' position
and playlist, sound_data_bytes): the C keeps a const pointer per record in a host record (struct
sequence_player_host, sound_host->sequence_players[16], reached with sequence_player_host(player)); FIELDS maps
(struct, offset) to (member, kind, bank member).
"""
from decompiler import cprint
from decompiler import memory
from decompiler import pointers
from v60 import ir

LINKS = {}    # address -> (name, struct, offset) of each link
ROM = {}      # address -> (table, address, count) of each link into a table of the program's data
TYPES = {}    # kind -> the C type of its elements, for those links' kinds
FIELDS = {}   # (struct, offset) -> (member, kind, the member that holds the bank) of each field link
PARAMS = {}   # (function, register) -> the kind of a field link's data a param line types the parameter with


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
    configure_fields(names, arrays)


def configure_fields(names, arrays):
    """Fills FIELDS from memory.STATE_HOST_FIELD_LINKS: for each "struct.member", the struct an array of the state
    (in arrays), the member a u16 field of it whose target is an elements kind of the program's data (no state
    array's), the bank member None or a u8 field of the same struct; else SystemExit. The guard: with the switch on, a
    link held by no field of no record, or none at all, stops it."""
    FIELDS.clear()
    for entry, bank in sorted(memory.STATE_HOST_FIELD_LINKS.items()):
        struct, _, member = entry.partition(".")
        offsets = [offset for (each, offset), (name, _) in names.fields.items() if each == struct and name == member]
        if struct not in arrays or len(offsets) != 1:
            raise SystemExit(f"SOUND_HOST_FIELD_LINKS: {entry} is no field of the records of an array of the state")
        offset = offsets[0]
        target = names.targets.get((struct, offset))
        kind = target[0] if target is not None else None
        if names.fields[(struct, offset)][1] != f"u{pointers.POINTER_BITS}" or kind not in pointers.ELEMENTS \
                or kind in arrays or kind in pointers.STRUCTS and kind not in pointers.ROM_STRUCTS:
            raise SystemExit(f"SOUND_HOST_FIELD_LINKS: {entry} is no u{pointers.POINTER_BITS} that "
                             f"sound_symbols.txt types as the elements of the program's data")
        if bank is not None and [name for (each, _), (name, kind) in names.fields.items()
                                 if each == struct and name == bank and kind == "u8"] != [bank]:
            raise SystemExit(f"SOUND_HOST_FIELD_LINKS: {entry}'s bank {bank} is no u8 field of {struct}")
        TYPES[kind] = pointers.element_ctype(kind, pointers.Layouts.TYPES)
        FIELDS[(struct, offset)] = (member, kind, bank)
    PARAMS.clear()
    PARAMS.update({key: kind for key, kind in names.param_structs.items() if kind in field_kinds()})
    # (a parameter that walks the data such a link points into is a pointer to it in its signature, as the
    # program ROM's of memory.ROM_PARAM_KINDS are: next_sequence_byte's position, playlist_command's playlist)
    memory.ROM_PARAM_KINDS = frozenset(memory.ROM_PARAM_KINDS) | field_kinds()
    if memory.STATE_DATA_LINKS:
        # (a link the data holds, a 16-bit read through a pointer into it, leads into the same data: the
        # pointer it goes to is one of the kind, as a field's target is: playlist_command's playlist; the
        # typing, pointers.Program, takes the targets from 'names')
        for kind in field_kinds():
            names.targets.setdefault((kind, 0), (kind, pointers.POINTER_BITS))


def field_host(struct, base):
    """The C of the host record of the record 'base' (C) points at: sequence_player_host(player)."""
    if memory.STATE_OWN:
        return base    # (the record itself holds it: z80/own_state.py)
    return f"{struct}_host({base})"


def field_place(writer, node):
    """(struct, offset, base's C) of a field link the access 'node' (an ir.Load or ir.Store the writer knows as a
    field) reaches through a pointer the C keeps at its record's start, or None for no field link; a field link
    reached any other way raises SystemExit."""
    if not FIELDS:
        return None
    field = writer.fields.get(id(node))
    if field is None or (field[0], field[1]) not in FIELDS:
        return None
    member = FIELDS[(field[0], field[1])][0]
    # (the base as the C names it: a pointer it keeps, or a variable of the function's own that pointer_locals,
    # which asks here while it types them, makes one)
    kept = writer.kept_node(field[2])
    base = kept[0] if kept is not None and kept[1] == field[0] else None
    if base is None and kept is None and isinstance(field[2], ir.Reg) and writer.own_web(field[2]):
        base = writer.vars.use_name(field[2]) if hasattr(writer, "vars") else None
    # (a pointer the C keeps at its record's start where the Z80's points into the record, ld l,2: its record's)
    if field[3] and kept is None or base is None:
        raise SystemExit(f"SOUND_HOST_FIELD_LINKS: {writer.function.name}: {field[0]}.{member} reached through "
                         f"no pointer to its record's start")
    return field[0], field[1], base


def join_data_links(built):
    """In the functions of memory.STATE_DATA_LINKS (by name), each link of the data read a byte at a time into the
    pair that points at it (ld a,(hl); inc hl; ld h,(hl); ld l,a: A = (HL); HL += 1; HL's high byte = (HL); HL's low
    byte = A) as one 16-bit load, HL = (HL), that data_link sees whole; A keeps its byte. A function of the profile's
    with no such read is left to check's guard."""
    for function in built.values():
        if function.name not in memory.STATE_DATA_LINKS:
            continue
        for block in function.blocks.values():
            statements = block.statements
            at = 0
            while True:
                # (the next six statements but the time's: the Z80's z80_block effects between them)
                places = [index for index in range(at, len(statements))
                          if not isinstance(statements[index], ir.Effect)][:6]
                if len(places) < 6:
                    break
                low, set_low, step, high, set_high, put_low = (statements[index] for index in places)
                pair = step.index if isinstance(step, ir.SetReg) else None
                bits = 16    # (the Z80's pairs: POINTER_BITS is set later, by z80/emit.py)
                if (isinstance(low, ir.SetTemp) and low.value == ir.Load(ir.Reg(pair, bits), 8)
                        and isinstance(set_low, ir.SetReg) and set_low.value == low.temp
                        and step.value == ir.Op("add", (ir.Reg(pair, bits), ir.Const(1, bits)), bits)
                        and isinstance(high, ir.SetTemp) and high.value == ir.Load(ir.Reg(pair, bits), 8)
                        and isinstance(set_high, ir.SetReg) and set_high.index == pair
                        and set_high.value == ir.Op("or", (ir.Op("and", (ir.Reg(pair, bits), ir.Const(0xFF, bits)),
                                                                 bits),
                                                          ir.Op("shl", (ir.Op("zext", (high.temp,), bits),
                                                                        ir.Const(8, 8)), bits)), bits)
                        and isinstance(put_low, ir.SetReg) and put_low.index == pair
                        and put_low.value == ir.Op("or", (ir.Op("and", (ir.Reg(pair, bits), ir.Const(0xFF00, bits)),
                                                                bits),
                                                         ir.Op("zext", (ir.Reg(set_low.index, 8),), bits)), bits)):
                    for index in reversed(places[3:]):
                        del statements[index]
                    statements[places[2]] = ir.SetReg(pair, ir.Load(ir.Reg(pair, bits), bits))
                at = places[0] + 1


WRAPS = {}    # function name -> the pair whose set to the window's start join_bank_wraps took out


def join_bank_wraps(built):
    """In the functions of memory.STATE_BANK_WRAPS (by name), the one set of a pair's high byte to the window's start
    (ld h,$A0: P = (P & 0xFF) | 0xA000) taken out, the pair noted in WRAPS; none, or more than one, raises
    SystemExit."""
    WRAPS.clear()
    for function in built.values():
        if function.name not in memory.STATE_BANK_WRAPS:
            continue
        found = []
        for block in function.blocks.values():
            for statement in block.statements:
                if isinstance(statement, ir.SetReg) and statement.value == ir.Op(
                        "or", (ir.Op("and", (ir.Reg(statement.index, 16), ir.Const(0xFF, 16)), 16),
                               ir.Op("shl", (ir.Const(0xA0, 16), ir.Const(8, 8)), 16)), 16):
                    found.append((block, statement))
        if len(found) != 1:
            raise SystemExit(f"SOUND_BANK_WRAPS: {function.name} sets no pair once to the window's start")
        block, statement = found[0]
        block.statements.remove(statement)
        WRAPS[function.name] = statement.index
    for name in memory.STATE_BANK_WRAPS:
        if name not in WRAPS:
            raise SystemExit(f"SOUND_BANK_WRAPS: {name} is no function of the program")


def record_bank(writer, member, switch):
    """C for the bank 'member' ("struct.member") holds of the record the function in 'writer' takes the one pointer
    to (player->bank); more pointers to that struct, or none, raise SystemExit naming 'switch'."""
    struct, _, field = member.partition(".")
    records = [index for index, kind in writer.emitter.param_structs.get(writer.entry, {}).items() if kind == struct]
    if len(records) != 1:
        raise SystemExit(f"{switch}: {writer.function.name} takes no one pointer to a {struct}")
    return f"{writer.vars.entry_name(records[0])}->{field}"


def bank_end_test(writer, node):
    """A cprint.Value or None: in a function of WRAPS, the test of its pair's high byte against the window's end
    (P >> 8 == 0xC0, either order, eq or ne) as the pointer against the end of the bank its record's member holds
    (position == sound_page_end(player->bank)), marked as used."""
    pair = WRAPS.get(writer.function.name)
    if pair is None or not isinstance(node, ir.Op) or node.name not in ("eq", "ne") or len(node.args) != 2:
        return None
    for high, end in (node.args, node.args[::-1]):
        while isinstance(high, ir.Op) and high.name in ("trunc", "fits", "zext"):
            high = high.args[0]
        if end == ir.Const(0xC0, end.bits if isinstance(end, ir.Const) else 8) and high == ir.Op(
                "shr", (ir.Reg(pair, 16), ir.Const(8, 8)), 16):
            bank = record_bank(writer, memory.STATE_BANK_WRAPS[writer.function.name], "SOUND_BANK_WRAPS")
            kind = writer.emitter.param_structs.get(writer.entry, {}).get(pair)
            if kind not in field_kinds():
                raise SystemExit(f"SOUND_BANK_WRAPS: {writer.function.name} takes no pointer into the data a field "
                                 f"link holds in the pair it tests")
            pointer = writer.pointer_value(high.args[0], kind)    # (the IR's own node, for its variable)
            writer.emitter.host_links_used.add((writer.function.name, "bank wrap"))
            return cprint.Value(f"{pointer} {'==' if node.name == 'eq' else '!='} sound_page_end({bank})",
                                cprint.EQUALITY, True, "int")
    return None


def data_link_field(writer, node):
    """The field (pointers.access's) of a read of a link the program's data holds, 'node' a 16-bit load in a function
    of memory.STATE_DATA_LINKS through a pointer of a field link's kind (a register or a stack slot, moved on by a
    constant number of elements at most); else None."""
    if writer.function.name not in memory.STATE_DATA_LINKS or not isinstance(node, ir.Load) \
            or node.bits != pointers.POINTER_BITS:
        return None
    field = writer.fields.get(id(node))
    if field is None or field[0] not in field_kinds() or not isinstance(field[2], (ir.Reg, ir.Stack)) \
            or len(field) > 5 and field[5] is not None and not isinstance(field[5], ir.Const):
        return None
    return field


def data_link_kind(writer, node):
    """The elements kind of the place a link the program's data holds leads to, where 'node' reads it
    (data_link_field), what the variable it goes to points at (playlist_command's playlist); else None."""
    field = data_link_field(writer, node)
    return field[0] if field is not None else None


def data_link(writer, node):
    """(C, kind) of the place a link the program's data holds leads to, where 'node' reads it whole (16 bits) through
    a pointer into the data of a field link's kind, in a function of memory.STATE_DATA_LINKS: sound_data_link(place,
    bank), the place the C's pointer (the pointer moved on by the field's offset), the bank the member of the
    function's record its entry names (or 0u: the fixed part), marked as used; else None."""
    field = data_link_field(writer, node)
    if field is None:
        return None
    # (through a register, or a stack slot that keeps the pointer: playlist_command's saved_playlist)
    base = writer.pointer_value(field[2], field[0])
    index = field[5] if len(field) > 5 else None    # (the elements the pointer is on by, a constant: header + 1)
    place = field[1] + field[3] + (index.value * (int(pointers.ELEMENTS[field[0]][1:]) // 8) if index else 0)
    member = memory.STATE_DATA_LINKS[writer.function.name]
    bank = record_bank(writer, member, "SOUND_DATA_LINKS") if member is not None else "0u"
    writer.emitter.host_links_used.add((writer.function.name, "data link"))
    return f"sound_data_link({base}{f' + {place}' if place else ''}, {bank})", field[0]


def field_load(writer, node):
    """(C, kind) of the pointer the load 'node' reads out of a field link (Writer.link_element's case), marked as
    read, or a link of the program's data (data_link), or None; a read of another width raises SystemExit."""
    if not isinstance(node, ir.Load):
        return None
    linked = data_link(writer, node) if memory.STATE_DATA_LINKS else None
    if linked is not None:
        return linked
    found = field_place(writer, node)
    if found is None:
        return None
    struct, offset, base = found
    member, kind, _ = FIELDS[(struct, offset)]
    if node.bits != pointers.POINTER_BITS:
        raise SystemExit(f"SOUND_HOST_FIELD_LINKS: {writer.function.name}: {struct}.{member} read with "
                         f"{node.bits} bits")
    writer.emitter.host_links_used.add((f"{struct}.{member}", "read"))
    return f"{field_host(struct, base)}->{member}", kind


def field_kinds():
    """The elements kinds of the program's data the field links hold places of."""
    return {kind for _, kind, _ in FIELDS.values()}


def param_kinds(writer, kinds):
    """{name: kind} of the function's parameters a param line types with a field link's data that are no pointer
    in 'kinds' (pointer_locals') and whose every definition in the function steps the variable itself by a constant
    (next_sequence_byte's position++): pointers to that data too."""
    found = {}
    for (function, register), kind in PARAMS.items():
        if function != writer.function.name:
            continue
        name = writer.vars.entry_name(register)
        if name is None or name in kinds:
            continue
        steps = True
        for block in writer.function.blocks.values():
            for statement in block.statements:
                for index in writer.vars.statement_defs(statement):
                    if writer.vars.def_name(statement, index) != name:
                        continue
                    value = statement.value if isinstance(statement, ir.SetReg) else None
                    steps &= isinstance(value, ir.Op) and value.name in ("add", "sub") \
                            and isinstance(value.args[0], ir.Reg) and isinstance(value.args[1], ir.Const) \
                            and writer.vars.use_name(value.args[0]) == name
        if steps:
            found[name] = kind
    return found


def slot_kind(writer, offset):
    """The elements kind of the data a field link points into that the stack slot at 'offset' keeps, where every
    store to it is a variable read from one or stepped along it (the field links' closure: playlist_command's
    saved_playlist, its playlist); else None."""
    linked = writer.__dict__.get("field_linked")
    if linked is None:
        linked = writer.__dict__.setdefault("field_linked", writer.rom_field_variables())
    kinds = set()
    for statement in writer.slot_stores(offset):
        value = statement.value
        name = writer.vars.use_name(value) if isinstance(value, ir.Reg) and writer.own_web(value) else None
        held = linked.get(name, set()) if statement.bits == pointers.POINTER_BITS else set()
        kinds.add(next(iter(held)) if len(held) == 1 and held <= field_kinds() else None)
    return kinds.pop() if len(kinds) == 1 else None


def element_step(writer, value, wanted):
    """The elements kind a definition 'value' keeps a variable at, where it is the variable a field link's pointer
    is read into (or that is stored into one), the one kind 'wanted', moved by a constant number of its elements
    (position--); else None."""
    if not isinstance(value, ir.Op) or value.name not in ("add", "sub") or not isinstance(value.args[0], ir.Reg) \
            or not isinstance(value.args[1], ir.Const) or len(wanted) != 1 or not writer.own_web(value.args[0]):
        return None
    kind = next(iter(wanted))
    if kind not in {each for _, each, _ in FIELDS.values()}:
        return None
    linked = writer.__dict__.get("field_linked")
    if linked is None:
        linked = writer.__dict__.setdefault("field_linked", writer.rom_field_variables())
    name = writer.vars.use_name(value.args[0])
    return kind if linked.get(name) == {kind} else None


def field_store(writer, statement):
    """The C lines of a store into a field link, or None: the pointer the value is (writer.pointer_value) into
    the host record, marked as stored; a number, or a store of another width, raises SystemExit."""
    found = field_place(writer, statement)
    if found is None:
        return None
    struct, offset, base = found
    member, kind, _ = FIELDS[(struct, offset)]
    if statement.bits != pointers.POINTER_BITS:
        raise SystemExit(f"SOUND_HOST_FIELD_LINKS: {writer.function.name}: a store of {statement.bits} bits "
                         f"over {struct}.{member}")
    text = writer.pointer_value(statement.value, kind)
    if text.startswith(("pointer_to(", "record_in_page(", "rom_pointer(", "sound_data_at(")) \
            or text.startswith(f"{kind.upper()}("):
        raise SystemExit(f"SOUND_HOST_FIELD_LINKS: {writer.function.name}: {struct}.{member} stored from a "
                         f"number ({text})")
    writer.emitter.host_links_used.add((f"{struct}.{member}", "store"))
    return [f"{field_host(struct, base)}->{member} = {text};"]


def fields_cleared(writer, store, move):
    """The C lines after a fill (as in cleared) for the field links it covers: the host records of the records it
    covers cleared, those of whole records of an array in a loop (each an empty host record: the C's own memory,
    which fill_block, the Z80's fill of the RAM it shares, does not reach), those of the record a kept pointer points
    at by field (NULL); a fill over part of the field links of a record, with another value than 0, or of records no
    pointer or constant names raises SystemExit."""
    if not FIELDS or not isinstance(move.args[2], ir.Const):
        return []
    length = move.args[2].value + 1
    zero = isinstance(store.value, ir.Const) and store.value.value == 0
    lines = []
    for struct in sorted({struct for struct, _ in FIELDS}):
        offsets = sorted(offset for each, offset in FIELDS if each == struct)
        size = pointers.STRUCTS[struct]
        first, count = pointers.ARRAYS[struct]
        if isinstance(store.address, ir.Const):
            start = store.address.value
            records = [n for n in range(count) if any(start <= first + n * size + offset < start + length
                                                      for offset in offsets)]
            if not records:
                continue
            whole = [n for n in records if all(start <= first + n * size + offset < start + length
                                               for offset in offsets)]
            if whole != records or records != list(range(records[0], records[-1] + 1)) or not zero:
                raise SystemExit(f"SOUND_HOST_FIELD_LINKS: a fill of {start:04X}-{start + length - 1:04X} over "
                                 f"part of the links of {struct}s")
            array = f"{memory.STATE}_host->{struct}s"
            end = f"sizeof {array} / sizeof {array}[0]" if records[-1] == count - 1 else number(records[-1] + 1)
            lines += [f"for (size_t n = {number(records[0]) if records[0] else 0}; n < {end}; n++)",
                      f"\t{array}[n] = (struct {struct}_host){{0}};"]
            continue
        kept = writer.kept_node(store.address)
        if kept is None or kept[1] != struct:
            continue
        covered = [offset for offset in offsets if offset < length]
        if not covered:
            continue
        if not zero:
            raise SystemExit(f"SOUND_HOST_FIELD_LINKS: {writer.function.name}: a fill of {kept[0]} over its links "
                             f"with another value than 0")
        for offset in covered:
            lines.append(f"{field_host(struct, kept[0])}->{FIELDS[(struct, offset)][0]} = NULL;")
    return lines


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
    return f"{memory.STATE}->{name}" if memory.STATE_OWN or memory.STATE_OWN_LAYOUT else f"{memory.STATE}_host->{name}"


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
    if LINKS and isinstance(node, ir.Op) and node.name == "add" and isinstance(node.args[0], ir.Load) \
            and isinstance(node.args[1], ir.Const) and isinstance(node.args[0].address, ir.Const) \
            and node.args[0].address.value in LINKS and node.args[1].value < pointers.STRUCTS.get(struct, 0) \
            and shift == -(LINKS[node.args[0].address.value][2] + node.args[1].value):
        # (the link taken at a field of its record, where the C pointer is the record's: ld hl,(new_fm_voice) + 7)
        node, shift = node.args[0], shift + node.args[1].value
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
    if isinstance(statement, ir.Store) and FIELDS:
        stored = field_store(writer, statement)
        if stored is not None:
            return stored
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
    stepped = link_step(statement.value, address, struct)
    if stepped is not None and not offset:    # (the link moved on by whole records)
        writer.emitter.host_links_used.update(((name, "read"), (name, "store")))
        return [f"{host(name)} {'+' if stepped > 0 else '-'}= {abs(stepped)};"]
    text = writer.pointer_value(statement.value, struct, -offset)
    if text.startswith(("pointer_to(", "record_in_page(", "rom_pointer(")):
        raise SystemExit(f"SOUND_HOST_LINKS: {writer.function.name}: {name} stored from a number ({text})")
    writer.emitter.host_links_used.add((name, "store"))
    return [f"{host(name)} = {text};"]


def link_step(value, address, struct):
    """How many records of 'struct' the value stored into the link at 'address' is on from what the link holds, or
    None where it is no constant number of them added to it (next_fm_voice += 12h, one voice)."""
    if not (isinstance(value, ir.Op) and value.name in ("add", "sub")):
        return None
    held, amount = value.args
    if value.name == "add" and isinstance(held, ir.Const):
        held, amount = amount, held
    size = pointers.STRUCTS.get(struct)
    if not size or not isinstance(amount, ir.Const) or not isinstance(held, ir.Load) \
            or held.bits != pointers.POINTER_BITS or held.address != ir.Const(address, held.address.bits):
        return None
    half = 1 << (pointers.POINTER_BITS - 1)
    moved = (amount.value + half) % (2 * half) - half
    moved = -moved if value.name == "sub" else moved
    return moved // size if moved and not moved % size else None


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
        if numbers[0] == count and place.startswith("pointer_to("):
            # (one past the last record: the end a walk wraps at, &sound->fm_voices[12])
            start = writer.pointer_value(ir.Const(first, pointers.POINTER_BITS), struct)
            place = start[:-len("[0]")] + f"[{count}]" if start.endswith("[0]") else place
        if place.startswith("pointer_to("):
            raise SystemExit(f"SOUND_HOST_LINKS: {writer.function.name}: the low byte {constant.value:02X} of "
                             f"{name} is past the array")
        writer.emitter.host_links_used.add((struct, "test"))
        return cprint.Value(f"{name} {'==' if node.name == 'eq' else '!='} {place}", cprint.EQUALITY, True, "int")
    return None


def check(emitter):
    """The guard: when memory.STATE_HOST_LINKS, every link needs both (name, "read") and (name, "store") in
    emitter.host_links_used; with memory.STATE_HOST_LINK_OFFSETS, a link with an offset; else SystemExit."""
    for function in sorted(memory.STATE_BANK_WRAPS):
        if (function, "bank wrap") not in emitter.host_links_used:
            raise SystemExit(f"SOUND_BANK_WRAPS: {function} tests no pointer against its bank's end")
    for function in sorted(memory.STATE_DATA_LINKS):
        if (function, "data link") not in emitter.host_links_used:
            raise SystemExit(f"SOUND_DATA_LINKS: {function} reads no link of the program's data")
    for struct, offset in sorted(FIELDS):
        name = f"{struct}.{FIELDS[(struct, offset)][0]}"
        for use in ("read", "store"):
            if (name, use) not in emitter.host_links_used:
                raise SystemExit(f"SOUND_HOST_FIELD_LINKS: {name} is never {'read' if use == 'read' else 'stored'} "
                                 f"as a pointer")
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
    lines = []
    for struct in sorted({struct for struct, _ in FIELDS}):
        # (the host record of each record of an array whose fields link into the program's data)
        lines += [f"/* the links into the program's data of a {struct} the C keeps as pointers "
                  "(memory.STATE_HOST_FIELD_LINKS) */", f"struct {struct}_host", "{"]
        for offset in sorted(offset for each, offset in FIELDS if each == struct):
            member, kind, _ = FIELDS[(struct, offset)]
            lines.append(f"\tconst {TYPES[kind]} *{member};    /* {offset:02X} */")
        lines += ["};", ""]
    lines += [
        "/* the links into the state the C keeps as pointers where the original holds an address",
        f"   (memory.STATE_HOST_LINKS): {state}_project puts their addresses into the state's bytes, where the",
        f"   game reads them, and {state}_unproject takes them back (runtime/src/sound_schedule.c, around each run",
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
    for struct in sorted({struct for struct, _ in FIELDS}):
        lines.append(f"\tstruct {struct}_host {struct}s[{number(pointers.ARRAYS[struct][1])}];    "
                     f"/* by the {struct}s' order */")
    lines += [
        "};",
        "",
        f"extern struct {state}_host *{state}_host;",
        "",
    ]
    for struct in sorted({struct for struct, _ in FIELDS}):
        lines += [
            f"/* the host record of the {struct} 'record' points at */",
            f"static inline struct {struct}_host *{struct}_host(const struct {struct} *record)",
            "{",
            f"\treturn &{state}_host->{struct}s[record - {state}->{struct}s];",
            "}",
            "",
        ]
    lines += [
        f"void {state}_project(void);",
        f"void {state}_unproject(void);",
    ]
    return lines


def own_types():
    """({struct: {member: pointer type}}, {name: pointer type}): the links of the records and of the state as the
    members a state of the C's own has (z80/own_state.py)."""
    fields, kept = {}, {}
    for (struct, _), (member, kind, _) in FIELDS.items():
        fields.setdefault(struct, {})[member] = f"const {TYPES[kind]} *"
    for address, (name, struct, _) in LINKS.items():
        kept[name] = f"const {TYPES[struct]} *" if address in ROM else f"struct {struct} *"
    return fields, kept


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


def fields_projection(state, back):
    """sound_project's (back False) or sound_unproject's (True) loop over the records of each array with field
    links: each link's address into the record's bytes (link_address: none leaves them as they are), or its pointer
    taken back with the record's bank (link_place)."""
    text = ""
    for struct in sorted({struct for struct, _ in FIELDS}):
        array = f"{struct}s"
        text += f"\tfor (size_t n = 0; n < sizeof {state}->{array} / sizeof {state}->{array}[0]; n++)\n"
        text += "\t{\n"
        for offset in sorted(offset for each, offset in FIELDS if each == struct):
            member, _, bank = FIELDS[(struct, offset)]
            bytes_, pointer = f"{state}->{array}[n].{member}", f"{state}_host->{array}[n].{member}"
            if back:
                held = f"{state}->{array}[n].{bank}" if bank is not None else "0u"
                text += f"\t\t{pointer} = link_place({bytes_}, {held});\n"
            else:
                text += f"\t\t{bytes_} = link_address({pointer}, 0u, {bytes_});\n"
        text += "\t}\n"
    return text


def source(header):
    """The text of host.c: None without LINKS; else the header, the includes, the static first_sound_host and
    the pointer sound_host, the helpers (record_at and the two functions, or link_address and link_record with
    memory.STATE_HOST_LINK_OFFSETS), and sound_project / sound_unproject with one line per link, in the
    project's C style (tabs, Allman braces)."""
    if not LINKS:
        return None
    if FIELDS and not memory.STATE_HOST_LINK_OFFSETS:
        raise SystemExit("SOUND_HOST_FIELD_LINKS: the field links' projection needs SOUND_HOST_LINK_OFFSETS")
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
        text += ("/* Puts each link's pointer's address into the state's bytes, where the game "
                 "reads it (none: the\n")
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
        if FIELDS:
            # (the place an address stands for, with a bank for the window: the field links' and link_record's)
            text += ("/* the place of the program's memory 'address' stands for: the RAM it shares, or its data, "
                     "past the first pages in\n")
            text += "   page 'page'; none for 0 or a place that holds none */\n"
            text += "static const void *link_place(uint16_t address, uint8_t page)\n"
            text += "{\n"
            text += "\treturn sound_place(address, page);\n"
            text += "}\n\n"
        text += ("/* the record of the array at 'first' ('count' records of 'size' bytes) whose start is 'bias' "
                 "bytes before\n")
        text += f"   'address'; none for any other address{data} */\n"
        text += f"static void *link_record(uint16_t address, uint16_t bias, {first}, size_t size, size_t count)\n"
        text += "{\n"
        if FIELDS:
            text += "\tconst void *place = link_place((uint16_t)(address - bias), 0u);\n"
            text += "\tconst uintptr_t offset = (uintptr_t)place - (uintptr_t)first;\n\n"
            text += "\tif (place != NULL && offset % size == 0 && offset / size < count)\n"
        else:
            text += "\tconst uint16_t offset = (uint16_t)(address - bias - address_of(first));\n\n"
            text += "\tif (offset % size == 0 && offset / size < count)\n"
        text += "\t\treturn (uint8_t *)first + offset;\n"
        text += "\treturn NULL;\n"
        text += "}\n\n"
        text += ("/* Puts each link's pointer's address into the state's bytes, where the game "
                 "reads it (none: the\n")
        text += "   bytes stay as they are) */\n"
        text += f"void {state}_project(void)\n"
        text += "{\n"
        for name, _, offset in sorted(LINKS.values()):
            text += f"\t{state}->{name} = link_address({host(name)}, {number(offset)}, {state}->{name});\n"
        text += fields_projection(state, False)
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
        text += fields_projection(state, True)
        text += "}\n"
    return text
