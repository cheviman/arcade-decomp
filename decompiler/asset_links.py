"""The links of the program's data, for the extractor (step 9, b9a: memory.ASSET_LINKS).

The loader of the game's assets made the C's links out of the original's addresses as it ran, so the C carried what
says where each one leads: the code's addresses (game_code, function_number), the links an object starts with by its
function (function_families, object_link) and the arrays' addresses (game_board_arrays). All of it is known here, and
only the assets need it. With the option none of it goes into the C: it goes to asset_links.txt, beside the
extractor, which writes each link in the assets as what it is (tools/core/formats/links.py reads the file, and says
its lines), and the loader takes it as it comes. Of the C there is left what any port's loader needs: the arrays' names
and where a value of each one is (asset_array_names, asset_array_value), in the C's own terms."""
from decompiler import memory, pointers, variants

FILE = "asset_links.txt"


def check():
    """Stops the decompile where ASSET_LINKS lacks an option it works on."""
    for option in ("CODE_FIELDS", "ROM_FIELDS", "ROM_OBJECT_PLACES", "BOARD_ARRAY_NUMBERS", "BOARD_AREAS", "HOST_FILES"):
        if not getattr(memory, option):
            raise SystemExit(f"ASSET_LINKS: needs {option}")


# ---- the links an object starts with ----

def alias_kind(emitter, family, member, own):
    """The kind of the link a field with another name (memory.ROM_ALIASES) holds as an object starts, its state 0:
    a function -> kind, 'own' the kind of the field's own name."""
    name, kind, _when = emitter.rom_aliases[(family, member)]
    _first, what, values = memory.ROM_ALIASES[f"object.{family}.{name}"]
    if what == "handler":
        return lambda function: kind if function in values else own
    if what != "state":
        raise SystemExit(f"ASSET_LINKS: object.{family}.{name}: {what} says which link it is, and an object that starts "
                         "has only its function and its state, 0")
    return lambda function: kind if 0 in values else own


def object_links(emitter, rom_fields, families, names, slots):
    """[(function, place, kind)]: what an object that runs each function of 'families' ({address: family}) keeps at
    each of 'slots' (the places of memory.ROM_OBJECT_LINKS' links): a kind of native records, or "data"."""
    def text(kind):
        return kind if kind in emitter.link_records else "data"

    found = []
    for address, family in sorted(families.items()):
        for place, _name in slots:
            here = [(member, offset, bias) for of_family, member, offset, _ctype, bias in rom_fields
                    if of_family == family and offset // 4 == place // 4]
            if not here:
                continue
            if len(here) > 1 or here[0][1] != place:
                raise SystemExit(f"ASSET_LINKS: {family} has no one link at {place:X}")
            member, offset, bias = here[0]
            owner = f"object.{family}"
            if (owner, member) in emitter.ram_fields or (owner, member) in emitter.board_fields:
                continue    # (a link into the state or the layers' memories: no data of the program's)
            if (owner, member) in emitter.rom_mixed or (family, member) in emitter.state_low:
                raise SystemExit(f"ASSET_LINKS: {family}.{member} is no link into the program's data alone")
            kind = pointers.link_kind(pointers.SCOPED_TARGETS[("object", family, offset)][0])[0]
            if (family, member) in emitter.rom_aliases:
                kind = alias_kind(emitter, family, member, kind)(names[address])
            # (a field that points some bytes before its record: no record of the data gives one, and the extractor stops
            # where one does)
            found.append((names[address], place, text(kind) + (f"-{bias}" if bias else "")))
    return found


# ---- the records' members ----

def members(emitter):
    """[(structure, offset, what it is)] of the members of the native records the assets hold as links."""
    names = {name: place for place, name in emitter.layouts.names["object"].items()}
    found = []

    def linked(structure, offset, what, detail, handler, place):
        if what == "function":
            found.append((structure, offset, "function"))
        elif what == "object":
            found.append((structure, offset, f"object {handler:02X} {names[place]:02X}"))
        elif what in ("board", "board_jump"):
            found.append((structure, offset, f"{'array' if what == 'board' else 'jump'} {detail[0]}"))

    for kind, rows in sorted(emitter.link_records.items()):
        if kind in pointers.LINK_VARIANTS:
            continue    # (records of several sizes: variant_members)
        handler = next((offset for _name, offset, what, _detail, _count in rows if what == "function"), None)
        for _name, offset, what, detail, _count in rows:
            linked(kind, offset, what, detail, handler, pointers.OBJECT_LINK_PLACES.get((kind, offset)))
    for kind in sorted(pointers.LINK_VARIANTS):
        described = {(offset, what) for _name, offset, what, _detail, _count in emitter.link_records[kind]}
        for case, own in sorted(variants.RECORDS[kind].members.items()):
            handler = next((member.offset for member in own if (member.place, "function") in described), None)
            for member in own:
                for what in ("function", "object"):
                    if (member.place, what) in described:
                        linked(f"{kind}.{case}", member.offset, what, None, handler,
                               pointers.OBJECT_LINK_PLACES.get((kind, member.place)))
    return found


# ---- the arrays ----

def blocks():
    """{array: (start, kind, count)} of the arrays the assets' links lead into."""
    found = {block[1]: (block[0], block[2], block[3]) for block in memory.board_arrays() + memory.board_record_arrays()}
    return {array: found[array] for array in memory.board_array_named()}


def row(offset, place, width, detail):
    """table.c's row of a member that is a link into an array, of 'width' bytes: its array, and the value that is
    none (0, or BOARD_LINK_CLOSINGS')."""
    memory.board_array_numbers_used.add(detail[0])
    closing = detail[3] if len(detail) > 3 else 0
    return (f"\t{{ 0x{offset:02X}u, {place}, ROM_MEMBER_ARRAY, {width}u, 1u, ROM_RECORD_NONE, 0u, 0u, "
            f"{f'0x{closing:X}u' if closing else '0u'}, ASSET_ARRAY_{detail[0]} }},")


def enum_lines():
    """ram.h's numbers of the arrays."""
    return (["/* the arrays of the layers' memories the assets' links lead into, by number (table.c's descriptors) */",
             "enum asset_array", "{", "\tASSET_ARRAY_NONE,"]
            + [f"\tASSET_ARRAY_{array}," for array in blocks()] + ["\tASSET_ARRAY_COUNT", "};"])


def table_lines(prefix, tables):
    """table.c's tables of links into an array (memory.BOARD_LINK_TABLES), and the arrays."""
    linked = [name for _address, name in tables if name in memory.BOARD_LINK_TABLES]
    memory.board_array_numbers_used.update(memory.BOARD_LINK_TABLES[name] for name in linked)
    lines = ["", "/* those of them that hold links into an array of the layers' memories, which the loader makes arrays",
             "   of pointers to its values */", f"const game_array_table {prefix}_array_tables[] =", "{"]
    lines += [f"\t{{ &{name}_data, ASSET_ARRAY_{memory.BOARD_LINK_TABLES[name]} }}," for name in linked]
    lines += ["};", "", f"const size_t {prefix}_array_table_count = {len(linked)};", "",
              "/* the arrays, as the assets name them */", "const char *const asset_array_names[ASSET_ARRAY_COUNT] =", "{"]
    lines += [f"\t[ASSET_ARRAY_{array}] = \"{array}\"," for array in blocks()]
    lines += ["};", "", "const size_t asset_array_count = ASSET_ARRAY_COUNT;", "",
              "/* the place of a value of one of them, by its index; none past its end */",
              "void *asset_array_value(unsigned array, uint32_t index)", "{", "\tswitch (array)", "\t{"]
    for array, (start, _kind, count) in blocks().items():
        lines += [f"\tcase ASSET_ARRAY_{array}:",
                  f"\t\treturn index < 0x{count:X}u ? &{memory.block_owner(start)}->{array}[index] : NULL;"]
    return lines + ["\tdefault:", "\t\treturn NULL;", "\t}", "}"]


# ---- the extractor's file ----

def text(emitter, rom_fields, families, names, table, slots):
    """asset_links.txt."""
    lines = ["# The links of the program's data as the game keeps them: tools/decompile.py writes this file and the",
             "# extractor reads it (tools/core/formats/links.py says what each line is)"]
    lines += [f"function {number} {names[address]}" for number, address in enumerate(table, 1)]
    lines += [f"object {function} {place:02X} {kind}"
              for function, place, kind in object_links(emitter, rom_fields, families, names, slots)]
    for array, (start, kind, count) in blocks().items():
        step = memory.element_bytes(kind)
        lines.append(f"array {array} {start:06X} {start + step * (count - 1):06X} {step:X}")
    lines += [f"member {structure} {offset:02X} {what}" for structure, offset, what in members(emitter)]
    return "\n".join(lines) + "\n"
