"""What the program's data holds, for the game's loader (memory.DATA_LAYOUT): the element type and count of each
table of game_tables, and the fields of each structure of the data (offset, width, what a link points to), so that the
loader can lay the values out in the host's order and make the links. From symbols.txt alone: what it does not type
is not here (a 32-bit field with no structure named after it may be a link all the same)."""
from decompiler import memory, pointers

HEADER = """#include <stddef.h>
#include <stdint.h>

typedef struct data_struct data_struct;

/* a field of a structure of the program's data, at 'offset' bytes of the original's record */
typedef struct
{
	const char *name;
	uint16_t offset;
	uint8_t width;        /* bytes of one value: 1, 2 or 4; 0 for a structure inside ('member') */
	uint8_t is_signed;
	int32_t count;        /* values (or members) one after the other; -1: they go on past the record's end */
	const data_struct *member;    /* the structure inside, or of the records after it; NULL: values */
	const char *link;     /* what the value is the address of (32 bits), or the low half of (16); NULL: no link */
	const data_struct *link_struct;    /* ... its description, where it is data of the program's; else NULL */
	uint8_t is_function;  /* 1: the value is a function's address (by the field's name, 'handler') */
} data_field;

/* a case of a structure whose records are of several sizes: its size, how it is told, and its own fields */
typedef struct
{
	const char *name;
	uint16_t size;
	const char *selector;    /* the member whose value in [low, high] picks it; NULL: it follows 'after' */
	int32_t low, high;
	const char *after;
	uint8_t ends;            /* 1: it is the last record */
	const data_field *fields;
	size_t field_count;
} data_variant;

struct data_struct
{
	const char *name;
	uint32_t size;        /* of one record in the original's data */
	const data_field *fields;
	size_t field_count;
	const data_variant *variants;
	size_t variant_count;
};

/* a table of game_tables, in its order */
typedef struct
{
	const char *name;
	uint32_t address;
	uint8_t width;        /* bytes of one element: 1, 2 or 4; 0 for a table of records */
	uint8_t is_signed;
	uint32_t count;       /* elements or records; 0: symbols.txt does not say (the assets' piece ends it) */
	const data_struct *record;
	const char *link;     /* what each element is the address of; NULL: symbols.txt does not say */
} data_table;

extern const data_table game_table_layouts[];
extern const data_struct *const game_data_structs[];
extern const size_t game_data_struct_count;
"""


def quoted(text):
    return "NULL" if text is None else f'"{text}"'


def generate(names, mem, tables):
    """The C of the descriptions, for table.c, of the tables 'tables' ([(address, name)], loaded_tables()) and of
    the structures of the program's data ('names': symbols.txt's)."""
    rom = set(names.rom_structs) | set(names.arrays) | {struct for _, struct in pointers.RECORD_TABLES.values()
                                                        if struct in names.structs or struct in names.arrays}
    members = names.members or {}
    # (the structures a structure of the data holds or leads to inside the data)
    grew = True
    while grew:
        grew = False
        inner = {entry[1] for (struct, _), entry in members.items() if struct in rom}
        inner |= {kind for (struct, _), kind in (names.record_arrays or {}).items() if struct in rom}
        for new in sorted(inner - rom):
            if new in names.structs or new in names.arrays:
                rom.add(new)
                grew = True
    rom = sorted(rom)

    def reference(struct):
        return f"&data_struct_{struct}" if struct in rom else "NULL"

    def row(struct, offset, name, kind, count, inside=None):
        target = names.targets.get((struct, offset))
        width = int(kind[1:]) // 8 if inside is None else 0
        link = target[0] if target else None
        return (f"\t{{ \"{name}\", 0x{offset:X}u, {width}u, {int(inside is None and kind.startswith('s'))}u, "
                f"{count}, {reference(inside) if inside else 'NULL'}, {quoted(link)}, "
                f"{reference(link) if link else 'NULL'}, {int(bool(width == 4 and name.endswith('handler')))}u }},")

    lines = ["/* what the program's data holds (data_layout.h), for the loader */"]
    lines += [f"extern const data_struct data_struct_{struct};" for struct in rom]
    for struct in rom:
        rows = {}
        for (owner, offset), (name, kind) in names.fields.items():
            if owner != struct:
                continue
            count = (names.field_arrays or {}).get((owner, offset), 1)
            rows[offset] = row(struct, offset, name, kind, -1 if count is None else count)
        for (owner, offset), (name, inside, count) in members.items():
            if owner == struct:
                rows[offset] = row(struct, offset, name, None, count, inside)
        for (owner, offset), inside in (names.record_arrays or {}).items():
            if owner == struct:
                rows[offset] = row(struct, offset, (names.record_array_names or {}).get((owner, offset), "records"),
                                   None, -1, inside)
        if struct in names.arrays and not rows:
            kind = names.arrays[struct]
            rows[0] = row(struct, 0, "value", kind, 1)
        size = names.structs.get(struct) or (int(names.arrays[struct][1:]) // 8 if struct in names.arrays else 0)
        cases = names.variants.get(struct, {}) if getattr(names, "variants", None) else {}
        for case, variant in cases.items():
            fields = names.variant_fields.get((struct, case), {})
            lines += [f"static const data_field fields_{struct}_{case}[] =", "{"]
            lines += [row(struct, offset, name, kind, -1 if count == 0 else count or 1)
                      for offset, (name, kind, count, _target) in sorted(fields.items())] or ["\t{ 0 }"]
            lines += ["};"]
        if cases:
            lines += [f"static const data_variant variants_{struct}[] =", "{"]
            for case, variant in cases.items():
                size_case, selector, low, high, after, end = variant
                count = len(names.variant_fields.get((struct, case), {}))
                lines.append(f"\t{{ \"{case}\", 0x{size_case:X}u, {quoted(selector)}, {low}, {high}, "
                             f"{quoted(after)}, {int(end)}u, fields_{struct}_{case}, {count}u }},")
            lines += ["};"]
        lines += [f"static const data_field fields_{struct}[] =", "{"]
        lines += [rows[offset] for offset in sorted(rows)] or ["\t{ 0 }"]
        lines += ["};",
                  f"const data_struct data_struct_{struct} = {{ \"{struct}\", 0x{size:X}u, fields_{struct}, {len(rows)}u, "
                  + (f"variants_{struct}, {len(cases)}u }};" if cases else "NULL, 0u };"), ""]
    lines += ["const data_struct *const game_data_structs[] =", "{"]
    lines += [f"\t&data_struct_{struct}," for struct in rom] + ["};", "",
              f"const size_t game_data_struct_count = {len(rom)};", "",
              "const data_table game_table_layouts[] =", "{"]
    for address, name in tables:
        record = pointers.RECORD_TABLES.get(address)
        item = mem.tables.get(address)
        target = names.targets.get(("global", address))
        count = names.counts.get(address) or (item.count if item is not None else None) or 0
        if record is not None:
            struct = record[1]
            if struct in names.arrays:
                kind = names.arrays[struct]
                width, signed, struct = int(kind[1:]) // 8, int(kind.startswith("s")), None
            else:
                width, signed = 0, 0
        else:
            width, signed, struct = (item.bits // 8, int(item.signed), None) if item is not None else (0, 0, None)
        lines.append(f"\t{{ \"{name}\", 0x{address:06X}u, {width}u, {signed}u, {count}u, "
                     f"{reference(struct) if struct else 'NULL'}, {quoted(target[0] if target else None)} }},")
    lines += ["};"]
    return "\n".join(line for line in lines) + "\n\n"


def by_name(texts, tables):
    """memory.TABLES_BY_NAME: rom_pointer(NAME_ADDRESS) of a table of 'tables' as the loader's pointer to it, and with
    bytes added as record_at(NAME_data, bytes)."""
    loaded = {name for _, name in tables}
    changed = 0
    for entry, text in texts.items():
        parts, done, start = [], 0, text.find("rom_pointer(")
        while start >= 0:
            inside = start + len("rom_pointer(")
            end, depth = inside, 1
            while depth:
                depth += {"(": 1, ")": -1}.get(text[end], 0)
                end += 1
            argument = text[inside:end - 1]
            terms, level, last = [], 0, 0
            for index, character in enumerate(argument):
                level += {"(": 1, "[": 1, ")": -1, "]": -1}.get(character, 0)
                if not level and argument.startswith(" + ", index):
                    terms.append(argument[last:index])
                    last = index + 3
            terms.append(argument[last:])
            found = [term for term in terms if term.endswith("_ADDRESS") and term[:-8] in loaded]
            simple = not any(mark in argument for mark in ("?", "|", "&", "<<", ">>"))
            if len(found) == 1 and (len(terms) == 1 or simple and " - " not in argument):
                name = found[0][:-8]
                terms.remove(found[0])
                new = f"{name}_data" if not terms else f"record_at({name}_data, {' + '.join(terms)})"
                parts += [text[done:start], new]
                done = end
                changed += 1
            start = text.find("rom_pointer(", end)
        if parts:
            texts[entry] = "".join(parts) + text[done:]
    return changed
