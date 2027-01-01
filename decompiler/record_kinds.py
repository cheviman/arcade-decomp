# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        record_kinds.py
Description: what the data that a program reads is made of, as the C that the loader reads it by (runtime/include/game/data_lists.h)
Version:     0.1.0
Created:     01-01-2027
Modified:    01-01-2027
Author:      Sebastian Toyos

declare(types, structs, records, count) gives the C of the kinds that the tables of 'types' ([(what they are of, the stars of the pointer
to it)]) are of, and of all that those have or lead to, by the structures' own declarations ({name: its fields' text}): an enumeration of
the kinds, each one's fields, and the array 'records' with them. kind_of() gives the kind of one table.
"""
import re

STRUCT = re.compile(r"((?:/\*(?:(?!\*/).)*\*/\n)?)struct (\w+)\n\{\n(.*?)\n\};\n\n?", re.S)
FIELD = re.compile(r"\t(const )?(struct \w+|u?int(?:8|16)_t) (\**)(\w+)((?:\[\w+\])*);([ \t]*/\*.*?\*/)?\n", re.S)
VALUES = {"uint8_t": "U8", "int8_t": "S8", "uint16_t": "U16", "int16_t": "S16"}
KINDS = """\
/* what the data are made of (game/data_lists.h): the kinds of record, each with its fields by the names the files have for
   them, where the C has each and what it is */
enum
{
"""


def kind_of(base, stars):
    """The kind of what a pointer leads to, by its type"""
    name = f"DATA_{VALUES[base]}" if base in VALUES else f"DATA_{base[len('struct '):].upper()}"
    return name if stars == 1 else "LIST_" * (stars - 1) + name[len("DATA_"):]


def name_of(kind):
    """What the files call it"""
    lists = kind.count("LIST_") if kind.startswith("LIST_") else 0
    return "list of " * lists + (kind[5 * lists:] if lists else kind[len("DATA_"):]).lower()


def many_of(dimensions):
    many = 1
    for size in re.findall(r"\[(\w+)\]", dimensions):
        many *= int(size, 0)
    return many


def fields_of(body, where):
    """[(name, the structure or the number it is, the stars of a pointer, how many)]"""
    found = [(one[4], one[2], len(one[3]), many_of(one[5])) for one in FIELD.finditer(body + "\n")]
    rest = FIELD.sub("", body + "\n")
    if rest.strip():
        raise SystemExit(f"record_kinds: struct {where} has what is no field: {rest.strip()[:90]!r}")
    return found


def declare(types, structs, records, count):
    """The C of the kinds that the tables are of, and of those that their fields are of or lead to"""
    made, work = {}, [kind_of(*one) for one in types]
    while work:
        kind = work.pop(0)
        if kind in made:
            continue
        if kind.startswith("LIST_"):
            base = kind[len("LIST_"):]
            of = base if base.startswith("LIST_") else f"DATA_{base}"
            made[kind] = [("", None, "VALUE_LINK", 1, of)]
        elif kind[len("DATA_"):] in VALUES.values():
            made[kind] = [("", None, f"VALUE_{kind[len('DATA_'):]}", 1, "0")]
            continue
        else:
            struct, made[kind] = kind[len("DATA_"):].lower(), []
            for name, base, stars, many in fields_of(structs[struct], struct):
                what = "VALUE_LINK" if stars else f"VALUE_{VALUES[base]}" if base in VALUES else "VALUE_RECORD"
                made[kind].append((name, struct, what, many, kind_of(base, stars or 1) if stars or base not in VALUES else "0"))
        work += [of for *_, of in made[kind] if of != "0"]
    numbers = [f"DATA_{value}" for value in VALUES.values() if f"DATA_{value}" in made]
    order = numbers + [kind for kind in made if kind not in numbers]
    out = [KINDS + "".join(f"\t{kind},\n" for kind in order) + "};\n\n"]
    for kind in order:
        fields = [f'{{ "{name}", {f"offsetof(struct {struct}, {name})" if struct else "0"}, {what}, {many}, {of} }}'
                  for name, struct, what, many, of in made[kind]]
        array = f"static const game_field {kind.lower()}_fields[] ="
        out.append(f"{array} {{ {fields[0]} }};\n" if len(fields) == 1 else
                   f"{array}\n{{\n" + "".join(f"\t{field},\n" for field in fields) + "};\n")
    sizes = {**{f"DATA_{value}": f"sizeof({number})" for number, value in VALUES.items()}}
    out.append(f"\nconst game_record {records}[] =\n{{\n")
    for kind in order:
        size = sizes.get(kind) or ("sizeof(const void *)" if kind.startswith("LIST_") else f"sizeof(struct {kind[5:].lower()})")
        out.append(f'\t{{ "{name_of(kind)}", {size}, {kind.lower()}_fields, {len(made[kind])} }},\n')
    out.append(f"}};\n\nconst size_t {count} = {len(order)};\n\n")
    return "".join(out)
