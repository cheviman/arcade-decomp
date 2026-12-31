# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        by_name.py
Description: the program's data without its places: the C's records lead to one another by pointers, and the game loads its tables
             by name and type
Version:     0.1.0
Created:     30-12-2026
Modified:    30-12-2026
Author:      Sebastian Toyos

The last of the profile's PLAINER passes. What the program has as an address of its data is a pointer in the C: in the records of
the data (tools/data_records.py says which part of each is one, and of what), and in the state, which keeps a number for it (the
runtime's keep_link and kept_link, game/program_data.h). plain_rules/by_name.py says

  FUNCTIONS   {a function: [(what its C has, what it has instead)]}: each once in its text, and the pass stops at one it does not
              find, so that a rule never stays behind when the C changes
  EVERYWHERE  [(a regular expression, what is there instead, how many there are)] over every function
  LINKS       [(the record of the state, or None for a variable, the field, what it leads to, the name its functions take, what
              they are of)]: X_of(record) and set_X(record, other), as links.py has them for the state's own
  HELPERS     functions of ram.h of the rules' own
  GONE        words no C may have after them: each found is an error

The header's structures of those records are declared here as the C has them, and src/table.c gets the kinds of record and the
tables by name (game_records, game_tables), from which the runtime's program_data.c makes them.
"""
import re

import data_records as data
from data_records import Link, Self, Table, Window

HEAD = re.compile(r"^(?:static )?[A-Za-z_][\w \*]*?\**(\w+)\([^;{]*\)$", re.M)
SIZES = {"uint8_t": 1, "int8_t": 1, "uint16_t": 2, "int16_t": 2}
PLAIN = {"uint8_t": "u8", "int8_t": "u8", "uint16_t": "u16", "int16_t": "u16"}


class ByNameError(Exception):
    pass


def head_of(text):
    found = HEAD.search(re.sub(r"/\*.*?\*/", lambda one: re.sub(r"[^\n]", " ", one[0]), text, flags=re.S))
    if found is None:
        raise ByNameError(f"no function in {text[:80]!r}")
    return found[1], found[0]


def tidy(texts, prototypes, parts, opened, said, report=print):
    functions, everywhere = dict(said.get("FUNCTIONS", {})), said.get("EVERYWHERE", ())
    counts = [0] * len(everywhere)
    heads, changed, made, wrong = {}, 0, {}, []
    for entry, text in texts.items():
        name, head = head_of(text)
        old = text
        for before, after in functions.pop(name, ()):
            if text.count(before) != 1:
                wrong.append(f"{name}: {text.count(before)} of what its rule changes: {before!r}")
                continue
            text = text.replace(before, after)
        for index, (pattern, after, _) in enumerate(everywhere):
            text, count = re.subn(pattern, after, text, flags=re.M)
            counts[index] += count
        if text != old:
            changed += 1
            new_name, new_head = head_of(text)
            if new_head != head:
                heads[name] = (head, new_head)
        made[entry] = text
    if functions:
        wrong.append(f"rules of functions the C has not: {', '.join(sorted(functions))}")
    for (pattern, _, many), count in zip(everywhere, counts):
        if many is not None and count != many:
            wrong.append(f"{count} of the {many} there were of {pattern!r}")
    numbers = "\n".join(parts.numbers)
    for pattern, after in said.get("NUMBERS", ()):
        numbers, count = re.subn(pattern + ("\\n" if after is None else ""), after or "", numbers, flags=re.M)
        if not count:
            wrong.append(f"no number of the header is {pattern!r}")
    for name, (head, new_head) in heads.items():
        if head.startswith("static "):
            continue
        if f"{head};" not in prototypes:
            raise ByNameError(f"{name}: no prototype {head!r}")
        prototypes = [f"{new_head};" if line == f"{head};" else line for line in prototypes]
    for entry, text in made.items():
        code = re.sub(r"/\*.*?\*/|\"[^\"\n]*\"", "", text, flags=re.S)
        for word in said.get("GONE", ()):
            if re.search(word, code):
                wrong.append(f"{head_of(text)[0]}: {re.search(word, code)[0]} is left")
    if wrong:
        raise ByNameError(f"{len(wrong)} places the rules do not say:\n  " + "\n  ".join(wrong))
    parts.by_name = {"links": list(said.get("LINKS", ())), "helpers": said.get("HELPERS", ""), "gone": list(said.get("GONE", ())),
                     }
    parts.numbers = numbers.split("\n")
    report(f"by_name:    {changed} functions, {len(heads)} heads, {len(parts.by_name['links'])} links of the state to the data")
    return made, prototypes


# ---- ram.h ----

def struct_lines(name):
    """The C of a record that leads to other data"""
    lines = [f"struct {name}", "{"]
    for declaration, _, _ in data.RECORDS[name][1] if name in data.RECORDS else [(line, 0, 0) for line in data.BYTES[name]]:
        lines.append(f"\t{declaration};")
    return [*lines, "};"]


def c_type(kind):
    """The C's type of what a kind is, as what a pointer to it points at: 'uint8_t', 'struct X', 'const struct X *'"""
    if isinstance(kind, Table):
        inside = c_type(kind.kind)
        return f"{inside}*" if inside.endswith("*") else f"const {inside} *"
    return {"u8": "uint8_t", "s8": "int8_t", "u16": "uint16_t", "s16": "int16_t"}.get(kind, f"struct {kind}")


def pointer_to(kind):
    """The type of a pointer to a kind: 'const struct X *', 'const struct X **'"""
    inside = c_type(kind)
    return f"{inside}*" if inside.endswith("*") else f"const {inside} *"


def header(text, by_name, used):
    """ram.h with the data's records and tables as the C has them. 'used': the words the C that is built has"""
    own = [*data.RECORDS, *data.BYTES]
    # (a record's old structure, with the comment before it, and what checked its size)
    for name in own:
        text, count = re.subn(rf"(?:/\*(?:[^*]|\*(?!/))*\*/\n)?struct {name}\n\{{\n.*?^\}};\n\n?", "", text, flags=re.M | re.S)
        text = re.sub(rf"^_Static_assert\(sizeof\(struct {name}\) == .*\n", "", text, flags=re.M)
    # what made a pointer of a place
    text = re.sub(r"^#define [A-Z_0-9]+\(address\) \(\*?\(const [\w ]+ \*\)data_(?:record|list)\(.*\n", "", text, flags=re.M)
    text = re.sub(r"^#define \w+_ADDRESS 0x[6-9A-F][0-9A-F]{3}u    /\* [0-7][0-9A-F]{5}(?:: bank [0-9A-F]+)? \*/\n", "", text, flags=re.M)
    for name, kind in data.TABLES.items():
        text, count = re.subn(rf"^#define {name} \(\(const [\w ]+ \*+\)\(?{name}_data\)?\)$",
                              f"#define {name} (({pointer_to(kind)}){name}_data)", text, flags=re.M)
        if count != 1 and name in used:
            raise ByNameError(f"{name}: ram.h has {count} declarations of it")
    # (a table no C that is built reads: the banks the original chose its data by)
    text = re.sub(r"^extern const void \*(\w+)_data;\n#define \1 .*\n", lambda found: found[0] if found[1] in used else "", text, flags=re.M)
    structs = [["/* the records of the game's data that lead to others, as the loader makes them (runtime/src/program_data.c) */"]]
    structs += [struct_lines(name) for name in own]
    lines = [*(line for struct in structs for line in [*struct, ""]), ""]
    at = text.rindex("#pragma pack(pop)\n") + len("#pragma pack(pop)\n")
    text = text[:at] + "\n" + "\n".join(lines).rstrip("\n") + "\n" + text[at:]
    end = text.rindex("\n#endif\n")
    return text[:end] + "\n" + "\n".join(link_lines(by_name["links"], used)) + by_name["helpers"] + text[end:]


def board_header(path, before, after, texts):
    """What the header no longer has, for the functions that only served the board and are kept to be read, in board.h"""
    kept, read = set(after.split("\n")), set(re.findall(r"\w+", "\n".join(texts)))
    gone = [line for line in before.split("\n") if line not in kept and 
            (found := re.match(r"#define (\w+)|extern const void \*(\w+)_data;", line)) and (found[1] or found[2]) in read]
    text = path.read_text(encoding="ascii")
    end = text.rindex("\n#endif\n")
    path.write_text(text[:end] + "\n/* the program's data as the board's functions read it: by its place */\n" + "\n".join(gone) + "\n"
                    + text[end:], encoding="ascii")


def link_lines(links, used):
    if not links:                               # (native.py has them as pointers of the state)
        return []
    lines = ["/* ---- links to the game's data ----",
             "   What the state keeps of where it is in the data: a script's next byte, an entry of a list. X_of(record) is where, NULL for",
             "   none, and set_X(record, data) sets it. */"]
    for record, field, kind, name, what in links:
        own = f"struct {record} *{record}" if record else ""
        place = f"{record}->{field}" if record else f"ram.{field}"
        pointer = pointer_to(kind)
        getter, setter = (f"{name}_of", f"set_{name}") if record else (name, f"set_{name}")
        lines += ["", f"/* {what} */"]
        if getter in used:
            lines += [f"static inline {pointer}{getter}({'const ' + own if own else 'void'})", "{",
                      f"\treturn ({pointer})kept_link(&{place}, {place});", "}"]
        if setter in used:
            lines += [""] * (getter in used)
            lines += [f"static inline void {setter}({own + ', ' if own else ''}{pointer}{name if name != record else 'data'})", "{",
                      f"\t{place} = keep_link(&{place}, {name if name != record else 'data'});", "}"]
        if getter not in used and setter not in used:
            raise ByNameError(f"{name}: no C follows or sets it")
    return lines


# ---- src/table.c ----

class Kinds:
    """The kinds of record the tables and their links are of, each by its number in game_records"""

    def __init__(self, sizes):
        self.sizes, self.order, self.numbers = sizes, [], {}

    def of(self, kind):
        """The name of a kind's number, the kind put in with it"""
        name = self.name(kind)
        if name not in self.numbers:
            self.numbers[name] = kind
            self.order.append(name)
            for inside in self.inside(kind):
                self.of(inside)
        return name

    @staticmethod
    def plain(kind):
        return {"s8": "u8", "s16": "u16"}.get(kind, "u8" if kind in data.BYTES else kind)

    def name(self, kind):
        if isinstance(kind, Table):
            return "LIST_" + self.name(kind.kind).replace("DATA_", "", 1) if not isinstance(kind.kind, Table) \
                else "LIST_" + self.name(kind.kind)
        kind = self.plain(kind)
        return {"u8": "DATA_BYTES", "u16": "DATA_WORDS"}.get(kind, f"DATA_{kind.upper()}")

    def inside(self, kind):
        if isinstance(kind, Table):
            return [kind.kind]
        return [what.kind for _, _, what in data.RECORDS[kind][1] if not isinstance(what, str)] if kind in data.RECORDS else []

    def lines(self):
        """What table.c says of them"""
        words = [f"\t{name}," for name in self.order]
        out = ["/* the kinds of record the game's data are made of, and the parts of those that lead to others: where each is in the C's",
               "   record and in the assets', its bytes there, and what it leads to (game/program_data.h) */", "enum", "{", *words, "};", ""]
        table = []
        for name in self.order:
            kind = self.numbers[name]
            if isinstance(kind, Table):
                out += [f"static const game_record_part {name.lower()}_parts[] = {{ {{ 0, 0, DATA_LINK, {self.name(kind.kind)}, 0, 0, 0 }} }};"]
                table.append(f'\t{{ "{name.lower()}", 2, sizeof(const void *), {name.lower()}_parts, 1 }},')
                continue
            kind = self.plain(kind)
            if kind not in data.RECORDS:
                size = {"u8": 1, "u16": 2}.get(kind) or self.sizes[kind]
                table.append(f'\t{{ "{kind}", {size}, {size}, NULL, 0 }},')
                continue
            bytes_, parts = data.RECORDS[kind]
            rows = []
            for declaration, at, what in parts:
                field = re.search(r"(\w+)(?:\[\d+\])?$", declaration)[1]
                for number in range(data.many(declaration)):
                    where = f"offsetof(struct {kind}, {field}" + (f"[{number}])" if data.many(declaration) > 1 else ")")
                    rows.append("\t{ " + ", ".join(str(one) for one in self.part(where, at, what, number)) + " },")
            out += [f"static const game_record_part {kind}_parts[] =", "{", *rows, "};"]
            table.append(f'\t{{ "{kind}", {bytes_}, sizeof(struct {kind}), {kind}_parts, {len(rows)} }},')
        return [*out, "", "const game_record game_records[] =", "{", *table, "};", "",
                f"const size_t game_record_count = {len(table)};"]

    def part(self, where, at, what, number):
        if isinstance(what, Link):
            _, mask, value = what.when or (0, 0, 0)
            return where, at + 2 * number, "DATA_LINK", self.name(what.kind), what.past, f"0x{mask:02X}", f"0x{value:02X}"
        if isinstance(what, Window):
            return where, at, "DATA_LINK", self.name(what.kind), 0, 0, 0
        if isinstance(what, Self):
            return where, at, "DATA_BESIDE_IT", self.name(what.kind), what.past, 0, 0
        size = {"u8": 1, "s8": 1, "u16": 2, "s16": 2}.get(what) or self.sizes[what]
        return where, at + size * number, size, "DATA_BYTES", 0, 0, 0


def registry(names, header_text):
    """src/table.c's tables by name and the kinds of record they are of. 'names': the tables the C reads, in the assets' order"""
    sizes = {name: int(size, 16) for name, size in
             re.findall(r"^_Static_assert\(sizeof\(struct (\w+)\) == 0x([0-9A-F]+)", header_text, re.M)}
    types = dict(re.findall(r"^#define (\w+) \(\((const [\w ]+ \*+)\)\(?\1_data\)?\)$", header_text, re.M))
    kinds, rows = Kinds(sizes), []
    kinds.of("u8")
    kinds.of("u16")
    for name in names:
        if name not in types:
            raise ByNameError(f"{name}: ram.h does not declare it")
        said, stars = re.fullmatch(r"const ([\w ]+) (\*+)", types[name]).groups()
        kind = data.TABLES.get(name)
        if kind is None:
            kind = PLAIN.get(said) or said.replace("struct ", "")
            if stars != "*" or kind not in ("u8", "u16") and kind not in sizes and kind not in data.RECORDS and kind not in data.BYTES:
                raise ByNameError(f"{name}: no kind of record for {types[name]}")
        rows.append(f'\t{{ "{name}", &{name}_data, {kinds.of(kind)} }},')
    return [*(f"const void *{name}_data;" for name in names), "", *kinds.lines(), "",
            "/* the tables the C reads, by name: the loader points each to its data */", "const game_table game_tables[] =", "{", *rows,
            "};", "", f"const size_t game_table_count = {len(rows)};"]
