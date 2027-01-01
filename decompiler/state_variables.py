# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        state_variables.py
Description: the game's variables as fields of its state, each a storage of its own, and where the original has them
Version:     0.1.0
Created:     31-12-2026
Modified:    31-12-2026
Author:      Sebastian Toyos

A part of native.py. The work RAM is a block of bytes with a name at each place, and several where the game uses the same bytes for
several things. Here each name is a field of the state (struct game), in the order of the original's places:

  - names of one place and one width are one storage, a union: what one writes the other may read;
  - names of the same bytes by another width are apart. What goes from one to the other has to be said as what it is by the rules;
  - a name inside an array of records is that record's field: "slot_1_coins" is "coin_slots[0].coins";
  - a name that holds the 16-bit place of another thing is a pointer to it, by the functions ram.h has for it (links.py);
  - the names of the bytes any routine takes (scratch.py) are apart from each other, since none finds what another left, and after
    the rest: the original's state is not compared there.

The rules (tools/plain_rules/native.py) say besides:

    GROUPS   = {name: (its first place, the one after its last, what it is)}: the stretches the game clears at once. The name is no
               field: what clears it clears the fields it has
    SECTIONS = {place: what the variables from it on are}, for the rest
    SCRATCH  = the places of the bytes any routine takes, first and last
    ROWS     = {name of an array: (its type, its first place, how many, {the name of an element: which one, as the C says it})}:
               variables that are one thing of each player, or of each number of something
    COUNTS   = {name: how many there are one after another}: an array the names say nothing of
    MORE     = {name: (its type, its place)}: a variable that has no name in symbols.txt, or that only the runtime has
    KINDS    = {name: its type}, of the same bytes, where a function has a pointer to it or to another
    READS    = {name: what the C reads for it}: a name for a part of another variable
    ADDED    = {name: (its structure, what it is, [(a path in it, its place, how many bytes one after another, their kind if not STATE_BYTE)])}: a part of the state
               that only other versions of the program have (decompiler/variants.py), after all the rest: bytes, where those have them
"""
import re
from collections import defaultdict


def pointer_to(link):
    """The type of a link, by what it leads to: a structure of the state's, a value of it, or data of the program's (its whole type)"""
    return f"{link if link.startswith('const ') else POINTED.get(link) or f'struct {link}'} *"


class VariablesError(Exception):
    pass


POINTED = {"byte_variable": "uint8_t", "word_variable": "uint16_t", "floor_cell": "uint8_t", "floor_map_cell": "uint8_t",
           "map_offset": "uint16_t"}


class Variable:
    """A storage of the state: its names, the first place of its bytes, a value's bytes, how many values, and the structure a link
    of it leads to (or the type of a value, for a link to one)"""

    def __init__(self, names, kind, place, size, count=0, link=None):
        self.names, self.kind, self.place, self.size, self.count, self.link = names, kind, place, size, count, link

    def declaration(self, name):
        kind = pointer_to(self.link) if self.link else f"{self.kind[name]} "
        return f"{kind}{name}{f'[{self.count}]' if self.count else ''};"

    def lines(self):
        if len(self.names) == 1:
            return [f"\t{self.declaration(self.names[0])}"]
        return ["\tunion", "\t{", *(f"\t\t{self.declaration(name)}" for name in self.names), "\t};"]


class Array:
    """An array of records of the state"""

    def __init__(self, struct, name, many, place, size):
        self.struct, self.name, self.many, self.place, self.size = struct, name, many, place, size

    def lines(self):
        return [f"\tstruct {self.struct} {self.name}[{self.many}];"]


def kind_of(field):
    return f"{'' if field.signed else 'u'}int{field.bits}_t"


class Variables:
    """'fields': the work RAM's, {name: its address, bits, count, signed}; 'records' and 'arrays': native.py's; 'links': {name: what
    it leads to}; 'used': the names something has"""

    def __init__(self, fields, records, arrays, links, used, said):
        self.said, self.groups = said, said["GROUPS"]
        self.arrays = [Array(struct, name, many, first, records[struct].size) for struct, (name, many, first) in arrays.items()]
        self.paths, shared, self.scratch = {}, defaultdict(list), []
        first, last = said["SCRATCH"]
        rows = {one: (name, index) for name, (*_, names) in said.get("ROWS", {}).items() for one, index in names.items()}
        own, counts = {array.name for array in self.arrays}, said.get("COUNTS", {})
        self.reads = said.get("READS", {})
        self.elements = {name: field.bits // 8 for name, field in fields.items() if field.count}
        self.records = records
        for name, field in sorted(fields.items(), key=lambda one: (one[1].address, one[0])):
            if name in self.groups or name not in used and name not in rows or name in own or name in said.get("ROWS", ()):
                continue
            if name in self.reads:
                continue
            size, count = field.bits // 8, counts.get(name) or field.count or 0
            inside = [array for array in self.arrays if array.place <= field.address < array.place + array.many * array.size]
            if inside:
                if field.address == inside[0].place and field.count:
                    raise VariablesError(f"state_variables: {name} is the array {inside[0].name}")
                self.paths[name] = self.within(inside[0], records, name, field)
            elif name in rows:
                self.paths[name] = "%s[%s]" % rows[name]
            elif first <= field.address <= last:
                self.scratch.append(Variable([name], {name: kind_of(field)}, field.address, size, count, links.get(name)))
            else:
                shared[field.address, size, count, links.get(name)].append((name, field))
        self.variables = [Variable([name for name, _ in names], {name: said.get("KINDS", {}).get(name) or kind_of(field) for name, field in names}, place, size, count, link)
                          for (place, size, count, link), names in shared.items()]
        for name, (kind, place, many, _) in said.get("ROWS", {}).items():
            (self.scratch if first <= place <= last else self.variables).append(
                Variable([name], {name: kind}, place, int(re.search(r"\d+", kind)[0]) // 8, many))
        for name, (kind, place) in said.get("MORE", {}).items():
            (self.scratch if first <= place <= last else self.variables).append(
                Variable([name], {name: kind}, place, int(re.search(r"\d+", kind)[0]) // 8))
        self.items = sorted([*self.variables, *self.arrays], key=lambda one: (one.place, getattr(one, "names", [""])[0]))
        self.names = {name for one in [*self.variables, *self.scratch] for name in one.names}
        self.cleared = {}                       # {(the first field of a stretch the C clears, the last): the group of them}

    @staticmethod
    def within(array, records, name, field):
        """The path of a name that is a field of a record of an array"""
        index, at = divmod(field.address - array.place, array.size)
        found = [one for one in records[array.struct].fields if one.place == at and one.size == field.bits // 8 and not one.view and not one.count]
        if len(found) != 1:
            return None
        return f"{array.name}[{index}].{found[0].name}"

    def keep(self, text):
        """Leaves out the names nothing of 'text' (the program's C, and what ram.h has of the rules) reads or writes"""
        used = set(re.findall(rf"\bgame\.(\w+)", text)) | set(re.findall(r"\w+", " ".join(re.findall(r"CLEAR_FIELDS\(&game, (.*?)\)", text))))
        used |= set(self.said.get("MORE", ()))
        gone = self.names - used
        for one in [*self.variables, *self.scratch]:
            one.names = [name for name in one.names if name in used]
        self.variables = [one for one in self.variables if one.names]
        self.scratch = [one for one in self.scratch if one.names]
        self.items = [one for one in self.items if isinstance(one, Array) or one.names]
        self.names -= gone
        return gone

    def has(self, name):
        """Whether the state has the variable 'name' of the work RAM, by this name or by another"""
        return name in self.names or name in self.reads or bool(self.paths.get(name)) or name in {array.name for array in self.arrays}

    # ---- the C ----

    def written(self, text, state, wrong):
        """A function's C with the state's fields for the work RAM's"""
        def cleared(found):
            first, end, _ = self.groups[found[1]]
            inside = [one for one in self.items if first <= one.place < end]
            title = [one.names[0] if isinstance(one, Variable) else one.name for one in (inside[0], inside[-1])]
            self.cleared[tuple(title)] = found[1]
            return f"CLEAR_FIELDS(&{state}, {title[0]}, {title[1]});"
        text = re.sub(rf"memset\(ram\.({'|'.join(self.groups)}), 0, sizeof\(ram\.\1\)\);", cleared, text)
        text = text.replace("memset(&ram, 0, sizeof(ram));", f"memset(&{state}, 0, sizeof({state}));")

        def element(found):
            """The value "ELEMENT(ram.name, index)" of an array said as numbers of one width"""
            name, index = found[1], found[2]
            if name in self.names:
                return f"{state}.{name}[{index}]"
            array = next((one for one in self.arrays if one.name == name), None)
            size = self.elements.get(name)
            if array and index.isdigit():
                which, at = divmod(int(index) * size, array.size)
                inside = [one for one in self.records[array.struct].fields if one.place == at and one.size == size and not one.count]
                if len(inside) == 1:
                    return f"{state}.{name}[{which}].{inside[0].name}"
            elif array and size == array.size == self.records[array.struct].fields[0].size and re.fullmatch(r"\w+", index):
                return f"{state}.{name}[{index}].{self.records[array.struct].fields[0].name}"
            return found[0]
        text = re.sub(r"\bELEMENT\(ram\.(\w+), ([^()]+)\)", element, text)

        def named(found):
            name = found[1]
            if name in self.reads:
                return self.reads[name]
            if name in self.names or name in {array.name for array in self.arrays}:
                return f"{state}.{name}"
            if self.paths.get(name):
                return f"{state}.{self.paths[name]}"
            wrong.add(name)
            return found[0]
        return re.sub(r"\bram\.(\w+)", named, text)

    def zeros(self, state, first, end):
        """The lines that put to 0 each field of the state the original has from the place 'first' up to 'end'"""
        lines = []
        for one in self.items:
            if not first <= one.place < end:
                continue
            if isinstance(one, Array) or one.count:
                name = one.name if isinstance(one, Array) else one.names[0]
                lines.append(f"\tmemset({state}.{name}, 0, sizeof({state}.{name}));")
            else:
                lines.append(f"\t{state}.{one.names[0]} = {'NULL' if one.link else 0};")
        return lines

    # ---- the structure, and the table of the places ----

    def lines(self):
        lines, titles, of = [], dict(self.said.get("SECTIONS", {})), None
        for first, end, what in self.groups.values():
            titles[first] = what
        places = sorted(titles)
        for item in self.items:
            first = max((place for place in places if place <= item.place), default=None)
            if first != of:
                lines += [""] * bool(lines) + [f"\t/* {titles[first]} */"]
                of = first
            lines += item.lines()
        lines += ["", "\t/* what a routine leaves for the ones it calls, or finds from them */"]
        for item in self.scratch:
            lines += item.lines()
        for name, struct, comment, _ in self.said.get("NOBODY", ()):
            lines += ["", f"\t/* {comment} */", f"\tstruct {struct} {name};"]
        for name, (struct, comment, _) in self.said.get("ADDED", {}).items():
            lines += ["", f"\t/* {comment} */", f"\tstruct {struct} {name};"]
        return lines

    def rows(self, structs):
        """[(a name of a storage, its place, what it is, how many, the bytes of what a link leads to)]"""
        rows = []
        for item in sorted(self.variables, key=lambda one: (one.place, one.size)):
            what = "STATE_DATA_LINK" if (item.link or "").startswith("const ") else "STATE_LINK" if item.link else {1: "STATE_BYTE", 2: "STATE_WORD"}[item.size]
            if set(item.names) & set(self.said.get("DIGITS", ())):
                what = {"STATE_BYTE": "STATE_DIGITS", "STATE_WORD": "STATE_DIGITS_WORD"}[what]
            rows.append((item.names[0], item.place, what, item.count or 1))
        for name, (_, _, places) in self.said.get("ADDED", {}).items():
            rows += [(f"{name}.{path}", place, *(kind or ["STATE_BYTE"]), count) for path, place, count, *kind in places]
        return rows
