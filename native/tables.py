"""
Name:        tables.py
Description: the program's tables as text: each by its name, a field of the C's records by its name, and the C's own numbers
Version:     0.1.0
Created:     26-12-2026
Modified:    26-12-2026
Author:      Sebastian Toyos

The memory's map (native/memory.py) says where the original's data has each table and what each number of it is. This writes
what the C has there: no address, no order of bytes, no size. The loader (runtime/src/tables.c) reads it back by the names.

    [NAME]                      a table: a variable of the program's
    FIELD FIELD.FIELD FIELD*3   an array of records: the names of its columns, as many values as '*' says of one,
    1 2 table[3] none 5 6       and a record a line; what goes on in the next line has spaces before it
    FIELD: 1 2 3                a record: its fields, each with its values; what goes on in the next line has spaces before it
    FIELD: FIELD FIELD          a field that is an array of records: its columns, and a record a line, with spaces before it
      1 2
    1 2 3 4                     anything else: its values, in as many lines as there are

A number that an enum of the map's names is that name. Letters are between quotes, all of an array's together, up to the last there is. A colour is RED,GREEN,BLUE,
0 to 31 each. A sprite's traits are its colours' number and, after commas,
the names of those it has. A pointer is the name of what it is to (table[3].field), or none; a function's is its name. A - is what a record has nothing in. A # starts a comment.
"""
from .memory import WHOLE, colour_of, is_code, is_colour, is_digits, is_letter, is_traits, letter_of, number_of_digits, traits_of

NUMBERS_A_LINE = 16
WIDTH = 120


class Missing(Exception):
    """An address that no table nor variable has"""


class Tables:
    """'image' is the program's data as the original has it, 'routines' {address: name} of its functions, 'said' says a
    number of a field in another way: {(record's name or None, cell's name): function}. 'instead' has what is given for a
    pointer of the original's data that has something else, {address: text}: what the original reads there by going past the end
    of something. 'short' says which bytes of a table
    the original has, {its name: them}: the rest is given as 0. 'variables' are the only ones a table may point to.
    'either' has the records some of whose fields are in the place of others, {name: (such a field, those others)}: where the
    first is a pointer to something, the others are 0; or else it is none. Without others, both are given. 'outside' has, for each
    'extern' record, what gives the name of one of its table's: by 'number', its place in that; or by 'word' or 'whole', what the
    original has for it (memory.py's % and =); or by 'place', where another program's data has it (its +). 'made' has, for each table
    of 'made' records, [{field: what it has}]: what one does not say is a -, or nothing at the end of its line"""

    def __init__(self, memory, image, routines, said=None, instead=None, short=None, variables=(), either=None, outside=None, made=None, lengths=None):
        self.memory, self.image, self.routines, self.said, self.instead = memory, image, routines, said or {}, instead or {}
        self.short, self.variables, self.either, self.outside = short or {}, variables, either or {}, outside or {}
        self.made, self.lengths = made or {}, lengths or {}
        self.tables = {cell.type[1]: cell for cell in memory.data.cells if cell.type[0] == "struct" and memory.records[cell.type[1]].extern}
        self.cells = [cell for cell in memory.data.cells if not cell.blank and cell.name != "-"] + [cell for cell, _ in memory.data.over]
        self.cells = [cell for cell in self.cells if cell not in self.tables.values()]
        self.cells.sort(key=lambda cell: cell.place)
        self.starts = {cell.place: cell for cell in reversed(self.cells)}

    # ---- the numbers ----

    def raw(self, at, size, signed=False):
        return int.from_bytes(self.image[at:at + size], "big", signed=signed)

    def number(self, cell, at):
        size = self.memory.size(cell.type)
        value = self.raw(at, size, cell.type[2])
        if cell.mask:
            return self.masked(cell, at)
        if is_letter(cell.type) or is_colour(cell.type) or is_traits(cell.type) or is_digits(cell.type):
            return value
        if cell.type[3:] == ("bool",):
            if value not in (0, cell.times):
                raise SystemExit(f"{cell.name}: {value:X} at {at:06X} is neither a yes nor a no")
            return int(value != 0)
        if (cell.times, cell.more) == (1, 0):
            return value
        value = value - cell.more & (1 << 8 * size) - 1          # (so much more may be so much less: it goes round)
        if cell.type[2] and value >> 8 * size - 1:
            value -= 1 << 8 * size
        if value % cell.times:
            raise SystemExit(f"{cell.name}: {value:X} at {at:06X} is not {cell.times} times a number")
        return value // cell.times

    def masked(self, cell, at):
        """What the bits of a cell have"""
        return (self.raw(at, self.memory.size(cell.type)) & (cell.mask or -1)) // (cell.mask & -cell.mask or 1)

    # ---- the pointers ----

    def target(self, cell, at, table):
        """The address a pointer has, or None; 'table' is where the table it is in begins"""
        mark, base = cell.type[3][0], cell.type[3][1:]
        if mark == ">":
            return at
        raw = self.raw(at, self.memory.size(cell.type))
        near = raw - 0x10000 if raw & 0x8000 else raw
        if base:
            return int(base, 16) + near
        if mark == "~":
            return at + near
        if mark == "-":
            return table + near
        if not raw:
            return None
        if mark == "&" or mark == "?" and raw >= 0x8000:
            return 0x1F0000 | raw
        if mark in "@?":
            return 0xC0000 | raw
        if mark == "^":
            return near & 0x3FFFF
        return raw & 0x1FFFFF

    def said_path(self, address, kind):
        """The C's name for what is at an address, of that type"""
        if address in self.starts and self.fits(self.starts[address], kind):
            return self.starts[address].name
        found = []
        if address < 0x40000:
            for cell in self.cells:
                if cell.place <= address < cell.place + self.length(cell):
                    path = self.inside(cell, address - cell.place, kind)
                    if path is not None:
                        found.append(cell.name + path)
        else:
            for memory in self.memory.memories.values():
                if memory.base <= address < memory.base + memory.size:
                    for cell in memory.cells:
                        inner = address - memory.base - cell.place
                        if not cell.blank and 0 <= inner < self.memory.size(cell.type) * max(cell.count, 1):
                            path = self.inside(cell, inner, kind)
                            if path is not None:
                                if f"{memory.name}.{cell.name}" not in self.variables:
                                    raise SystemExit(f"a table points to {memory.name}.{cell.name}, which the settings do not have")
                                found.append(f"{memory.name}.{cell.name}{path}")
        if not found:
            raise Missing(f"{address:06X}, a {kind[1] if kind[0] == 'struct' else kind[0]}")
        return min(found, key=len)

    def length(self, cell):
        length = self.memory.length(cell)
        if length is not None:
            last = self.memory.records[cell.type[1]].cells[-1]
            return last.place + length * self.memory.size(last.type) + self.memory.rest(cell)
        return self.memory.size(cell.type) * max(cell.count, 1)

    def fits(self, cell, kind):
        return cell.type[:2] == kind[:2] or cell.type[0] == kind[0] == "ptr" or \
            cell.type[0] == kind[0] == "struct" and self.memory.related(cell.type[1], kind[1])

    def inside(self, cell, inner, kind):
        """The rest of the name of what is 'inner' bytes into a cell, or None if nothing of that type begins there"""
        size, path = self.memory.size(cell.type), ""
        if cell.count:
            path, inner = f"[{inner // size}]", inner % size
        if not inner and self.fits(cell, kind):
            return "" if path == "[0]" else path
        if cell.type[0] != "struct":
            return None
        for one in self.fields(cell.type[1]):
            if one.place <= inner < one.place + max(self.memory.size(one.type), 1) * max(one.count, 1):
                rest = self.inside(one, inner - one.place, kind)
                if rest is not None:
                    return f"{path}.{one.name}{rest}"
        return None

    def one_outside(self, cell, at, table):
        """The name of the one of an 'extern' table's that a cell has"""
        mark, bank, record = cell.type[3][0], cell.type[3][1:], cell.type[1][1]
        if mark == "+":
            place = self.masked(cell, at)
            return self.outside[record]("place", place) if place else "none"
        if mark in "%=":
            raw = self.raw(at, self.memory.size(cell.type))
            return self.outside[record]("word", (int(bank, 16), raw)) if mark == "%" else self.outside[record]("whole", raw)
        address, among = self.target(cell, at, table), self.tables[record]
        if address is None:
            return "none"
        inner, size = address - among.place, self.memory.records[record].size
        if inner % size or not 0 <= inner < among.count * size:
            raise Missing(f"{address:06X}, a {record}")
        return self.outside[record]("number", inner // size)

    def pointer(self, cell, at, table):
        if cell.type[1][0] == "struct" and cell.type[1][1] in self.tables or cell.type[3][0] == "+":
            return self.one_outside(cell, at, table)
        kind, address = cell.type[1], self.target(cell, at, table)
        if address is None:
            return "none"
        if is_code(kind):
            if address not in self.routines:
                raise Missing(f"{address:06X}, a function")
            return self.routines[address]
        return self.said_path(address, kind)

    # ---- a table's lines ----

    def fields(self, record):
        found = [cell for cell in self.memory.records[record].cells if not cell.blank and not cell.again]
        if record in self.either:
            found += [cell for cell, _ in self.memory.records[record].over if cell.name == self.either[record][0]]
        return found

    def one(self, cell, at, table, owner=None):
        if at in self.instead and cell.type[0] == "ptr":
            return self.instead[at]
        if self.given is not None and at - self.start not in self.given:
            return "none" if cell.type[0] == "ptr" else self.word(cell, 0)
        try:
            if cell.type[0] == "ptr":
                return self.pointer(cell, at, table)
        except Missing as missing:
            if cell.type[3] == ">" or owner in self.either and cell.name == self.either[owner][0]:    # one of the ways of a union
                return "none"
            raise SystemExit(f"{owner or ''}.{cell.name} at {at:06X}: nothing has {missing}") from None
        value = self.number(cell, at)
        return str(self.said[owner, cell.name](value) if (owner, cell.name) in self.said else self.word(cell, value))

    def values(self, cell, at, table, owner=None, times=None):
        """All that is in a cell, in the C's order"""
        size, found = self.memory.size(cell.type), []
        if is_letter(cell.type):
            letters = [letter_of(value, cell.more) if (value := self.raw(at + index, 1)) >= cell.more else "" for index in range(max(cell.count, 1))]
            return ['"' + "".join(letters) + '"']
        for index in range(max(cell.count, 1) if times is None else times):
            if cell.type[0] == "struct":
                given = {one.name: self.values(one, at + index * size + one.place, table, WHOLE.get(cell.type[1], cell.type[1]))
                         for one in self.fields(cell.type[1])}
                field, others = self.either.get(cell.type[1], (None, ()))
                if field and given[field] != ["none"]:
                    given.update((name, ["0"]) for name in others)
                for values in given.values():
                    found += values
            else:
                found.append(self.one(cell, at + index * size, table, owner))
        return found

    def columns(self, record, before=""):
        """The names of what is in a record, one after another"""
        found = []
        for cell in self.fields(record):
            if cell.type[0] != "struct":
                found.append(f"{before}{cell.name}{f'*{cell.count}' if cell.count and not is_letter(cell.type) else ''}")
            elif cell.count:
                for index in range(cell.count):
                    found += self.columns(cell.type[1], f"{before}{cell.name}[{index}].")
            else:
                found += self.columns(cell.type[1], f"{before}{cell.name}.")
        return found

    def lines(self, cell):
        """A table's, after its name"""
        self.start, self.given = cell.place, self.short.get(cell.name)
        at, kind = cell.place, cell.type
        if kind[0] != "struct":
            values = self.values(cell, at, at, None, max(cell.count, 1) + cell.past)
            return in_lines(values)
        fields = self.fields(kind[1])
        if self.memory.records[kind[1]].made:
            return self.made_lines(cell, fields)
        if cell.count:
            size, cut = self.memory.size(kind), self.memory.cut(cell)
            out = [" ".join(self.columns(kind[1]))]
            for index in range(cell.count + cell.past):
                if cut is not None and index == cell.count - 1:
                    out.append(" ".join(self.partial(kind[1], at + index * size, cut, at)))
                else:
                    one = type(cell)(cell.name, 0, kind)
                    out.append(" ".join(self.values(one, at + index * size, at)))
            return aligned(out)
        return self.whole(kind[1], at, at, self.lengths.get(cell.name, self.memory.length(cell)), self.memory.rest(cell))

    def made_lines(self, cell, fields):
        entries, rows = self.made[cell.name], [self.columns(cell.type[1])]
        if len(entries) != max(cell.count, 1):
            raise SystemExit(f"{cell.name} has {len(entries)}, and its map says {cell.count}")
        for entry in entries:
            if odd := entry.keys() - {field.name for field in fields} - {"#"}:
                raise SystemExit(f"{cell.name}: its records have no {', '.join(odd)}")
            if not cell.count:                                  # (one alone: a field a line)
                return [f"{field.name}: {' '.join(self.words(field, entry[field.name]))}" for field in fields if field.name in entry]
            row = []
            for field in fields:
                words = self.words(field, entry[field.name]) if field.name in entry else []
                row += words + ["-"] * ((1 if is_letter(field.type) else max(field.count, 1)) - len(words))
            while row[-1] == "-":
                row.pop()
            rows.append(row)
        if any("*" in name for name in rows[0]):
            return [" ".join(rows[0])] + [("  " if index else "") + line for row in rows[1:] for index, line in enumerate(in_lines(row))]
        widths = [max(len(row[place]) for row in rows if place < len(row)) for place in range(len(rows[0]))]
        lines = ["  ".join(word.rjust(width) if place else word.ljust(width) for place, (word, width) in enumerate(zip(row, widths))).rstrip()
                 for row in rows]
        return lines[:1] + [f"{line}  # {entry['#']}" if "#" in entry else line for line, entry in zip(lines[1:], entries)]

    def words(self, field, value):
        """All that a field of a 'made' record has: some, if it is an array"""
        return [self.word(field, one) for one in value] if isinstance(value, list) else [self.word(field, value)]

    def word(self, field, value):
        """A number of a field as the assets say it: by its name, if an enum has one"""
        if is_letter(field.type):
            return f'"{value}"'
        if is_colour(field.type):
            return ",".join(map(str, colour_of(value)))
        if is_traits(field.type):
            return traits_of(value)
        if field.type[3:] == ("step",) and value == 0xFFFF:
            return "never"
        if is_digits(field.type):
            return str(number_of_digits(field.type, value))
        return self.memory.enums[field.names][value][1] if field.names and isinstance(value, int) else str(value)

    def whole(self, record, at, table, length=None, rest=0, before=""):
        """A record's lines: 'length' is how many its last array has, when it is not all of it, and 'rest' the bytes of one more"""
        out, fields, name = [], self.fields(record), WHOLE.get(record, record)
        for field in fields:
            where, last = at + field.place, field is fields[-1] and length is not None
            times = length if last else max(field.count, 1)
            if field.type[0] != "struct":
                values = self.values(field, where, table, name, times)
                rows = in_lines(values)
                out += [f"{before}{field.name}: {rows[0] if rows else ''}".rstrip()] + [f"  {row}" for row in rows[1:]]
            elif not field.count:
                out += self.whole(field.type[1], where, table, before=f"{before}{field.name}.")
            else:
                size, one = self.memory.size(field.type), type(field)(field.name, 0, field.type)
                rows = [" ".join(self.columns(field.type[1]))]
                rows += [" ".join(self.values(one, where + index * size, table)) for index in range(times)]
                if last and rest:
                    rows.append(" ".join(self.partial(field.type[1], where + times * size, rest, table)))
                rows = aligned(rows)
                out += [f"{before}{field.name}: {rows[0]}"] + [f"  {row}" for row in rows[1:]]
        return out

    def partial(self, record, at, size, table):
        """A record that has only its first cells"""
        found = []
        for one in self.fields(record):
            if one.place + self.memory.size(one.type) * max(one.count, 1) <= size:
                found += self.values(one, at + one.place, table, record)
        return found


def in_lines(values):
    """So many numbers a line, or as many names as fit in one"""
    lines = []
    for index, value in enumerate(values):
        if not lines or len(lines[-1]) == NUMBERS_A_LINE or sum(map(len, lines[-1])) + len(lines[-1]) + len(value) > WIDTH:
            lines.append([])
        lines[-1].append(value)
    return [" ".join(line) for line in lines]


def aligned(rows):
    """Columns under their names, when it takes little room"""
    words = [row.split(" ") for row in rows]
    if len(words[0]) > 12 or any(len(row) > len(words[0]) for row in words) or any("*" in one for one in words[0]):
        return rows
    widths = [max(len(row[place]) for row in words if place < len(row)) for place in range(len(words[0]))]
    return ["  ".join(word.rjust(width) if place else word.ljust(width) for place, (word, width) in enumerate(zip(row, widths))).rstrip()
            for row in words]
