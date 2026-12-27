"""
Name:        memory.py
Description: what is in each memory of the program, cell by cell: the C's variables, records and tables in place of addresses
Version:     0.1.0
Created:     25-12-2026
Modified:    26-12-2026
Author:      Sebastian Toyos

A file of the game's says it (NATIVE_MEMORY in its profile), a line a cell, by its place in the original:
    memory NAME ADDRESS SIZE        a memory: its cells follow, each by its place in it
    data                            the program's data: its cells follow, each by its address; in a table [COUNT+MORE], the
                                    program reads that many more, which are the bytes of what follows it
                                    (a cell named - is what nothing reads: the table before it ends there)
    enum NAME                       numbers with names, from 0 on: a line each follows
      ENUMERATOR WORD               the C's name for it, and the assets'
    struct NAME made                a record that the original has in another way, of a length that what is in it says: its cells
                                    follow, with a - for a place. The game's own tools read a table of them (tables.py's 'made'), and
                                    its tests say where the original has each of its records
    struct NAME SIZE [as OTHER...] [of WHOLE] [begins FIRST] [partly] [upto] [cut] [reused] [extern]  a record: its cells follow
      PLACE NAME TYPE[COUNT]
        'as': the names the first stage's structs have for it; 'of': it is no more than the first bytes of a WHOLE, whose
        cells and C type it has; 'begins': in C its first fields are the ones FIRST has, whose cells it gets, so that a
        pointer to a FIRST may be to one of these; 'partly': the bytes it does not name are another's; 'upto': its last cell is
        an array of no more than that many, and in the data one ends where the next cell begins; 'cut': the last of an array of
        them in the data has only its first cells, as far as the next cell (of an 'upto' record's too); 'reused': one is taken
        again without being cleared, so in C the numbers that are in one place and of one size are a union; 'extern': the C has it
        in a header of its own, with other things in it: it has no cells, only its size, for the pointers to one, and a table of
        them in the data is the runtime's
A type is u8 s8 u16 s16 u32 s32, a record's name, or what a pointer is to, after how the original keeps it:
    &TYPE    the low 16 bits of an address of the work RAM
    @TYPE    the low 16 bits of an address of the shared RAM
    ^TYPE    the low 16 bits of an address of the program's data
    *TYPE    a whole address, 32 bits
    !TYPE    a whole address of which the bus has 24 bits, and no more: the work RAM at FF0000
    ~TYPE    how far it is from the cell itself, 16 bits
    -TYPE    how far it is from the start of the cell's table, 16 bits; -PLACE:TYPE, from that address of the data
    >TYPE    what follows it in the original, which keeps nothing: 0 bytes
    ?TYPE    the low 16 bits of an address of the work RAM or of the shared one, whichever has a place with them
    %PLACE:TYPE  one of an 'extern' table, by the low 16 bits of what the original has in it for it, in the bank PLACE
    =TYPE    the same, whole, as the chip that draws it takes it: 8 bits of its width, those 16 and 8 of its bank (which one each
             of these two is, the game's own tools say: tables.py)
    +TYPE    one of an 'extern' table of another program, by the low 16 bits of where that one's data has it
and an integer that the original keeps as so many times what it counts, or with that much more, is TYPE*TIMES or TYPE*TIMES+MORE
(MORE in hexadecimal): the C has the count (what uses it is to be by hand: the first stages' C has the original's). A byte that is
only a yes or a no is bool*255, or bool*128 if the original's yes is its top bit. TYPE:ENUM is a number that one of those enums names. A letter is a
char of the C's, which the original keeps as its place in a font (FONTS, below); letter+PLACE, in the font that begins there. A step is a
number that a count is waited to get to, or that no count does (never), with all its bits in the original. A colour is the
struct colour of the game's, its red, green and blue, which the original has in one number of 16 bits (colour_of). Traits are the struct sprite_traits of the game's, which
the original has in 16 bits too: ten of its colours, and TRAITS over them. A decimal and a clock are uint32_t in the C, and
the original has their digits apart (number_of_digits). In a record of the data, TYPE&MASK (in
hexadecimal) is what those bits of the place have, down to the lowest of them: what the original packs in one number is several.
With "code:NAME" for a function, whose type a line has: routine NAME PARAMETERS (as C has them). And three lines about the program's functions, for what nothing in the file or the C says:
    over PLACE NAME TYPE[COUNT] in FUNCTION...      in a memory: what is there while those run, instead (a memory of its own)
    over PLACE NAME TYPE[COUNT] before FUNCTION...  the same, of what is written there before the rest is, in a frame of both
    over PLACE NAME TYPE[COUNT] [as NAME...]        in a record: what some of them have there, instead (a field of its own),
                                                    where the first stage has a field, or a struct, of one of the names; 'before' as above
    also PLACE NAME TYPE                            in a memory: the original keeps there, too, what the C's one variable NAME has
    tests PLACE NAME TYPE[COUNT]                    in a memory: what the tests alone write there, for a pointer of the program
    copied PLACE SIZE COUNT [ADDRESS]               in a memory: records that are all cleared, or that start as a copy of one of the
                                                    data, before the program writes over them in the same frame (for the tests to
                                                    tell one from the other); the first that has a place is the one that says it
    pointer FUNCTION VARIABLE TYPE [BYTES]          the variable has an address, 'BYTES' past the start of what it is to
    number FUNCTION VARIABLE                        it has none, though it is used as one
(a VARIABLE "*NAME" is what a pointer to a result has, and "return" what the function gives). Every byte is of one cell and no more: what the program reads wider is two of them, what it
reads narrower is a part of one. So the C needs neither the original's addresses nor its order of bytes.
"""
import re
from dataclasses import dataclass, field

INTEGERS = {f"{sign}{bits}": ("int", bits, sign == "s") for sign in "us" for bits in (8, 16, 32)}
INTEGERS["bool"] = ("int", 8, False, "bool")
INTEGERS["letter"] = ("int", 8, False, "letter")
INTEGERS["colour"] = ("int", 16, False, "colour")
INTEGERS["traits"] = ("int", 16, False, "traits")
INTEGERS["step"] = ("int", 16, False, "step")         # when all its bits are, never
INTEGERS["decimal"] = ("int", 32, False, "decimal")
INTEGERS["clock"] = ("int", 32, False, "clock")
TRAITS = ("mirrored", "upside_down", "ship_passes", "shots_pass", "gives_energy", "in_use")      # from bit 10 on, over the colours
DIGITS_AND_CAPITALS = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ"
# where each font begins among the pictures of letters, and which they are, in the original's order: a small ! is two of them and a small
# @ the whole line of the copyright; a ~ is a place as wide as the font's own with nothing in it
FONTS = {0: DIGITS_AND_CAPITALS + " abcdefghijklmnopqrstuvwxyz!/_.,@", 0x45: DIGITS_AND_CAPITALS + "~", 0xB8: DIGITS_AND_CAPITALS + "~.>|_"}
STORED = {"&": 2, "@": 2, "^": 2, "*": 4, "!": 4, "~": 2, "?": 2, "-": 2, ">": 0, "%": 2, "=": 4, "+": 2}


WHOLE = {}                          # a record's name -> the one it is the first bytes of, which is its type in C


def is_code(kind):
    return kind[0] == "code"


def is_letter(kind):
    return kind[3:] == ("letter",)


def letter_of(number, first=0):
    """The C's letter for one of the original's, of the font that begins at 'first'"""
    return FONTS[first][number - first]


def is_colour(kind):
    return kind[3:] == ("colour",)


def is_traits(kind):
    return kind[3:] == ("traits",)


def is_digits(kind):
    return kind[3:] in (("decimal",), ("clock",))


def number_of_digits(kind, number):
    """What a number that the original has with four bits for each decimal digit is: a decimal, or a clock, that has sixties of
    sixties. One that has something else than digits is no such number, and is itself"""
    digits = f"{number:08X}"
    if not digits.isdecimal():
        return number
    if kind[3] == "decimal":
        return int(digits)
    return sum(int(digits[at:at + 2]) * 60 ** (3 - at // 2) for at in range(0, 8, 2))


def traits_of(number):
    """A sprite's colours, and those of TRAITS that it has, with commas between them"""
    return ",".join([str(number & 0x3FF), *(name for bit, name in enumerate(TRAITS, 10) if number >> bit & 1)])


def colour_of(number):
    """The red, green and blue of one of the original's colours, 0 to 31: it has four bits of each, and the lowest of each over them"""
    if number & 0x8000:
        raise SystemExit(f"{number:04X} is a colour that lights up, which the assets cannot say")
    return tuple((number >> 4 * part & 0xF) << 1 | number >> 12 + part & 1 for part in range(3))


ASIDE, ASIDE_WHERE = 0x10000, 0x20000        # runtime/include/game/shape.h has the same


@dataclass
class Cell:
    name: str
    place: int
    type: tuple
    count: int = 0                  # 0: no array
    note: str = ""
    before: bool = False            # an 'over' that, in a frame of both, was written before the rest
    aside: int = 0                  # an 'over' that never goes to the original's memory (ASIDE), or only where the others have
                                    # this and no more (ASIDE_WHERE + it)
    past: int = 0                   # of a table, how many more the program reads, of the next one's bytes
    times: int = 1                  # what the original has is so many times the C's, and so much more
    more: int = 0
    mask: int = 0                   # the bits of its place that are its own; 0: all
    names: str = ""                 # the enum that names its numbers
    again: bool = False             # another place where the original has what another cell is
    blank: bool = False             # bytes nothing has a name for: the C has no place for them


@dataclass
class Record:
    """A struct, or a memory, whose cells are its variables"""
    name: str
    size: int
    cells: list = field(default_factory=list)
    base: int = None                # a memory's address
    whole: str = None               # the record it is the first bytes of
    first: str = None               # the one whose fields begin it
    partly: bool = False
    upto: bool = False
    cut: bool = False
    reused: bool = False
    extern: bool = False
    made: bool = False
    constant: bool = False
    over: list = field(default_factory=list)        # [(cell, the functions, the fields or the structs that see it)]
    copied: list = field(default_factory=list)      # its records that start as a copy: where, how long, how many, of what
    tests: list = field(default_factory=list)       # what only the tests put there


@dataclass
class Path:
    """Where an address falls: from 'root' down, each step a cell's name or an index (a value), to something of 'type', 'inner'
    bytes into it"""
    steps: list
    type: tuple
    inner: int
    rest: list


class Lost(Exception):
    """An address the memory's map does not explain"""


def read_times(text):
    """A type without how many times the C's the original's is, and that: (TYPE, {what the cell gets})"""
    if match := re.fullmatch(r"(.+)&([0-9A-F]+)", text):
        return match[1], {"mask": int(match[2], 16)}
    if match := re.fullmatch(r"([us]\d+):(\w+)", text):
        return match[1], {"names": match[2]}
    if match := re.fullmatch(r"(letter)\+([0-9A-F]+)(\[.*\])?", text):
        return match[1] + (match[3] or ""), {"more": int(match[2], 16)}
    match = re.fullmatch(r"([us]\d+|bool)\*(\d+)(?:\+([0-9A-F]+))?(\[.*\])?", text)
    return (match[1] + (match[4] or ""), {"times": int(match[2]), "more": int(match[3] or "0", 16)}) if match else (text, {})


def read_type(text):
    count = 0
    match = re.fullmatch(r"(.*)\[(\w+)\]", text)
    if match:
        text, count = match[1], int(match[2], 0)
    return whole_type(text), count


def whole_type(text):
    if text[0] in STORED:
        inner, base = text[1:], ""
        if text[0] in "-%" and (match := re.match(r"([0-9A-F]+):", inner)):
            inner, base = inner[match.end():], match[1]
        constant = inner.startswith("const:")
        return "ptr", whole_type(inner.removeprefix("const:")), constant, text[0] + base
    if text.startswith("code:"):
        return "code", text[5:]
    return INTEGERS.get(text) or ("struct", text)


class Memory:
    def __init__(self, texts, over):
        """'texts' are the files' own, 'over' gives how a value is divided exactly (places.over)"""
        self.head = []                  # (the lines a map has for the header the programs share)
        self.enums = {}                 # {its name: [(the C's name, the assets', what is said of it)]}
        self.records, self.memories, self.data = {}, {}, Record("data", 0, base=0, constant=True)
        self.over, self.function, self.told, self.routines, self.seen = over, None, {}, {}, {}
        self.ends = None                # (where each cell of the data ends: the next one's place)
        self.view = ()                  # (what the first stage saw there: the struct's name and the field's)
        self.wanted = None              # (how many bytes what is looked for has, when that is known)
        for text in texts:
            self.read(text)
        self.seen = {**{name: name for name in self.records if name not in self.seen}, **self.seen}
        for record in self.records.values():
            if record.first:
                record.cells += self.records[record.first].cells
        for record in [*self.records.values(), *self.memories.values(), self.data]:
            record.cells.sort(key=lambda cell: cell.place)
            if not record.whole:
                self.fill(record)
        for record in self.records.values():
            if record.whole:
                WHOLE[record.name] = record.whole
                whole = self.records[record.whole]
                record.cells = [cell for cell in whole.cells if cell.place < record.size]
                record.over = [(cell, names) for cell, names in whole.over if cell.place + self.size(cell.type) * max(cell.count, 1) <= record.size]

    def read(self, text):
        now = None
        for number, line in enumerate(text.splitlines(), 1):
            if line == "header" or now is self.head and line.startswith("\t"):
                now = self.head
                self.head += [line[1:]] if line.startswith("\t") else []
                continue
            line, _, note = line.partition("#")
            words = line.split()
            if not words:
                continue
            if words[0] == "memory":
                now = self.memories[words[1]] = Record(words[1], int(words[3], 16), base=int(words[2], 16))
            elif words[0] == "data":
                now = self.data
            elif words[0] == "enum":
                now = self.enums[words[1]] = []
            elif type(now) is list and now is not self.head and len(words) == 2 and words[0].isupper():
                now.append((*words, note.strip()))
            elif words[0] == "struct" and words[2:] == ["made"]:
                now = self.records[words[1]] = Record(words[1], 1, made=True, constant=True)
                self.seen[words[1]] = words[1]
            elif isinstance(now, Record) and now.made and words[0] == "-" and len(words) == 3:
                said, times = read_times(words[2])
                kind, count = read_type(said)
                now.cells.append(Cell(words[1], len(now.cells), kind, count, note.strip(), **times))
            elif words[0] == "struct":
                said = {"as": []}
                part = None
                for word in words[3:]:
                    if word in ("as", "of", "begins", "partly", "upto", "cut", "reused", "extern"):
                        part = word
                        said.setdefault(part, [])
                    else:
                        said[part].append(word)
                now = self.records[words[1]] = Record(words[1], int(words[2], 16), whole=said.get("of", [None])[0],
                                                      first=said.get("begins", [None])[0], partly="partly" in said,
                                                      upto="upto" in said, cut="cut" in said, reused="reused" in said,
                                                      extern="extern" in said)
                self.seen.update({name: words[1] for name in said["as"]})
            elif words[0] == "over":
                said, times = read_times(words[3])
                kind, count = read_type(said)
                aside = 0
                if words[4:5] == ["aside"]:
                    aside = ASIDE_WHERE + int(words[5], 16) if words[5:] else ASIDE
                now.over.append((Cell(words[2], int(words[1], 16), kind, count, note.strip(), before=words[4:5] == ["before"], aside=aside,
                                      **times), {words[2], *words[5:]}))
            elif words[0] == "also":
                said, times = read_times(words[3])
                now.cells.append(Cell(words[2], int(words[1], 16), read_type(said)[0], again=True, **times))
            elif words[0] == "tests":
                kind, count = read_type(words[3])
                now.tests.append(Cell(words[2], int(words[1], 16), kind, count, note.strip()))
            elif words[0] == "routine":
                self.routines[words[1]] = " ".join(words[2:])
            elif words[0] == "number":
                self.told[words[1], words[2]] = None
            elif words[0] == "pointer":
                constant = words[3].startswith("const:")
                kind = whole_type(words[3].removeprefix("const:"))
                self.told[words[1], words[2]] = kind, constant, int(words[4], 16) if len(words) > 4 else 0
            elif words[0] == "copied":
                now.copied.append((*(int(word, 16) for word in words[1:4]), int(words[4], 16) if len(words) > 4 else 0))
            elif now is not None and len(words) == 3:
                past = re.search(r"(?<=\w)\+(\d+)(?=\]$)", words[2]) if now is self.data else None
                said, times = read_times(words[2].replace(past[0], "") if past else words[2])
                kind, count = read_type(said)
                now.cells.append(Cell(words[1], int(words[0], 16), kind, count, note.strip(), past=int(past[1]) if past else 0,
                                      blank=words[1] == "-", **times))
            else:
                raise SystemExit(f"the memory's map, line {number}: {line}")

    def fill(self, record):
        """Names what no cell has, and checks that no byte is of two"""
        at, filled = 0, []
        if record.made:
            return
        for cell in record.cells:
            if cell.mask and filled and filled[-1].mask and not self.bits(cell) & self.bits(filled[-1]):
                filled.append(cell)
                continue
            if cell.place < at:
                raise SystemExit(f"{record.name}: {cell.name} begins at {cell.place:X}, inside {filled[-1].name}")
            if cell.place > at and not record.constant and not record.partly:
                filled += self.unused(at, cell.place)
            filled.append(cell)
            at = cell.place + (self.least(cell) if record.constant else self.size(cell.type) * max(cell.count, 1))
        if not record.constant:
            if at > record.size:
                raise SystemExit(f"{record.name} has {record.size:X} bytes and its cells {at:X}")
            if at < record.size and not record.partly:
                filled += self.unused(at, record.size)
        record.cells = filled

    def bits(self, cell):
        """Which ones of its record a cell with a mask has"""
        return cell.mask << 8 * (0x1000 - cell.place - self.size(cell.type))

    def least(self, cell):
        """The bytes a cell of the data has whatever follows it"""
        record = self.records.get(cell.type[1]) if cell.type[0] == "struct" else None
        if record and record.made:
            return 1
        if record and record.cut and cell.count:
            return (cell.count - 1) * record.size + self.size(record.cells[0].type)
        record = None if cell.count else record
        return record.cells[-1].place if record and record.upto else self.size(cell.type) * max(cell.count, 1)

    def length(self, cell):
        """How many the last array of an 'upto' record of the data has: what fits before the next cell; None for another"""
        record = self.records.get(cell.type[1]) if cell.type[0] == "struct" and not cell.count else None
        if not record or not record.upto:
            return None
        last = record.cells[-1]
        return min(last.count, (self.end(cell) - cell.place - last.place) // self.size(last.type))

    def rest(self, cell):
        """The bytes of one more, after those, when the last array is of 'cut' records: only its first cells"""
        length = self.length(cell)
        last = self.records[cell.type[1]].cells[-1] if length is not None else None
        if not last or last.type[0] != "struct" or not self.records[last.type[1]].cut or length >= last.count:
            return 0
        return self.end(cell) - cell.place - last.place - length * self.size(last.type)

    def end(self, cell):
        if self.ends is None:
            places = [one.place for one in self.data.cells]
            self.ends = {place: after for place, after in zip(places, places[1:] + [1 << 32])}
        return self.ends[cell.place]

    def begins(self, one, other):
        """Whether a record's first fields are another's"""
        while one and one != other:
            one = self.records[one].first
        return bool(one)

    def related(self, one, other):
        """Whether two records are of the same storage: one is the beginning of the other, or they are both of a third"""
        def first(name):
            while name and (record := self.records[name]) and (record.whole or record.first):
                name = record.whole or record.first
            return name
        return first(one) == first(other)

    def uneven(self, cell):
        """Whether a cell of the data may have less than its record says"""
        record = self.records.get(cell.type[1]) if cell.type[0] == "struct" else None
        return record and (record.upto or record.cut)

    def cut(self, cell):
        """The bytes the last of an array of 'cut' records of the data has; None for a whole one"""
        record = self.records.get(cell.type[1]) if cell.type[0] == "struct" and cell.count else None
        left = self.end(cell) - cell.place - (cell.count - 1) * record.size if record and record.cut else None
        return left if left is not None and left < record.size else None

    @staticmethod
    def unused(start, end):
        """The bytes nothing has a name for"""
        return [Cell(f"unused_{start:X}", start, INTEGERS["u8"], end - start, blank=True)]

    def size(self, kind):
        if kind[0] == "int":
            return kind[1] // 8
        if kind[0] == "ptr":
            return STORED[kind[3][0]]
        if kind[0] == "struct":
            if kind[1] not in self.records:
                raise SystemExit(f"the memory's map has no struct {kind[1]}")
            return self.records[kind[1]].size
        raise Lost(f"no size: {kind}")

    # ---- from an address to a path ----

    def memory_at(self, address):
        for memory in self.memories.values():
            if memory.base <= address & 0x1FFFFF < memory.base + memory.size:
                return memory, (address & 0x1FFFFF) - memory.base
        if address < 0x40000 and self.data.cells:
            return self.data, address
        raise Lost(f"no memory at {address:X}")

    def cell_at(self, record, place, reach=False):
        """The cell a place is in; with 'reach', the one that begins just after it too (an index that is never 0)"""
        found = None
        for cell, functions in record.over:
            if (self.function in functions or record.base is None and not functions.isdisjoint(self.view)) and \
                    cell.place <= place < cell.place + self.size(cell.type) * max(cell.count, 1) and self.has(cell, place - cell.place):
                return cell
        if reach and self.wanted:
            # (of two arrays, one after the other, the one of things that size)
            for cell in record.cells:
                if cell.count and self.size(cell.type) == self.wanted and cell.place - self.wanted == place:
                    return cell
        for cell in reversed(record.cells) if record.constant and not reach else record.cells:
            end = cell.place + self.size(cell.type) * max(cell.count, 1)
            if record is self.data and self.uneven(cell):
                end = min(end, self.end(cell))
            if reach and cell.count and cell.place - self.size(cell.type) <= place < cell.place:
                return cell
            if cell.place <= place < end:
                found = cell
                if not reach or cell.count or cell.type[0] == "struct":
                    return cell
        if found is None:
            raise Lost(f"no cell at {place:X} of {record.name}")
        return found

    def has(self, cell, inner):
        """Whether a cell says what is so far into it: a record that is only partly another's may not"""
        if cell.type[0] != "struct" or not self.records[cell.type[1]].partly:
            return True
        return any(one.place <= inner < one.place + self.size(one.type) * max(one.count, 1) for one in self.records[cell.type[1]].cells)

    def descend(self, record, place, terms, stop):
        """The path to what is 'place' bytes into a record, plus the values 'terms'; 'stop' says of a (type, inner, rest)
        whether it is what is looked for: the first one from the outside is given"""
        cell = self.cell_at(record, place, bool(terms))
        if cell.times != 1 or cell.more:
            raise Lost(f"{cell.name}, which the C counts in another way: what uses it is to be by hand")
        steps, inner = [cell.name], place - cell.place
        if cell.count:
            return self.index(steps, cell.type, inner, terms, stop)
        return self.inside(steps, cell.type, inner, terms, stop)

    def index(self, steps, kind, inner, terms, stop):
        """Into an array: the terms that are whole elements are its index"""
        size, whole, rest = self.size(kind), [], []
        uneven = kind[0] == "struct" and self.records[kind[1]].upto         # (each has its own length: no number leads to one)
        for term in terms:
            divided = None if uneven else self.over(term, size, kind)
            (rest if divided is None else whole).append(term if divided is None else divided)
        if kind[0] == "struct" and self.records[kind[1]].partly and not 0 <= inner < size and not any(
                cell.count and cell.type == kind for one in [*self.memories.values(), *self.records.values()] for cell in one.cells):
            raise Lost(f"no {kind[1]} has what is at {inner:X}")
        return self.inside(steps + [(inner // size, whole)], kind, inner % size, rest, stop)

    def inside(self, steps, kind, inner, rest, stop):
        if stop(kind, inner, rest):
            return Path(steps, kind, inner, rest)
        if kind[0] == "struct":
            path = self.descend(self.records[kind[1]], inner, rest, stop)
            return Path(steps + path.steps, path.type, path.inner, path.rest)
        raise Lost(f"nothing like that there: {kind} + {inner:X}{' + ...' if rest else ''}")
