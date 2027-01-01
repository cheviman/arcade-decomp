# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        native.py
Description: the game's records as C has them: links that are pointers, no packing, one order of the fields
Version:     0.1.0
Created:     30-12-2026
Modified:    31-12-2026
Author:      Sebastian Toyos

The last of the profile's PLAINER. Until here a record is the original's bytes, each at its place, and a link in it the 16-bit
place of another (links.py). From here on it is a structure of the computer's: a link is a pointer, NULL where it leads to
nothing, and what follows it is "object->target". The original's bytes are made again only to compare a frame's state with the
original's, by a table this writes (state_places.c), which nothing of the game's reads.

The kinds of an object use the same bytes for things of their own, and now and then what one name writes another reads: the
same thing under two names. So a place and a width (a byte, 16 bits, a link) is one storage whatever the name, as it was, and the
storages of two widths over the same bytes are apart, since no computer's order makes one of the other (a link is not even as
long). What reads across widths has to be written as what it is, by the rules.

tools/plain_rules/native.py says, of the game:

    RECORDS = {structure: (its array in the state, how many, the place of the first)}
    PARTS   = {structure: [(what the fields that follow are, (the places from, up to), ...)]}: the order of what every kind has
    PLAIN   = {structure: names every kind has whose storage no kind's own name shares, though it is of the same bytes}
    ARRAYS  = {structure: {"kind.name": (type, its first place, how many, {the names it has the place of: which one})}}
    NUMBERED = {structure of one value: (the variable that is an array of them, how many)}
    FIELDS  = {structure: {"kind.name": (type, place; None: the one it has)}}: what one name was of two things; the C's rules say which each is
    EVERYWHERE = [(a regular expression, what to write for it)]: in every function, before TEXTS
    TEXTS   = {function: [(what its C says once this is done, what to write for it)]}
    LAST    = {function: [(what its C says when all this is done, what to write for it)]}
    PROJECTED = {"structure.field": the kind (game/projection.h)}: the fields whose numbers the original has in a way of its own
    DIGITS  = the paths, "structure.field" or a variable's name, of the numbers the original keeps in decimal digits: here they are numbers
    OVER    = {structure: fields over the bytes of another that are not the same thing}, in one that has no kinds
    NOBODY  = [(the state's name for it, its structure, its comment, its fields)]: what the original takes for a record where a link leads to
              none, which it finds at place 0; of two over the same bytes, the last one says what is there
    CLEARS  = {a group of the state's: (the function that clears it, field by field, its comment, one of the file it goes in[, a group inside
              it that has its own])}
    FORGETS = [(the function that clears a record's fields from one on, field by field, its structure, that field, its comment, one of the file it
              goes in[, the function that clears the last of them])]
    AFTER_CELLS  = what is other of all this where cells.py has been over the C before: native_after_cells.py
    NUMBERS_GONE = the macros of ram.h that nothing needs any more
    FIRST, AFTER_STATE = what ram.h says right before the state, and right after it
    BESIDE  = [the lines of state_places.c right after the state: what is stored beside it]
    LINES   = [(a line of ram.h's functions, what to write for it)]
    ACCESS  = {a function of ram.h of a place the program's data has: its lines now}

and of the variables what state_variables.py says.
"""
import re
import textwrap
from collections import Counter, defaultdict

from decompiler import by_name, copies, loops, pointers
from decompiler.c_text import Expression
from decompiler.copies import bare
from decompiler.loops import called
from decompiler.leftovers import Unit, name_of
from decompiler.scratch import Notes, way, written_back
from decompiler.state_variables import POINTED, Variables, pointer_to

STATE = "game"                  # the state's variable, and its structure's name
WIDE = {1: "byte", 2: "word"}


class NativeError(Exception):
    pass


def to_data(link):
    """Whether what a link leads to is the program's data, and not the state's"""
    return (link or "").startswith("const ")


# ---- a record's fields ----

class Field:
    """'view': the kind of object it is of, or None; 'place': its first byte in the original's record; 'link': the structure it
    leads to, or None"""

    def __init__(self, view, name, kind, size, count, place):
        self.view, self.name, self.kind, self.size, self.count, self.place = view, name, kind, size, count, place
        self.link = None
        self.cell = None                        # (of a cell the original keeps by its number: what of it, and the path of its row)
        self.apart = False                      # (... and whether it is not the one of the other kinds: they never set both)
        self.low = False                        # (of a link to the data: only the low byte of its place is left there)

    @property
    def path(self):
        return f"{self.view}.{self.name}" if self.view else self.name

    @property
    def slot(self):
        """The storage: an array of links has its own, after the rest"""
        if self.count and not self.link and self.view:
            raise NativeError(f"native: {self.path}: an array of numbers in a kind of record")
        if self.apart and not self.cell:
            return self.size, self.place + 0.25
        if self.cell:                           # (apart from what another kind has in those bytes: it is not said the same way)
            return self.size, self.place + (0.25 if self.apart else 0.5)
        if to_data(self.link):                  # (apart from a link to the state: neither is ever the other)
            return 3, self.place + (0.75 if self.low else 0.5)
        return (4, self.place, self.count) if self.count else (3 if self.link else self.size, self.place)

    def declaration(self):
        kind = pointer_to(self.link) if self.link else f"{self.kind} "
        return f"{kind}{self.name}{f'[{self.count}]' if self.count else ''};"


def fields_of(lines, struct):
    """The fields of a structure of ram.h's lines, in the order of the places"""
    text = "\n".join(lines)
    found = re.search(rf"^struct {struct}\n\{{\n(.*?)^\}};", text, re.S | re.M)
    if found is None:
        raise NativeError(f"native: no structure {struct}")
    body = found[1].split("\n")
    if any(line.startswith("#if") for line in body):
        body = body[[line.startswith("#if") for line in body].index(True) + 1:[line == "#else" for line in body].index(True)]
        forward = True
    else:
        forward = not pointers.REVERSED
    size = pointers.STRUCTS[struct]
    items = iter(line.strip() for line in body)

    def members(union):
        """[(name or None, its type or its own members, offset, bytes, count)] up to the closing brace, and the bytes of all"""
        found, at, most = [], 0, 0
        for line in items:
            if line.startswith("}"):
                members.closing = line
                break
            if line in ("struct", "union"):
                next(items)
                inner, many = members(line == "union")
                name = re.fullmatch(r"\} ?(\w*);", members.closing)[1]
                found.append((name or None, inner, at, many, 0))
            else:
                one = re.fullmatch(r"(struct \w+|\w+) (\w+)(?:\[(\w+)\])?;(?:\s*/\*.*\*/)?", line)
                if one is None:
                    if line:
                        raise NativeError(f"native: {struct}: {line}")
                    continue
                bits = re.search(r"int(\d+)_t", one[1])
                if bits is None:
                    raise NativeError(f"native: {struct}: a record in a record: {line}")
                count = int(one[3], 0) if one[3] else 0
                many = int(bits[1]) // 8 * (count or 1)
                found.append((one[2], one[1], at, many, count))
            most = max(most, many)
            at += 0 if union else many
        return found, most if union else at

    fields = []

    def visit(items_, base, view):
        for name, what, at, many, count in items_:
            if isinstance(what, list):
                visit(what, base + at, name or view)
            elif not re.match(r"pad_[0-9A-Fa-f]+$|per_kind_[0-9A-F]+$", name):
                start = base + at
                fields.append(Field(view, name, what, many // (count or 1), count,
                                    start if forward else size - start - many))
    whole, many = members(False)
    if many != size:
        raise NativeError(f"native: the fields of {struct} are {many} bytes and not {size}")
    visit(whole, 0, None)
    return sorted(fields, key=lambda field: (field.view or "", field.place))


class Record:
    """A structure as the computer has it, and where the original has what is in it"""

    def __init__(self, name, fields, size, parts=(), plain=(), either=()):
        self.either = either
        self.name, self.fields, self.size, self.parts, self.plain = name, fields, size, parts or [(None, (0, size))], plain
        self.shared = self.storages()

    def is_plain(self, field):
        return not field.view and (field.slot not in self.shared or field.name in self.plain)

    def storages(self):
        """The storages a kind of the record has a name for, in order: those of the bytes, of the words, of the links"""
        return sorted({field.slot for field in self.fields if field.view})

    def in_order(self):
        """The fields every kind has, as the structure has them: by its parts"""
        plain = sorted((field for field in self.fields if self.is_plain(field)), key=lambda one: one.place)
        return [field for _, *stretches in self.parts for field in plain if any(first <= field.place < end for first, end in stretches)]

    def lines(self, comment=None):
        """The structure: first what every kind has, then what each has of its own"""
        plain = [field for field in self.fields if self.is_plain(field)]
        both = [field for field in self.fields if not field.view and not self.is_plain(field)]
        lines = [f"struct {self.name}", "{"]
        for why, *stretches in self.parts:
            lines += [f"\t/* {why} */"] if why else []
            for field in sorted(plain, key=lambda one: one.place):
                if any(first <= field.place < end for first, end in stretches):
                    lines.append(f"\t{field.declaration()}")
                    plain.remove(field)
        if plain:
            raise NativeError(f"native: PARTS: {self.name}: in none of them: " + ", ".join(field.name for field in plain))
        if not any(field.view for field in self.fields):
            over = [f"{one.name}, {other.name}" for one in self.fields for other in self.fields if not one.apart and not other.apart and one.place < other.place + other.size * (
                other.count or 1) and other.place < one.place + one.size * (one.count or 1) and one.slot < other.slot]
            if over:
                raise NativeError(f"native: {self.name}: the same bytes by two widths, one to be DROPPED: " + "; ".join(over))
        views = defaultdict(list)
        for field in self.fields:
            if field.view:
                views[field.view].append(field)
        if views:
            lines += ["\t/* what a kind of object has of its own; a place several of them use is the same in all */", "\tunion", "\t{"]
            if both:
                lines += self.view(None, both)
            for view in sorted(views):
                lines += self.view(view, views[view])
            lines.append("\t};")
        return lines + ["};"]

    def view(self, name, fields):
        lines, at, pads = ["\t\tstruct", "\t\t{"], 0, 0
        order = {slot: index for index, slot in enumerate(self.shared)}
        for field in sorted(fields, key=lambda one: order[one.slot]):
            index = order[field.slot]
            if index < at:
                raise NativeError(f"native: {self.name}: {field.path}: a kind with two names for one thing")
            for kind in (1, 2, 3):
                gap = sum(slot[2] if len(slot) > 2 else 1 for slot in self.shared[at:index] if min(slot[0], 3) == kind)
                if gap:
                    pads += 1
                    lines.append("\t\t\t" + {1: f"uint8_t pad_{pads}[{gap}];", 2: f"uint16_t pad_{pads}[{gap}];",
                                             3: f"void *pad_{pads}[{gap}];"}[kind])
            lines.append(f"\t\t\t{field.declaration()}")
            at = index + 1
            # (what is written by one width and read by the other would be two things here)
            over = [one.path for one in fields if one is not field and name and not {one.path, field.path} <= set(self.either) and
                    one.place < field.place + field.size * (field.count or 1) and field.place < one.place + one.size * (one.count or 1)]
            if over:
                raise NativeError(f"native: {self.name}: {field.path}: a kind with the same bytes by two widths: {', '.join(over)}")
        return lines + ["\t\t}" + (f" {name}" if name else "") + ";"]

    def places(self):
        """[(a field that names the storage, its place, what it is, how many, the row of a cell)], one for each storage, in the order of
        the places"""
        found = {}
        for field in self.fields:
            found.setdefault((field.slot, self.is_plain(field)), field)
        return [(field.path, field.place, *((field.cell[0], 1, field.cell[1]) if field.cell else
                                            ("STATE_DATA_LINK_LOW" if field.low else field.link or WIDE[field.size], field.count or 1, None)))
                for field in sorted(found.values(), key=lambda one: (one.place, one.slot)) if not field.cell or field.cell[0]]


class Layouts:
    """ram.h's structures, those of 'records' as the computer has them; 'gone' are those nothing has now, and 'elsewhere' those of
    'records' that another header has"""

    def __init__(self, layouts, records, gone, elsewhere=()):
        self.layouts, self.records, self.gone, self.elsewhere = layouts, records, gone, elsewhere

    def __call__(self):
        text = "\n".join(self.layouts())
        after = []
        for name in (*self.records, *self.gone):
            text, many = re.subn(rf"^struct {name}\n\{{\n.*?^\}};\n", "", text, flags=re.S | re.M)
            if many != 1:
                raise NativeError(f"native: struct {name} is not in ram.h once")
            text = re.sub(rf"^_Static_assert\(sizeof\(struct {name}\).*?;\n", "", text, flags=re.S | re.M)
            text = re.sub(rf"^#define {name.upper()}\(address\) .*\n", "", text, flags=re.M)
        for name, record in self.records.items():
            after += ["", *record.lines()] if name not in self.elsewhere else []
        return [*text.split("\n"), *after]


# ---- the links' functions ----

READ, SET = r"\treturn ([A-Z_0-9]+)\(ram\.(\w+)\);", r"\tram\.(\w+) = ADDRESS\((\w+)\);"
# ... and those by_name.py has for a link to the program's data, which the memory by places keeps under a number: a pointer of its type here
KEPT_READ = r"\treturn \((const [\w ]+?) \*\)kept_link\(&(\w+)(->|\.)([\w.]+), \2\3\4\);"
KEPT_SET = r"\t(\w+)(->|\.)([\w.]+) = keep_link\(&\1\2\3, \w+\);"
GONE = "\0"             # (where a function of ram.h was)
FUNCTION = re.compile(r"^static inline ([^\n]*?)(\w+)\(([^\n]*)\)\n\{\n(.*?)\n\}$", re.S | re.M)


class Access:
    """What one of ram.h's functions of a link does: 'path' of 'record', read or set"""

    def __init__(self, record, path, sets):
        self.record, self.path, self.sets = record, path, sets


def data_links(lines):
    """[(the function, its parameters, the record: "ram" for a variable, the path, what it leads to: None where it sets it)]"""
    found = []
    for _, name_, params, body in FUNCTION.findall("\n".join(lines)):
        read, put_ = re.fullmatch(KEPT_READ, body), re.fullmatch(KEPT_SET, body)
        if read:
            found.append((name_, params, read[2], read[4], read[1]))
        elif put_:
            found.append((name_, params, put_[1], put_[3], None))
    return found


def accesses(lines, records):
    """{function: Access} of those that only read or set a link of 'records'"""
    found = {}
    for result, name, params, body in FUNCTION.findall("\n".join(lines)):
        read = re.fullmatch(r"\treturn [A-Z_0-9]+\((\w+)->([\w.]+)\);", body)
        put = re.fullmatch(r"\t(\w+)->([\w.]+) = ADDRESS\(\w+\);", body)
        one = read or put
        if one:
            kind = re.search(rf"struct (\w+) \*{one[1]}\b", params)
            if kind and kind[1] in records:
                found[name] = Access(kind[1], one[2], put is not None)
    for name, params, record, path, leads in data_links(lines):
        if record != "ram":
            found[name] = Access(re.search(rf"struct (\w+) \*{record}\b", params)[1], path, leads is None)
    return found


def variable_links(lines):
    """({function: (variable, whether it sets it)} of the variables that hold a place, {variable: what it leads to})"""
    found, leads = {}, {}
    for result, name_, params, body in FUNCTION.findall("\n".join(lines)):
        read, put_ = re.fullmatch(READ, body), re.fullmatch(SET, body)
        if read:
            found[name_], leads[read[2]] = (read[2], False), read[1].lower()
        elif put_:
            found[name_] = put_[1], True
            leads.setdefault(put_[1], re.search(rf"struct (\w+) \*{put_[2]}\b", params)[1])
    for name_, params, record, path, leads_to in data_links(lines):
        if record == "ram":
            found[name_] = path, leads_to is None
            leads.update({path: leads_to} if leads_to else {})
    return found, leads


# ---- the C ----

def name(value):
    return Expression("name", value, [], 0, 0)


def put(node, new):
    node.kind, node.value, node.parts = new.kind, new.value, new.parts


def copy(node):
    return Expression(node.kind, node.value, [copy(part) for part in node.parts], node.start, node.end)


def number(node):
    node = bare(node)
    if node.kind == "unary" and node.value == "-":
        value = copies.number_of(node.parts[0])
        return None if value is None else -value
    return copies.number_of(node)


def primary(node):
    """'node' as what a "->", a "." or an index is of"""
    inner = bare(node)
    return inner if inner.kind in ("name", "call", "member", "index") else Expression("paren", None, [inner], 0, 0)


class Writer:
    """One function's C"""

    def __init__(self, unit, facts, records, links, arrays, many, count, variables):
        self.variables = variables                          # (variable_links')
        self.unit, self.facts, self.records, self.links, self.arrays, self.count = unit, facts, records, links, arrays, count
        self.many = many
        self.types = loops.Types(facts, unit.function)
        # (a loop's own variable has its type here only)
        told = re.findall(rf"\bstruct ({'|'.join([*records, *POINTED])}) \*(\w+)(?: = |;|,|\))", unit.text())
        self.told = {name_: kind for kind, name_ in told}
        self.kinds = {}

    def record(self, node):
        """The record of 'records' a pointer is to, or one of POINTED; or None"""
        node = bare(node)
        kind = self.types.type(node)
        if kind is None and node.kind == "name":
            return self.told.get(node.value)
        found = re.fullmatch(r"(?:const )?struct (\w+)", kind[0]) if kind and kind[1] == 1 else None
        return found[1] if found and (found[1] in self.records or found[1] in POINTED) else None

    def know(self, node):
        """The types, asked while the C is still what they are told by"""
        for part in node.parts:
            self.know(part)
        if called(node) in ("AFTER", "ADDRESS"):
            self.kinds[id(node)] = self.record(node.parts[1])
        elif node.kind == "member" and node.value == "->value":
            self.kinds[id(node)] = self.kinds.get(id(bare(node.parts[0]))) or self.record(node.parts[0])

    def run(self):
        statements = list(self.unit.statements())
        whole = []
        for statement in statements:
            whole += [value for _, _, value in statement.names if value is not None] if statement.kind == "declare" \
                else statement.expressions
        for node in whole:
            self.know(node)
        for node in whole:
            self.visit(node)

    def visit(self, node):
        for part in node.parts:
            self.visit(part)
        function = called(node)
        if node.kind == "postfix" and node.parts[0].kind == "unary":
            node.parts = [Expression("paren", None, [node.parts[0]], 0, 0)]
        if function in self.links:
            link = self.links[function]
            place = Expression("member", "->" + link.path.split(".")[0], [primary(node.parts[1])], 0, 0)
            for more in link.path.split(".")[1:]:
                place = Expression("member", "." + more, [place], 0, 0)
            self.member(place)
            put(node, Expression("assign", "=", [place, node.parts[2]], 0, 0) if link.sets else place)
            self.count["links set" if link.sets else "links followed"] += 1
        elif function in self.variables:
            variable, sets = self.variables[function]
            place = Expression("member", "." + variable, [name(STATE)], 0, 0)
            put(node, Expression("assign", "=", [place, node.parts[1]], 0, 0) if sets else place)
            self.count["variables' links set" if sets else "variables' links followed"] += 1
        elif node.kind == "member" and node.value == "->value" and self.kinds.get(id(node)) in POINTED:
            inner = bare(node.parts[0])
            if inner.kind == "unary" and inner.value == "&":
                put(node, inner.parts[0])
            elif inner.kind == "binary" and inner.value in "+-":
                by = inner.parts[1] if inner.value == "+" else Expression("number", "-" + inner.parts[1].value, [], 0, 0)
                put(node, Expression("index", None, [primary(inner.parts[0]), by], 0, 0))
            else:
                put(node, Expression("unary", "*", [primary(inner)], 0, 0))
            self.count["values by their place"] += 1
        elif function == "AFTER" and self.kinds.get(id(node)):
            on = node.parts[2]
            value = number(on)
            put(node, Expression("binary", "-" if value is not None and value < 0 else "+", [
                node.parts[1], Expression("number", str(abs(value)), [], 0, 0) if value is not None else primary(on)
                if bare(on).kind in ("name", "call", "member", "index") or on.kind == "paren" else Expression("paren", None, [on], 0, 0)
            ], 0, 0))
            self.count["records after another"] += 1
        elif function and function.endswith("_NUMBER") and function[:-7].lower() in self.arrays:
            array = Expression("member", "." + self.arrays[function[:-7].lower()], [name(STATE)], 0, 0)
            # (the one after the last is where the array ends)
            end = copies.number_of(node.parts[1]) == self.many[function[:-7].lower()]
            put(node, Expression("binary", "+", [array, bare(node.parts[1])], 0, 0) if end else
                Expression("unary", "&", [Expression("index", None, [array, bare(node.parts[1])], 0, 0)], 0, 0))
            self.count["records by number"] += 1
        elif node.kind == "name" and node.value.startswith("NO_") and node.value[3:].lower() in self.records:
            node.value = "NULL"
            self.count["NULL"] += 1
        elif node.kind == "member" and node.value.startswith("->"):
            self.member(node)

    @staticmethod
    def member(node):
        """(&game.objects[n])->x is game.objects[n].x, (object + 1)->x is object[1].x"""
        inner = bare(node.parts[0])
        if inner.kind == "unary" and inner.value == "&":
            node.value = "." + node.value[2:]
            node.parts = [inner.parts[0]]
        elif inner.kind == "binary" and inner.value in "+-" and inner.parts[1].kind == "number":
            by = inner.parts[1] if inner.value == "+" else Expression("number", "-" + inner.parts[1].value, [], 0, 0)
            node.value = "." + node.value[2:]
            node.parts = [Expression("index", None, [primary(inner.parts[0]), by], 0, 0)]
        elif node.parts[0].kind not in ("name", "call", "member", "index", "paren"):
            node.parts = [primary(node.parts[0])]


class Lines:
    """ram.h's lines after the structures, changed"""

    def __init__(self, declarations, change):
        self.declarations, self.change = declarations, change

    def __call__(self):
        return self.change(self.declarations())


def rewritten(text, pairs, function, wrong):
    """A stretch may be said in several ways, one of which is there (None: or none), by the passes that go before. One that begins with
    a comment is the function's own: what the rule puts before it goes before whatever the function has, and where the names file
    has another text there is nothing to change"""
    for old, new, *many in way(pairs, text):
        if isinstance(old, str) and old.startswith("/* ") and old not in text:
            if not text.startswith("/* "):
                wrong.append(f"{function}: no comment before it\n{text}")
            elif new.endswith(old):
                text = new.removesuffix(old) + text
            continue
        ways = [old] if isinstance(old, str) else old
        there = next((one for one in ways if one and text.count(one) == (many[0] if many else 1)), None)
        if there:
            text = text.replace(there, new)
        elif None not in ways:
            wrong.append(f"{function}: {text.count(ways[0])} times in it: {ways[0]}\n{text}")
    return text


def pointed(text):
    """The pointers to a value by the value's own type"""
    return re.sub(rf"\bstruct ({'|'.join(POINTED)}) \*", lambda found: POINTED[found[1]] + " *", text)


def after_cells(said):
    """The rules where cells.py has been over the C: what native_after_cells.py says in place of them"""
    now = said["AFTER_CELLS"]
    fields = {struct: {path: what for path, what in table.items() if path not in now["CELLS"].get(struct, ())}
              for struct, table in said["FIELDS"].items()}
    for struct, table in now["FIELDS"].items():
        fields[struct].update(table)
    return {**said, "FIELDS": fields, "NUMBERS": now["NUMBERS"],
            "TEXTS": {**said["TEXTS"], **now["TEXTS"]},
            "NOT_LINKS": [name for name, (_, what, *_) in now["CELL_VARIABLES"].items() if what == "STATE_FLOOR_CELL"], "CELLS": now["CELLS"], "APART": now["APART"],
            "DROPPED": {struct: (*said["DROPPED"].get(struct, ()), *now["DROPPED"].get(struct, ())) for struct in said["DROPPED"]},
            "MORE": {**said["MORE"], **now["MORE"]},
            "EVERYWHERE": [*said["EVERYWHERE"], *now["EVERYWHERE"]], "ELSEWHERE": now["ELSEWHERE"], "FUNCTIONS": now["FUNCTIONS"] + said["FUNCTIONS"],
            "ACCESS": {**said["ACCESS"], **now["ACCESS"]}, "GONE": (*said["GONE"], *now["GONE"]),
            "AFTER_STATE": said["AFTER_STATE"].replace(now["NO_FUNCTION"], "")}


def tidy(texts, prototypes, parts, opened, said, report=print):
    """The program's C and prototypes ({entry: text}), changed; see plainer.py"""
    if any("FLOOR_CELL_AT(" in text for text in texts.values()):
        said = after_cells(said)
    said = {name: value for name, value in said.items() if name.isupper()}      # (the rules alone, which can be kept)
    before = "\n".join(opened.structure.declarations()).split("\n")
    if getattr(parts, "by_name", None):
        # (its links to the program's data, which are pointers from here on: ram.h has no functions of theirs)
        before += by_name.link_lines(parts.by_name["links"], set(re.findall(r"\w+", "\n".join(texts.values()))))
        parts.by_name = {**parts.by_name, "links": []}
    layouts = parts.layouts()
    records, arrays, renamed = {}, {}, {}
    leads = {}                                  # {(structure, path): what the link leads to}
    for _, _, params, body in FUNCTION.findall("\n".join(before)):
        read = re.fullmatch(r"\treturn ([A-Z_0-9]+)\((\w+)->([\w.]+)\);", body)
        put_ = re.fullmatch(r"\t(\w+)->([\w.]+) = ADDRESS\((\w+)\);", body)
        if read:
            leads[re.search(rf"struct (\w+) \*{read[2]}\b", params)[1], read[3]] = read[1].lower()
        elif put_:
            leads[re.search(rf"struct (\w+) \*{put_[1]}\b", params)[1], put_[2]] = \
                re.search(rf"struct (\w+) \*{put_[3]}\b", params)[1]
    leads.update({(re.search(rf"struct (\w+) \*{record}\b", params)[1], path): leads_to
                  for _, params, record, path, leads_to in data_links(before) if record != "ram" and leads_to})
    used = set(re.findall(r"(?:->|\.)(\w+(?:\.\w+)?)", "\n".join([*texts.values(), *before])))
    used |= {path.split(".")[0] for path in used}
    of_variables, variables_lead = variable_links(before)
    for name in said.get("NOT_LINKS", ()):
        variables_lead.pop(name)
    known = set(re.findall(r"\bram\.(\w+)", "\n".join([*texts.values(), *before]))) | set(variables_lead) | set(said.get("KEPT", ()))
    named = {(field.address, field.bits // 8) for name_, field in opened.structure.fields.items() if name_ in known}
    for struct, (array, many, first) in said["RECORDS"].items():
        fields = fields_of(layouts, struct)
        size = pointers.STRUCTS[struct]
        for field in fields:
            field.link = leads.get((struct, field.path))
        # (a kind of object has the names of the one it is a case of: those the C calls it by, here or by a variable's name)
        fields = [field for field in fields if field.path in used or struct in said.get("ELSEWHERE", ()) or not field.view and
                  any((first + size * index + field.place, field.size) in named for index in range(many))]
        for table in (said.get("ARRAYS", {}), said.get("FIELDS", {})):
            for path, (kind, place, *more) in table.get(struct, {}).items():
                view, _, own = path.rpartition(".")
                many, names = more or (0, {})
                if place is None:            # (the one that is there, of another type)
                    place = next(field.place for field in fields if field.path == path)
                missing = [one for one in names if one not in {field.path for field in fields}]
                if missing:
                    raise NativeError(f"native: {path}: no such fields: " + ", ".join(missing))
                fields = [field for field in fields if field.path not in names and field.path != path]
                field = Field(view or None, own, kind, 2 if kind.startswith("struct") else int(re.search(r"\d+", kind)[0]) // 8, many, place)
                field.link = kind[7:] if kind.startswith("struct ") else None
                field.apart = path in said.get("OVER", {}).get(struct, ())
                fields.append(field)
                renamed.update({one: f"{path}[{index}]" for one, index in names.items()})
        for path, (link, place) in said.get("LOW_BYTES", {}).get(struct, {}).items():
            view, _, own = path.rpartition(".")
            field = Field(view or None, own, link, 1, 0, place)
            field.link, field.low = link, True
            fields.append(field)
        for path, (place, what, row) in said.get("CELLS", {}).get(struct, {}).items():
            view, _, own = path.rpartition(".")
            fields = [field for field in fields if field.path != path]
            field = Field(view or None, own, "uint8_t", 1, 0, place)
            field.cell, field.apart = (what, row), path in said.get("APART", {}).get(struct, ())
            fields.append(field)
        dropped = said.get("DROPPED", {}).get(struct, ())
        fields = sorted((field for field in fields if field.path not in dropped), key=lambda field: (field.view or "", field.place))
        records[struct] = Record(struct, fields, pointers.STRUCTS[struct], said.get("PARTS", {}).get(struct), said.get("PLAIN", {}).get(struct, ()),
                                 said.get("EITHER", {}).get(struct, ()))
        arrays[struct] = array
    numbered = dict(arrays), {struct: many for struct, (_, many, _) in said["RECORDS"].items()}
    for struct, (array, many) in said.get("NUMBERED", {}).items():
        numbered[0][struct], numbered[1][struct] = array, many
    links = accesses(before, records)
    variables = Variables(opened.structure.fields, records, said["RECORDS"], variables_lead, known, said)
    own = [found[1] + ";" for found in (re.search(r"^static ([a-z][^\n;]*\))$", text, re.M) for text in texts.values()) if found]
    facts = loops.Facts([*prototypes, *own], parts, opened)
    done, count, changed = dict(texts), Counter(), 0
    prototypes = list(prototypes)
    where = {re.search(r"(\w+)\(", one)[1]: index for index, one in enumerate(prototypes) if re.match(r"\w[^;{]*\(", one)}
    rules, last, wrong = dict(said.get("TEXTS", {})), dict(said.get("LAST", {})), []
    marks = re.compile(r"\b(?:AFTER|value|" + "|".join([*links, *of_variables, *(f"{one.upper()}_NUMBER|NO_{one.upper()}" for one in numbered[0])]) + r")\b")
    lost, notes = {}, Notes()
    for key, text in texts.items():
        unit = None
        if marks.search(text):
            plain = notes.aside(text)
            unit = Unit(plain)
            if not written_back(unit, plain):
                raise NativeError(f"native: {unit.name} is not written back as it was")
            Writer(unit, facts, records, links, *numbered, count, of_variables).run()
            done[key] = notes.back(unit.text())
        for old, new in renamed.items():
            done[key] = re.sub(rf"(->|\.){re.escape(old)}\b", lambda found, new=new: found[1] + new, done[key])
        for old, new in said.get("EVERYWHERE", ()):
            done[key], many = re.subn(old, new, done[key])
            count["said everywhere"] += many
        done[key] = pointed(done[key])
        title = name_of(done[key])
        if title in rules:
            done[key] = rewritten(done[key], rules.pop(title), title, wrong)
        lost[title] = set()
        done[key] = variables.written(done[key], STATE, lost[title])
        if title in last:
            done[key] = rewritten(done[key], last.pop(title), title, wrong)
        head = re.search(rf"^(?!static )(\w[^\n;]*\b{title}\([^\n;]*\))$", done[key], re.M)
        if head and title in where:                # (its parameters may be others now)
            prototypes[where[title]] = head[1] + ";"
        changed += done[key] != text
    wrong += [f"TEXTS for no function: {title}" for title in [*rules, *last]]
    left = {title: names for title, names in lost.items() if names}
    left_places = re.compile(r"\b(?:ADDRESS|AFTER|ELEMENT|ACROSS16|" + "|".join(one.upper() for one in [*records, *POINTED, *said.get("GONE", ())]) + r")\(")
    for key, text in done.items():
        found = sorted({one[0][:-1] for one in left_places.finditer(text)})
        if found or left.get(name_of(text)):
            wrong.append(f"{name_of(text)}: by places: {', '.join([*found, *sorted(left.get(name_of(text), ()))])}\n{text}")
    if wrong:
        raise NativeError("native: " + "\n@@ ".join(wrong))
    of_rules = [said.get("FIRST", ""), said.get("AFTER_STATE", ""), said.get("FUNCTIONS", ""), *said["ACCESS"].values()]
    unsaid = variables.keep("\n".join([*done.values(), *of_rules]))
    by_their_names(Functions(done, prototypes, parts), variables, records, said)
    gone = said.get("GONE", ())
    for struct in gone:
        if any(re.search(rf"\bstruct {struct}\b|\b{struct.upper()}\(", text) for text in done.values()):
            raise NativeError(f"native: something has a struct {struct}")
    parts.layouts = Layouts(parts.layouts, records, gone, said.get("ELSEWHERE", ()))
    parts.native = records, said["RECORDS"], variables, said.get("BESIDE", ())
    parts.numbers = [line for line in parts.numbers if not re.match(rf"#define (?:{'|'.join(said.get('NUMBERS_GONE', ['$']))})\b", line)]
    parts.numbers = [re.sub(r"\bELEMENT\(ram\.(\w+), (\w+\(\(\w+\), \(\w+\)\))\)", rf"{STATE}.\1[\2]", line) for line in parts.numbers]
    parts.numbers += said.get("NUMBERS", ())
    header = Header(records, said, links, of_variables, variables)
    opened.structure.declarations = Lines(opened.structure.declarations, header)
    opened.structure.checks = Lines(opened.structure.checks, header)
    report(f"native: {dict(count)}; {changed} functions; {len(unsaid)} names nothing uses")
    return done, prototypes


# ---- what the original clears by blocks: each field by its name ----

class Functions:
    """The program's functions, to add some"""

    def __init__(self, texts, prototypes, parts):
        self.texts, self.prototypes, self.parts = texts, prototypes, parts
        self.entries = {name_of(text): key for key, text in texts.items()}

    def add(self, name, text, near):
        """A function 'name' before 'near', in its file and among its prototypes"""
        at = entry = self.entries[near]
        while entry in self.texts:
            entry -= 1
        self.texts[entry], self.entries[name] = text, entry
        self.parts.files = [(path, description, [one for other in entries for one in ((entry, other) if other == at else (other,))])
                            for path, description, entries in self.parts.files]
        where = next(index for index, line in enumerate(self.prototypes) if re.match(rf"[a-z][^;(]*\b{near}\(", line))
        self.prototypes.insert(where, re.search(rf"^(\w[^\n;]*\b{name}\([^\n;]*\))$", text, re.M)[1] + ";")


def comment_of(text):
    lines = textwrap.wrap(text, 100, initial_indent="/* ", subsequent_indent="   ")
    return "\n".join(lines) + " */\n"


def by_their_names(functions, variables, records, said):
    """The C with a call where it clears a stretch of the state or of a record; the functions called, which say each field"""
    groups, clears, calls = said.get("GROUPS", {}), said.get("CLEARS", {}), {}
    for name, comment, near, *inner in clears.values():
        first, end, _ = next(groups[group] for group, one in clears.items() if one[0] == name)
        lines = variables.zeros(STATE, first, groups[inner[0]][0] if inner else end) + ([f"\t{clears[inner[0]][0]}();"] if inner else [])
        functions.add(name, f"{comment_of(comment)}void {name}(void)\n{{\n" + "\n".join(lines) + "\n}\n", near)
    for name, struct, first, comment, near, *rest in said.get("FORGETS", ()):
        plain = records[struct].in_order()
        at = next(index for index, field in enumerate(plain) if field.name == first)
        own = struct.split("_")[-1]
        if rest:
            last, below = rest
            end = next(index for index, field in enumerate(plain) if field.name == below)
            body = f"\t{last}({own});\n" + "\n".join(f"\t{own}->{field.name} = {'NULL' if field.link else 0};" for field in plain[at:end])
        else:
            body = (f"\tconst struct {struct} was = *{own};\n\n\tmemset({own}, 0, sizeof(*{own}));\n"
                    + "\n".join(f"\t{own}->{field.name} = was.{field.name};" for field in plain[:at]))
        functions.add(name, f"{comment_of(comment)}void {name}(struct {struct} *{own})\n{{\n{body}\n}}\n", near)
        calls[first] = name
    left = []

    def stretch(found):
        group = variables.cleared.get((found[1], found[2]))
        if group not in clears:
            left.append(found[0])
            return found[0]
        return f"{clears[group][0]}();"

    def of_record(found):
        if found[2] not in calls:
            left.append(found[0])
            return found[0]
        return f"{calls[found[2]]}({found[1]});"
    for key, text in functions.texts.items():
        text = re.sub(rf"\bCLEAR_FIELDS\(&{STATE}, (\w+), (\w+)\);", stretch, text)
        functions.texts[key] = re.sub(r"\bCLEAR_FROM\((\w+), (\w+)\);", of_record, text)
    if left:
        raise NativeError("native: no CLEARS nor FORGETS for " + ", ".join(left))


class Header:
    """What ram.h says of the state after the structures"""

    def __init__(self, records, said, links, of_variables, variables):
        self.records, self.said, self.links, self.of_variables, self.variables = records, said, links, of_variables, variables

    def __call__(self, lines):
        text = "\n".join(lines)
        if text.startswith("WORK_RAM_PLACE("):
            return []
        gone = {*self.said.get("GONE", ())}
        found = re.search(r"^/\* the game's variables and its objects, in the order of their places.*?^#define ram [^\n]*\n", text, re.S | re.M)
        text = text[:found.start()] + text[found.end():]
        access = dict(self.said["ACCESS"])

        def function(one):
            if one[2] in access:
                return access.pop(one[2]).rstrip("\n") or GONE
            if one[2] in self.links or one[2] in self.of_variables or set(re.findall(r"struct (\w+)", one[3])) & gone:
                return GONE
            return one[0]
        text = FUNCTION.sub(function, text)
        text = re.sub(rf"(?:^/\*(?:(?!\*/).)*\*/\n)?{GONE}", "", text, flags=re.S | re.M)       # (with what is said of it)
        text = re.sub(r"^/\* ---- links: (?:(?!\*/).)*\*/\n", "", text, flags=re.S | re.M)       # (links.py's: they are pointers)
        for struct in [*self.records, *self.said.get("NUMBERED", ())]:
            text = re.sub(rf"^#define {struct.upper()}_NUMBER\(n\) .*\n", "", text, flags=re.M)
            text = re.sub(rf"^#define NO_{struct.upper()} .*\n", "", text, flags=re.M)
        wrong = [f"ACCESS for no function: {one}" for one in access]
        text = rewritten(text, self.said.get("LINES", ()), "ram.h", wrong)
        self.missing = set()
        text = pointed(self.variables.written(text, STATE, self.missing))
        left = re.compile(r"\b(?:ADDRESS|ram|" + "|".join(one.upper() for one in [*self.records, *POINTED, *gone]) + r")\b")
        wrong += [f"ram.h: by places: {one[0]}" for one in FUNCTION.finditer(text) if left.search(one[0])]
        wrong += [f"ram.h: by places: {line}" for line in text.split("\n") if line.startswith("#define") and left.search(line)]
        if wrong:
            raise NativeError("native: " + "\n".join(wrong)[:9000])
        state = ["", "/* The game's state, in the order the original has it in. What the original has at",
                 "   one place by turns, now one thing and now another, is a union if the two are of a kind and variables apart if not */", f"struct {STATE}", "{", *self.variables.lines(), "};", "",
                 f"extern struct {STATE} {STATE};", ""]
        at = text.index("/* Which one of theirs a record is")
        text = text[:at] + self.said.get("FIRST", "") + "\n".join(state).lstrip("\n") + "\n" + self.said.get("AFTER_STATE", "") + text[at:]
        text = text.rstrip("\n") + "\n\n" + pointed(self.said.get("FUNCTIONS", ""))
        return re.sub(r"\n{3,}", "\n\n", text).split("\n")


def table(records, said, variables, beside=()):
    """state_places.c's lines: the state, and where the original has each thing of it (game/projection.h)"""
    lines = [f"struct {STATE} {STATE};", *beside, f"void *const state_game = &{STATE};", f"const size_t state_game_size = sizeof({STATE});", "",
             "static const struct state_place k_variables[] =", "{"]
    for name_, place, what, count in variables.rows(records):
        lines.append(f"\t{{ offsetof(struct {STATE}, {name_}), 0x{place:04X}, {what}, {count} }},")
    lines += ["};", ""]
    digits, nobody = variables.said.get("DIGITS", ()), variables.said.get("NOBODY", ())
    for struct, (array, many, first) in said.items():
        lines += [f"static const struct state_place k_{array}[] =", "{"]
        for path, place, kind, count, row in records[struct].places():
            what = {"byte": "STATE_BYTE", "word": "STATE_WORD"}.get(kind) or (
                kind if kind.startswith("STATE_") else "STATE_DATA_LINK" if to_data(kind) else "STATE_LINK")
            what = {"STATE_BYTE": "STATE_DIGITS", "STATE_WORD": "STATE_DIGITS_WORD"}[what] if f"{struct}.{path}" in digits else what
            what = variables.said.get("PROJECTED", {}).get(f"{struct}.{path}", what)
            of_row = f", offsetof(struct {struct}, {row})" if row else ""
            lines.append(f"\t{{ offsetof(struct {struct}, {path}), 0x{place:02X}, {what}, {count}{of_row} }},")
        lines += ["};", ""]
    for name_, struct, _, wanted in nobody:
        lines += [f"static const struct state_place k_{name_}[] =", "{"]
        for field in sorted((field for field in records[struct].fields if field.path in wanted), key=lambda one: one.place):
            lines.append(f"\t{{ offsetof(struct {struct}, {field.path}), 0x{field.place:02X}, {({1: 'STATE_BYTE', 2: 'STATE_WORD'})[field.size]}, 1 }},")
        if len(lines) - lines.index(f"static const struct state_place k_{name_}[] =") - 2 != len(wanted):
            raise NativeError(f"native: NOBODY: not all of its fields are {struct}'s")
        lines += ["};", ""]
    lines += ["const struct state_records state_records[] =", "{",
              f"\t{{ 0, sizeof(struct {STATE}), 1, 0, 0, k_variables, sizeof(k_variables) / sizeof(k_variables[0]) }},"]
    for struct, (array, many, first) in said.items():
        lines.append(f"\t{{ offsetof(struct {STATE}, {array}), sizeof(struct {struct}), {many}, 0x{first:04X}, 0x{records[struct].size:02X}, "
                     f"k_{array}, sizeof(k_{array}) / sizeof(k_{array}[0]) }},")
    for name_, struct, _, _ in nobody:
        lines.append(f"\t{{ offsetof(struct {STATE}, {name_}), sizeof(struct {struct}), 1, 0, 0x{records[struct].size:02X}, k_{name_}, "
                     f"sizeof(k_{name_}) / sizeof(k_{name_}[0]) }},")
    return lines + ["};", "", f"const size_t state_records_count = {len(said) + 1 + len(nobody)};"]
