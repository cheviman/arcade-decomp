# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        indexes.py
Description: a table by the number of its entry, not by a number doubled, cut or signed for the original's addressing
Version:     0.1.0
Created:     30-12-2026
Modified:    30-12-2026
Author:      Sebastian Toyos

A processor reaches an entry of a table by its distance in bytes, in a register of 8 bits with its sign, and the C keeps
that: "speeds[(int8_t)(number << 1) / 2]". It is speeds[number] where 'number' cannot be so big that the byte goes round.

  Ranges      what every variable, parameter, result and field of the game's memory can hold, worked out for the whole
              program at once: an interval, from what is assigned to it anywhere, what the C has tested before (a loop's
              count, "if (n < 4u)"), and what the game's rules say of what only its data can tell ("holds", "in").
              It starts with nothing and adds what each function puts, until nothing more comes.
  Doubled     a variable that keeps the number already doubled, "offset = number << 1": it keeps the number.
  Linear      an index as a sum of values times a number: "((n - 6u) << 2) + n" is n * 5 - 24. A cast, a shift and a
              division are out of it where the interval of the sum shows that they change nothing.
  Indexes     what Linear says, written in the C: the indexes, the addresses that add an entry's distance to its list,
              and the switches on a number doubled.

The rules (plain_rules/indexes.py):
  HOLDS  {"ram.rank": (least, most, why)}: what a variable of the memory holds, wherever it is read; for a field of a
         record, by the structure's name: "object.parameter"
  IN     {function: {"object->parameter": (least, most, why)}}: the same of an expression in one function
         (either may end in a flag, a high bit that may be on besides the number: (0, 5, why, 0x80))
  TABLES {table: (type of its elements, why)}: a table the C reads by TABLE8 or TABLE16 whose elements are that wide
A rule that says what an assignment of a constant denies, or that nothing reads, stops.
"""
import bisect
import heapq
import re
from collections import Counter, defaultdict

from . import c_text, copies
from .c_text import Expression
from .copies import bare, number_of, said
from .leftovers import Unit, reaching

WIDTHS = {"uint8_t": (0, 0xFF), "int8_t": (-0x80, 0x7F), "uint16_t": (0, 0xFFFF), "int16_t": (-0x8000, 0x7FFF),
          "uint32_t": (0, 0xFFFFFFFF), "int32_t": (-0x80000000, 0x7FFFFFFF), "bool": (0, 1)}
WORD = 1 << 32
ANY = (-WORD, WORD)                            # what is not known at all
ENDS = sorted({0, *((1 << n) - 1 for n in range(17)), *(-(1 << n) for n in range(16)), -WORD, WORD - 1, WORD, 0x7FFFFFFF,
        -0x80000000})
PATIENCE = 8                                   # how many times an interval may grow before it goes to the next step
OWN = {"object"}                               # the records with a memory of their own, that nothing reaches by another name
KEEPS = {"ADDRESS", "AFTER", "ELEMENT", "ACROSS16"}


class IndexError_(Exception):
    pass


def join(one, other):
    if one is None or other is None:
        return one or other
    return min(one[0], other[0]), max(one[1], other[1])


def meet(one, other):
    """What is in both; the first where nothing is (a way through that is never taken)"""
    low, high = max(one[0], other[0]), min(one[1], other[1])
    return (low, high) if low <= high else one


def widened(old, new, steps):
    """An interval that keeps growing, to the next of 'steps' (sorted: what the program compares with, and the types' ends)"""
    low, high = new
    if low < old[0]:
        low = steps[bisect.bisect_right(steps, low) - 1]
    if high > old[1]:
        high = steps[bisect.bisect_left(steps, high)]
    return low, high


def inside(one, other):
    return other[0] <= one[0] and one[1] <= other[1]


# ---- the program's structures ----

class Layout:
    """The fields of the structures the C declares: 'fields' {structure: {path: (offset, size, type)}}, 'path' as the C says it
    ("goon.wait", with nothing for what has no name)"""

    LINE = re.compile(r"\s*(?:const )?(struct \w+|\w+) (\*?)(\w+)(?:\[(\w+)\])?;")

    def __init__(self, declarations):
        # (each one is there once for each order of bytes, or, with no #if, in a little-endian computer's: the last field first)
        self.fields, self.arrays, self.sizes = {}, {}, {}
        lines = [re.sub(r"/\*.*?\*/", "", line) for line in declarations.split("\n")]
        at = 0
        while at < len(lines):
            found = re.fullmatch(r"struct (\w+)\s*", lines[at])
            if found is None or lines[at + 1].strip() != "{":
                at += 1
                continue
            end = next(one for one in range(at, len(lines)) if lines[one].startswith("}"))
            body, backwards = lines[at + 2:end], True
            if body and body[0].startswith("#if"):
                body, backwards = body[1:next(one for one, line in enumerate(body) if line.startswith("#else"))], False
            self.name, self.fields[found[1]], self.arrays[found[1]] = found[1], {}, {}
            tree, _ = self.tree(body, 0)
            self.sizes["struct " + found[1]] = self.placed(tree, False, backwards, 0, "")
            at = end

    def tree(self, lines, at):
        some = []
        while at < len(lines):
            line = lines[at].strip()
            if line.startswith("}"):
                return some, at
            if line in ("struct", "union"):
                inner, end = self.tree(lines, at + 2)
                some.append((line, lines[end].strip(" \t};"), inner))
                at = end
            elif self.LINE.match(line):
                kind, star, name, many = self.LINE.match(line).groups()
                some.append(("field", name, (kind + star, int(many, 0) if many else None)))
            at += 1
        return some, at

    def size(self, one):
        kind, _, what = one
        if kind == "field":
            size = 1 if what[0] == "bool" else self.sizes[what[0]] if what[0] in self.sizes else int(re.search(r"\d+", what[0])[0]) // 8
            return size * (what[1] or 1)
        return (max if kind == "union" else sum)(self.size(inner) for inner in what)

    def placed(self, some, union, backwards, offset, path):
        start = offset
        for one in reversed(some) if backwards else some:
            kind, name, what = one
            size = self.size(one)
            if kind == "field":
                if what[1] is not None:
                    self.arrays[self.name][path + name] = what
                self.fields[self.name][path + name] = offset, size, what[0]
            else:
                self.placed(what, kind == "union", backwards, offset, path + name + "." if name else path)
            offset = start if union else offset + size
        return offset - start


# ---- what the program's values can be ----

class Look(copies.Changes):
    """The way through a function and its plain variables, wherever they are declared"""

    def look(self):
        self.variables = {name: copies.Variable(name, kind, True) for kind, stars, name, _, _ in self.function.params
                          if not stars and kind in WIDTHS}
        for statement in self.function.body:
            for name, stars, _ in statement.names if statement.kind == "declare" else ():
                if not stars and statement.type in WIDTHS:
                    self.variables[name] = copies.Variable(name, statement.type, False)
        self.way = copies.Way(self.function, self.variables)


class One:
    """A function: its tree, its way through, and what is at each of its steps"""

    def __init__(self, entry, unit, results):
        self.entry, self.unit, self.name = entry, unit, unit.name
        function = unit.function
        self.types = {name: (kind, stars) for kind, stars, name, *_ in function.params}
        for statement in unit.statements():
            if statement.kind == "declare":
                self.types.update({name: (statement.type, stars) for name, stars, _ in statement.names})
        self.params = [(name, kind, stars) for kind, stars, name, *_ in function.params]
        self.type = None if function.stars else function.type
        self.states = {}                       # a step's number -> {variable or field: interval} before it
        self.where = {}                        # id of a statement -> its steps
        try:
            look = Look(function)
            look.look()
            self.way, self.variables = look.way, look.variables
            for atom in self.way.atoms:
                if atom.statement is not None:
                    self.where.setdefault(id(atom.statement), []).append(atom)
        except copies.Unreadable:
            self.way, self.variables = None, {}
        self.reads = set()                     # what of the whole program it reads
        self.calls = {part.parts[0].value for statement in unit.statements() for node in statement.expressions
                      for part in node.walk() if part.kind == "call" and part.parts[0].kind == "name"}


class Ranges:
    def __init__(self, units, prototypes, declarations, tables, holds, within, macros):
        self.units, self.tables, self.holds, self.within, self.macros = units, tables, holds, within, macros
        self.used = set()                      # the rules something has read
        self.layout = Layout(declarations)
        self.fields = self.layout.fields
        self.over = {}                         # a field -> the others that have some of its bytes
        self.functions = {one.name: one for one in units.values()}
        self.held = {}                         # ("field", ...), ("param", function, place), ("result", function) -> interval
        self.grown = Counter()
        self.readers = defaultdict(set)
        self.now = None
        self.doing = {}                        # id of an expression -> (itself, its calls, what it assigns)
        self.touched = set()
        called = set().union(*(one.calls for one in self.functions.values()))
        for name, one in self.functions.items():
            if name not in called:             # (called by no function here: whatever its type holds)
                for place, (_, kind, stars) in enumerate(one.params):
                    if not stars and kind in WIDTHS:
                        self.held["param", name, place] = WIDTHS[kind]

    # -- what of the program there is to know --

    def demand(self, wanted):
        """From the expressions 'wanted' [(function, expression)]: the variables (self.asked, by function) and the places of
        the memory, parameters and results (self.wanted) their values come from"""
        self.loose, wrote = set(), set()
        writes, tests, given, returned = defaultdict(list), defaultdict(list), defaultdict(list), defaultdict(list)
        for one in self.functions.values():
            self.now = one
            for statement in one.unit.statements():
                nodes = list(statement.expressions)
                if statement.kind == "for" and statement.other:
                    nodes += statement.other[0].expressions
                if statement.kind == "declare":
                    for name, _, value in statement.names:
                        if value is not None:
                            writes[one.name, name].append((one, value))
                if statement.kind == "return" and nodes:
                    returned[one.name].append((one, nodes[0]))
                # (a place given to be filled with zeros: the memory starts so)
                filled = {id(inner): max([0, *(number_of(one) or 0 for one in part.parts[1:])]) for node in nodes
                          for part in node.walk() if part.kind == "call" for inner in part.walk()}
                cleared = {id(inner) for node in nodes for part in node.walk() if part.kind == "call" and len(part.parts) == 4
                           and number_of(part.parts[2]) == 0 for inner in part.parts[1].walk()}
                for part in (part for node in nodes for part in node.walk()):
                    if part.kind == "assign":
                        target = bare(part.parts[0])
                        key = (one.name, target.value) if target.kind == "name" else self.place(target)
                        if key is not None:
                            writes[key].append((one, part.parts[1]))
                            if key[0] == "field":
                                wrote.add(key[1])
                                if number_of(part.parts[1]) != 0:
                                    self.loose.update(self.others(key[1]))
                        elif target.kind == "call" or target.kind == "member":
                            self.across(target, part)
                    elif part.kind in ("postfix", "unary") and part.value in ("++", "--"):
                        key = self.place(part.parts[0])
                        if key is not None:
                            wrote.add(key[1])
                            self.loose.update(self.others(key[1]))
                    elif part.kind == "unary" and part.value == "&" and part.parts[0].kind == "member":
                        key = self.place(part.parts[0])
                        if key is not None and id(part) not in cleared:
                            self.loose.add(key[1])
                            self.loose.update(self.after(key[1], filled.get(id(part), 0)))
                    elif part.kind == "binary" and part.value in ("==", "!=", "<", ">", "<=", ">="):
                        for side, other in (part.parts, part.parts[::-1]):
                            side = bare(side)
                            side = bare(side.parts[0]) if side.kind == "cast" else side
                            if side.kind in ("name", "member"):
                                tests[one.name, said(side)].append((one, other))
                    elif part.kind == "call" and part.parts[0].kind == "name" and part.parts[0].value in self.functions:
                        for place, argument in enumerate(part.parts[1:]):
                            given["param", part.parts[0].value, place].append((one, argument))
        numbers = {number_of(other) for some in tests.values() for _, other in some if number_of(other) is not None}
        self.steps = sorted({*ENDS, *numbers, *(one - 1 for one in numbers), *(one + 1 for one in numbers)})
        # (a record kept in a block of the memory's variables is written by the block's name too)
        self.loose |= {f"{struct}.{path}" for struct, some in self.fields.items() if struct not in (*OWN, "work_ram") for path in some}
        # (a field nothing here writes by its name: whatever its type holds)
        self.loose |= {f"{'ram' if struct == 'work_ram' else struct}.{path}" for struct, some in self.fields.items()
                       for path in some} - wrote
        self.wanted, self.asked, self.active = set(), defaultdict(set), set()
        pending = list(wanted)
        while pending:
            one, node = pending.pop()
            self.now = one
            self.active.add(one.name)
            for part in node.walk():
                if part.kind == "name" and part.value in one.types and part.value not in self.asked[one.name]:
                    self.asked[one.name].add(part.value)
                    pending += writes[one.name, part.value] + tests[one.name, part.value]
                    for place, (name, _, stars) in enumerate(one.params):
                        if name == part.value and not stars:
                            self.wanted.add(("param", one.name, place))
                            pending += given["param", one.name, place]
                elif part.kind == "member":
                    pending += tests[one.name, said(part)]
                    tests[one.name, said(part)] = []
                    key = self.place(part)
                    if key[0] == "field" and key not in self.wanted and key[1] not in self.holds and key[1] not in self.loose:
                        self.wanted.add(key)
                        pending += writes[key]
                elif part.kind == "call" and part.parts[0].kind == "name" and part.parts[0].value in self.functions \
                        and ("result", part.parts[0].value) not in self.wanted:
                    self.wanted.add(("result", part.parts[0].value))
                    pending += returned[part.parts[0].value]
        # (the fields a test or an assignment makes known in a function)
        self.last_names = {key[1].split(".")[-1] for key in self.wanted if key[0] == "field"} \
            | {name.split(".")[-1] for name in self.holds}

    def after(self, key, size):
        """The fields that begin in the 'size' bytes from a field on: what a copy of as many writes"""
        (struct, _, path), here = key.partition("."), self.field(key)
        return [] if here is None else [
            f"{struct}.{name}" for name, (offset, _, _) in self.fields["work_ram" if struct == "ram" else struct].items()
            if here[0] <= offset < here[0] + size]

    def across(self, target, part):
        """A write of a field's neighbours, ACROSS16(ram.camera_x, 1): what it reaches may hold anything"""
        for inner in target.walk():
            key = self.place(inner) if inner.kind == "member" else None
            here = self.field(key[1]) if key is not None else None
            if here is not None and number_of(part.parts[1]) != 0:
                struct = key[1].partition(".")[0]
                self.loose |= {f"{struct}.{name}" for name, (offset, size, _) in
                               self.fields["work_ram" if struct == "ram" else struct].items()
                               if offset < here[0] + here[1] + 2 and here[0] - 2 < offset + size}

    # -- the whole program --

    def run(self):
        pending = sorted(self.active)
        waiting = set(pending)
        turns = 0
        while pending:
            name = pending.pop(0)
            waiting.discard(name)
            turns += 1
            if turns > 400000:
                raise IndexError_("the ranges do not settle")
            self.touched = set()
            self.function(self.functions[name])
            for key in self.touched:
                for reader in sorted(self.readers[key]):
                    if reader not in waiting and reader in self.active:
                        waiting.add(reader)
                        pending.append(reader)
        return turns

    def put(self, key, value):
        if value is None or key not in self.wanted:
            return
        old = self.held.get(key)
        new = join(old, value)
        if new != old:
            self.grown[key] += 1
            if self.grown[key] > PATIENCE:
                new = widened(old, new, self.steps if self.grown[key] < 3 * PATIENCE else ENDS)
            self.held[key] = new
            self.touched.add(key)

    def get(self, key):
        self.readers[key].add(self.now.name)
        return self.held.get(key)

    # -- types and places --

    def field(self, key):
        """(offset, size, type) of a field ("ram.rank", "object.goon.wait"); None for one no structure here has"""
        struct, _, path = key.partition(".")
        return self.fields.get("work_ram" if struct == "ram" else struct, {}).get(path)

    def others(self, key):
        """The fields that have some of the bytes of one: of the memory all, of a record those of its own part and those all
        its parts have (a record is of one kind at a time, and is cleared before it is of another)"""
        found = self.over.get(key)
        if found is None:
            struct, _, path = key.partition(".")
            here, part = self.field(key), path.rpartition(".")[0]
            some = self.fields.get("work_ram" if struct == "ram" else struct, {})
            found = self.over[key] = [] if here is None else [
                f"{struct}.{name}" for name, (offset, size, _) in some.items()
                if name != path and offset < here[0] + here[1] and here[0] < offset + size
                and (struct == "ram" or not part or name.rpartition(".")[0] in ("", part))]
        return found

    def base(self, node):
        """The structure a pointer's expression points at, or None"""
        node = bare(node)
        if node.kind == "name":
            kind, _ = self.now.types.get(node.value, (None, 0))
            return kind
        if node.kind == "cast":
            return node.value.rstrip("* ")
        if node.kind == "unary" and node.value in ("&", "*"):
            return self.base(node.parts[0])
        if node.kind == "index":
            return self.base(node.parts[0])
        if node.kind == "binary":
            return self.base(node.parts[0])
        if node.kind == "call" and node.parts[0].kind == "name":
            name = node.parts[0].value
            if name in KEEPS or name == "AFTER":
                return self.base(node.parts[1])
            if name in ("DATA_LIST", "DATA_AT"):
                return "const " + said(node.parts[1])
            return self.macros.get(name)
        return None

    def place(self, node):
        """The key of a field of the memory: ("field", "ram.rank") or ("field", "object.goon.wait"); None for what is none"""
        node, tail = bare(node), []
        while node.kind == "member":
            tail.append(node.value.lstrip("->."))
            node = bare(node.parts[0])
        if not tail:
            return None
        if node.kind == "name" and node.value not in self.now.types:
            return "field", ".".join([node.value, *reversed(tail)])
        kind = self.base(node)
        if kind is None:
            return "field", ".".join(["?", *reversed(tail)])
        kind = kind.replace("struct ", "")
        return ("data" if kind.startswith("const ") else "field"), ".".join([kind.replace("const ", ""), *reversed(tail)])

    def type_of(self, node):
        """The type of a value of the memory, of the data or of a variable; None where it is not known"""
        node = bare(node)
        if node.kind == "name":
            kind, stars = self.now.types.get(node.value, (None, 0))
            return kind if not stars and kind in WIDTHS else None
        if node.kind == "member":
            key = self.place(node)
            found = self.field(key[1])
            return found[2] if found is not None and found[2] in WIDTHS else None
        if node.kind == "index":
            table = bare(node.parts[0])
            if table.kind == "name":
                kind, stars = self.now.types.get(table.value, (None, 0))
                if stars == 1:
                    kind = kind.replace("const ", "")
                    return kind if kind in WIDTHS else None
                kind = self.tables.get(table.value)
                return kind if kind in WIDTHS else None
            return None
        if node.kind == "unary" and node.value == "*":
            inner = bare(node.parts[0])
            if inner.kind == "name":
                kind, stars = self.now.types.get(inner.value, (None, 0))
                kind = (kind or "").replace("const ", "")
                return kind if stars == 1 and kind in WIDTHS else None
            return None
        if node.kind == "cast":
            return node.value if node.value in WIDTHS else None
        if node.kind == "call" and node.parts[0].kind == "name":
            one = self.functions.get(node.parts[0].value)
            return one.type if one is not None and one.type in WIDTHS else \
                "uint32_t" if node.parts[0].value in ("ADDRESS", "data_word", "TABLE8", "TABLE16") else None
        return None

    def unsigned(self, node):
        """True where an expression is worked out as 32 bits with no sign; None where that is not known"""
        node = bare(node)
        if node.kind == "number":
            return node.value[-1] in "uU"
        if node.kind == "binary":
            if node.value in ("<<", ">>"):
                return self.unsigned(node.parts[0])
            if node.value in ("==", "!=", "<", ">", "<=", ">=", "&&", "||"):
                return False
            sides = [self.unsigned(part) for part in node.parts]
            return True if True in sides else None if None in sides else False
        if node.kind == "unary" and node.value in ("-", "~", "+"):
            return self.unsigned(node.parts[0])
        if node.kind == "unary" and node.value == "!":
            return False
        if node.kind == "ternary":
            sides = [self.unsigned(part) for part in node.parts[1:]]
            return True if True in sides else None if None in sides else False
        if node.kind == "name" and node.value not in self.now.types:
            return True if node.value.isupper() else None
        kind = self.type_of(node)
        return None if kind is None else kind == "uint32_t"

    # -- a value --

    def rule(self, node, text):
        """What the rules say of an expression here"""
        found = self.within.get(self.now.name, {}).get(text)
        if found is not None:
            self.used.add((self.now.name, text))
            return found
        key = self.place(node) if node.kind == "member" else None
        if key is not None and key[1] in self.holds:
            self.used.add(key[1])
            return self.holds[key[1]]
        return None

    def flagged(self, node, state):
        """(least, most, flag) of an expression that the rules say may have a flag beside its number, where it may here"""
        node = bare(node)
        if node.kind not in ("name", "member"):
            return None
        known = self.rule(node, said(node))
        value = self.value(node, state)
        return None if known is None or len(known) < 4 or value is None or value[1] < known[3] else (known[0], known[1], known[3])

    def value(self, node, state):
        """The interval of an expression; None where nothing gets there yet"""
        node = bare(node)
        kind = node.kind
        if kind == "number":
            value = number_of(node)
            return value, value
        if kind in ("name", "member", "index") or kind == "unary" and node.value == "*":
            text = said(node)
            type_ = self.type_of(node)
            whole = WIDTHS.get(type_, ANY)
            known = self.rule(node, text)
            if known is not None:
                whole = meet(whole, known[:2] if len(known) < 4 else (0, known[1] | known[3]))
            if text in state:
                if state[text] is None:
                    return None
                whole = meet(whole, state[text])
                if known is not None and len(known) > 3 and whole[1] < known[3]:
                    whole = meet(whole, known[:2])     # (the flag has been tested, or taken off)
                return whole
            if kind == "name":
                if node.value in self.now.types:
                    return whole
                number = self.macros.get("#" + node.value)
                return (number, number) if number is not None else ANY
            if kind == "member" and known is None:
                key = self.place(node)
                if key[0] == "field" and not key[1].startswith("?"):
                    self.wanted.add(key)
                    if key[1] in self.loose:
                        return whole
                    held = self.get(key)
                    return meet(whole, join((0, 0), held))    # (the memory starts with zeros, and is filled with them)
            return whole
        if kind == "cast":
            if node.value not in WIDTHS:
                return ANY
            inner = self.value(node.parts[0], state)
            if inner is None:
                return None
            return inner if inside(inner, WIDTHS[node.value]) else self.cut(inner, node.value)
        if kind == "binary":
            return self.sum(node, state)
        if kind == "unary":
            inner = self.value(node.parts[0], state)
            if inner is None:
                return None
            if node.value == "!":
                return 0, 1
            if node.value == "-":
                return self.whole(node, (-inner[1], -inner[0]))
            if node.value == "~":
                return self.whole(node, (~inner[1], ~inner[0]))
            return ANY
        if kind == "ternary":
            return join(self.value(node.parts[1], state), self.value(node.parts[2], state))
        if kind == "call" and node.parts[0].kind == "name":
            name = node.parts[0].value
            one = self.functions.get(name)
            if one is not None and one.type in WIDTHS:
                held = self.get(("result", name))
                return None if held is None else meet(WIDTHS[one.type], held)
            return (0, 0xFFFF) if name in ("ADDRESS", "data_word", "TABLE16") else (0, 0xFF) if name == "TABLE8" else ANY
        return ANY

    @staticmethod
    def cut(inner, kind):
        """An interval that does not fit a type, in it"""
        low, high = WIDTHS[kind]
        size = high - low + 1
        if inner[1] - inner[0] < size and inner != ANY:
            moved = (inner[0] - low) % size + low
            if moved + inner[1] - inner[0] <= high:
                return moved, moved + inner[1] - inner[0]
        return low, high

    def whole(self, node, value):
        """An interval of a sum in the type it is worked out in"""
        unsigned = self.unsigned(node)
        if unsigned is None:
            return value if inside(value, (0, 0x7FFFFFFF)) else ANY
        kind = "uint32_t" if unsigned else "int32_t"
        return value if inside(value, WIDTHS[kind]) else self.cut(value, kind)

    def sum(self, node, state):
        mark = node.value
        if mark in ("==", "!=", "<", ">", "<=", ">=", "&&", "||"):
            return 0, 1
        one, other = self.value(node.parts[0], state), self.value(node.parts[1], state)
        if one is None or other is None:
            return None
        if mark == "+":
            return self.whole(node, (one[0] + other[0], one[1] + other[1]))
        if mark == "-":
            return self.whole(node, (one[0] - other[1], one[1] - other[0]))
        if mark == "*":
            ends = [a * b for a in one for b in other]
            return self.whole(node, (min(ends), max(ends)))
        if mark == "<<" and 0 <= other[0] and other[1] < 32:
            ends = [a << b for a in one for b in other]
            return self.whole(node, (min(ends), max(ends)))
        if mark == ">>" and 0 <= other[0] and other[1] < 32:
            ends = [a >> b for a in one for b in other]
            return min(ends), max(ends)
        if mark == "&":
            tops = [side[1] for side in (one, other) if side[0] >= 0]
            return (0, min(tops)) if tops else ANY if self.unsigned(node) is None else self.whole(node, ANY)
        if mark in ("|", "^") and one[0] >= 0 and other[0] >= 0:
            return 0, max((1 << max(one[1], other[1]).bit_length()) - 1, 0)
        if mark == "/" and other[0] > 0:
            ends = [int(a / b) for a in one for b in other]
            return min(ends), max(ends)
        if mark == "%" and other[0] > 0 and one[0] >= 0:
            return 0, min(one[1], other[1] - 1)
        return ANY if self.unsigned(node) is None else self.whole(node, ANY)

    # -- what a test says --

    def told(self, node, truth, state):
        node = bare(node)
        if node.kind == "unary" and node.value == "!":
            return self.told(node.parts[0], not truth, state)
        if node.kind == "binary" and node.value in ("&&", "||"):
            if (node.value == "&&") == truth:
                for part in node.parts:
                    self.told(part, truth, state)
            return None
        mark = node.value if node.kind == "binary" else None
        if mark in ("==", "!=", "<", ">", "<=", ">="):
            if not truth:
                mark = {"==": "!=", "!=": "==", "<": ">=", ">=": "<", ">": "<=", "<=": ">"}[mark]
            left, right = node.parts
            self.compared(left, mark, right, state)
            self.compared(right, {"<": ">", ">": "<", "<=": ">=", ">=": "<="}.get(mark, mark), left, state)
        elif node.kind in ("name", "member"):
            self.compared(node, "!=" if truth else "==", Expression("number", "0u", [], 0, 0), state)
        return None

    def compared(self, node, mark, other, state):
        """'node' is a variable or a field, plain or in a cast that keeps it"""
        node = bare(node)
        plain = bare(node.parts[0]) if node.kind == "cast" else node
        if plain.kind == "name" and plain.value not in self.asked[self.now.name] \
                or plain.kind == "member" and plain.value.lstrip("->.") not in self.last_names:
            return
        limit = self.value(other, state)
        if limit is None or limit == ANY:
            return
        if node.kind == "cast":
            inner = bare(node.parts[0])
            value = self.value(inner, state)
            # ((int8_t)x < 0: the byte's high half)
            if inner.kind in ("name", "member") and value is not None and node.value == "int8_t" and value[0] >= 0 \
                    and value[1] <= 0xFF and limit == (0, 0) and mark in ("<", ">="):
                state[said(inner)] = meet(value, (0x80, 0xFF) if mark == "<" else (0, 0x7F))
                return
            if value is None or node.value not in WIDTHS or not inside(value, WIDTHS[node.value]):
                return
            node = inner
        if node.kind not in ("name", "member"):
            return
        value = self.value(node, state)
        if value is None or value == ANY:
            return
        low, high = value
        if low < 0 and self.unsigned(other):
            return
        if mark == "==":
            low, high = max(low, limit[0]), min(high, limit[1])
        elif mark == "!=" and limit[0] == limit[1]:
            low, high = low + (low == limit[0]), high - (high == limit[0])
        elif mark == "<":
            high = min(high, limit[1] - 1)
        elif mark == "<=":
            high = min(high, limit[1])
        elif mark == ">":
            low = max(low, limit[0] + 1)
        elif mark == ">=":
            low = max(low, limit[0])
        state[said(node)] = (low, high) if low <= high else None

    # -- a function --

    def function(self, one):
        self.now = one
        if one.way is None:
            for statement in one.unit.statements():
                if statement.kind == "for" and statement.other:
                    for node in statement.other[0].expressions:
                        self.does(node, {})
                for node in statement.expressions:
                    self.does(node, {})
                if statement.kind == "return" and statement.expressions:
                    self.put(("result", one.name), self.value(statement.expressions[0], {}))
            return
        first = {}
        for place, (name, kind, stars) in enumerate(one.params):
            if not stars and kind in WIDTHS and name in self.asked[one.name]:
                first[name] = self.get(("param", one.name, place))
                if first[name] is None:
                    return                     # (no call of it yet)
        one.states = {one.way.entry.index: first}
        grown = Counter()
        pending = [0]                          # (by its number: a step after the ones before it)
        while pending:
            atom = one.way.atoms[heapq.heappop(pending)]
            state = dict(one.states[atom.index])
            self.step(one, atom, state)
            ways = [(None, atom.after)] if atom.when is None else [(True, atom.when.get(True, ())),
                                                                  (False, atom.when.get(False, ()))]
            rest = [] if atom.when is None else [after for after in atom.after
                                                 if after not in atom.when.get(True, ()) and after not in atom.when.get(False, ())]
            for truth, afters in [*ways, (None, rest)]:
                there = state
                if truth is not None and atom.number == 0 and atom.statement.expressions:
                    there = dict(state)
                    self.told(atom.statement.expressions[0], truth, there)
                    if None in there.values() and any(there[name] is None and state.get(name) is not None for name in there):
                        continue               # (never that way)
                for after in afters:
                    before = one.states.get(after.index)
                    if before is None:
                        one.states[after.index] = dict(there)
                        heapq.heappush(pending, after.index)
                        continue
                    new = {}
                    for name in before.keys() & there.keys():
                        value = join(before[name], there[name])
                        if value != before[name]:
                            grown[after.index, name] += 1
                            if grown[after.index, name] > PATIENCE and before[name] is not None:
                                value = widened(before[name], value,
                                                self.steps if grown[after.index, name] < 5 * PATIENCE else ENDS)
                        new[name] = value
                    if new != before:
                        one.states[after.index] = new
                        if after.index not in pending:
                            heapq.heappush(pending, after.index)

    def step(self, one, atom, state):
        statement = atom.statement
        if statement is None:
            return
        if statement.kind == "declare":
            for name, stars, value in statement.names:
                if name in one.variables and name in self.asked[one.name]:
                    state[name] = self.fitted(value, statement.type, state) if value is not None else WIDTHS[statement.type]
            for _, _, value in statement.names:
                if value is not None:
                    self.does(value, state)
            return
        nodes = statement.expressions
        if statement.kind == "for":
            nodes = nodes[1:] if atom.number == 1 else nodes[:1]
        for node in nodes:
            self.does(node, state)
        if statement.kind == "return" and nodes:
            if one.type in WIDTHS and ("result", one.name) in self.wanted:
                self.put(("result", one.name), self.fitted(nodes[0], one.type, state))

    def fitted(self, node, kind, state):
        """The interval of a value put in a place of a type"""
        value = self.value(node, state)
        if value is None or kind not in WIDTHS or inside(value, WIDTHS[kind]):
            return value
        return self.cut(value, kind)

    def does(self, node, state):
        """What an expression puts, and the calls in it"""
        found = self.doing.get(id(node))
        if found is None:
            parts = list(node.walk())
            found = self.doing[id(node)] = node, [part for part in parts if part.kind == "call" and part.parts[0].kind == "name"], \
                [part for part in parts if part.kind == "assign" or part.kind in ("postfix", "unary") and part.value in ("++", "--")]
        for part in found[1]:
            self.call(part, state)
        for part in found[2]:
            if part.kind == "assign":
                self.assign(part.parts[0], part.value, part.parts[1], state)
            else:
                self.assign(part.parts[0], "+=" if part.value == "++" else "-=", Expression("number", "1", [], 0, 0), state)

    def assign(self, target, mark, value, state):
        target = bare(target)
        if target.kind == "name" and target.value not in self.asked[self.now.name]:
            return
        if target.kind == "member" and target.value.lstrip("->.") not in self.last_names:
            return
        if mark != "=":
            value = Expression("binary", mark[:-1], [target, value], 0, 0)
        text = said(target)
        kind = self.type_of(target)
        new = self.fitted(value, kind, state)
        if target.kind == "name":
            if text in self.now.variables:
                state[text] = new
            for name in [name for name in state if name != text and name not in self.now.variables
                         and re.search(rf"\b{re.escape(text)}\b", name)]:
                del state[name]
            return
        key = self.place(target)
        if key is None:                        # (a place worked out: what the function knew of the memory is no more)
            for name in [name for name in state if name not in self.now.variables]:
                del state[name]
            return
        last = target.value.lstrip("->.")
        for name in [name for name in state if name not in self.now.variables and re.search(rf"\b{last}$", name)]:
            del state[name]
        if key[0] == "field":
            rule = self.holds.get(key[1])
            if rule is None:
                self.put(key, new)
            elif number_of(value) is not None and not inside((number_of(value),) * 2, rule[:2]):
                raise IndexError_(f"HOLDS says {key[1]} is {rule[:2]}, and {self.now.name} puts {said(value)}")
        if new is not None:
            state[text] = new

    def call(self, node, state):
        name = node.parts[0].value
        one = self.functions.get(name)
        if one is not None:
            for place, (argument, (_, kind, stars)) in enumerate(zip(node.parts[1:], one.params)):
                if not stars and kind in WIDTHS and ("param", name, place) in self.wanted:
                    self.put(("param", name, place), self.fitted(argument, kind, state))
        elif name.isupper():
            return
        for argument in node.parts[1:]:
            argument = bare(argument)
            if argument.kind == "unary" and argument.value == "&" and argument.parts[0].kind == "name":
                kind, stars = self.now.types.get(argument.parts[0].value, (None, 1))
                if not stars and kind in WIDTHS and argument.parts[0].value in self.now.variables:
                    state[argument.parts[0].value] = WIDTHS[kind]
        for text in [text for text in state if text not in self.now.variables]:
            del state[text]                    # (it may write any of the memory)

    def state_at(self, one, statement):
        """What is known where a statement is worked out; None where nothing gets there"""
        if one.way is None:
            return {}
        found = None
        for atom in one.where.get(id(statement), ()):
            state = one.states.get(atom.index)
            if state is not None:
                found = dict(state) if found is None else {name: join(found[name], state[name])
                                                           for name in found.keys() & state.keys()}
        return found


# ---- an index as a sum ----

class Sum:
    """terms [(times, node)], a number, the interval of it all; 'exact' where the C's value is that number and not only
    the same low bits"""

    def __init__(self, terms, number, exact):
        self.terms, self.number, self.exact = terms, number, exact


class Linear:
    def __init__(self, ranges, state):
        self.ranges, self.state = ranges, state
        self.within = {}                       # {an expression made here: its interval}

    def term(self, node):
        return Sum([(1, node)], 0, True)

    def interval(self, some):
        low = high = some.number
        for times, node in some.terms:
            value = self.within.get(said(node)) or self.ranges.value(node, self.state)
            if value is None or value == ANY or self.ranges.unsigned(node) is None:
                return ANY
            ends = value[0] * times, value[1] * times
            low, high = low + min(ends), high + max(ends)
        return low, high

    @staticmethod
    def added(one, other, sign):
        terms = [list(term) for term in one.terms]
        for times, node in other.terms:
            same = next((term for term in terms if said(term[1]) == said(node)), None)
            if same is not None:
                same[0] += times * sign
            else:
                terms.append([times * sign, node])
        return Sum([tuple(term) for term in terms if term[0]], one.number + other.number * sign, one.exact and other.exact)

    def read(self, node):
        """The Sum of an expression"""
        node = bare(node)
        if node.kind == "number":
            return Sum([], number_of(node), True)
        if node.kind == "cast" and node.value in WIDTHS:
            return self.kept(node, self.read(node.parts[0]))
        if node.kind != "binary":
            return self.term(node)
        mark, count = node.value, number_of(node.parts[1])
        if mark in ("+", "-"):
            found = self.added(self.read(node.parts[0]), self.read(node.parts[1]), 1 if mark == "+" else -1)
            return self.settled(node, found)
        if mark == "<<" and count is not None or mark == "*" and count is not None:
            inner = self.read(node.parts[0])
            times = 1 << count if mark == "<<" else count
            return self.settled(node, Sum([(one * times, part) for one, part in inner.terms], inner.number * times, inner.exact))
        if mark == "/" and count:
            masked = self.unmasked(node, count)
            if masked is not None:
                return self.term(masked)
            inner = self.read(node.parts[0])
            if inner.exact and inner.terms and not any(one % count for one in [inner.number, *(one for one, _ in inner.terms)]):
                return Sum([(one // count, part) for one, part in inner.terms], inner.number // count, True)
            return self.term(node)
        if mark == "&" and count is not None and (count + 1) & count == 0:
            inner = self.read(node.parts[0])
            if inner.exact and inside(self.interval(inner), (0, count)):
                return inner
        return self.term(node)

    def kept(self, node, inner):
        """What a cast leaves of a sum: all of it, where it fits, or where it has gone round the byte the same times"""
        value, (low, high) = self.interval(inner), WIDTHS[node.value]
        if inside(value, (low, high)):
            return Sum(inner.terms, inner.number, True)
        size = high - low + 1
        terms, flags = [], False
        for times, part in inner.terms:
            flag = self.ranges.flagged(part, self.state)
            if flag is not None and times * flag[2] % size == 0:
                # (the flag is lost on the way up: it is not part of the number)
                mask = Expression("number", f"0x{flag[2] - 1:X}u", [], 0, 0)
                part, flags = Expression("binary", "&", [grouped(part), mask], 0, 0), True
                self.within[said(part)] = flag[:2]
            terms.append((times, part))
        inner = Sum(terms, inner.number, inner.exact)
        value = self.interval(inner)
        if value == ANY:
            return self.term(node)
        turns = (value[0] - low) // size * size
        if inside((value[0] - turns, value[1] - turns), (low, high)):
            return Sum(terms, inner.number - turns, True)
        return self.term(node)

    def low_bits(self, node):
        """"((uint8_t)count & 0x1Fu) >> 1", a cast that takes off only bits the mask takes off as well; None where none does"""
        changed = False

        def visit(node, bits):
            nonlocal changed
            if node.kind == "paren":
                return Expression("paren", None, [visit(node.parts[0], bits)], 0, 0)
            if node.kind == "binary" and node.value == "&" and number_of(node.parts[1]) is not None:
                kept_ = number_of(node.parts[1])
                return Expression("binary", "&", [visit(node.parts[0], kept_.bit_length()), node.parts[1]], 0, 0)
            if node.kind == "binary" and node.value in ("+", "-", "&", "|", "^"):
                return Expression("binary", node.value, [visit(part, bits) for part in node.parts], 0, 0)
            if node.kind == "binary" and node.value in ("<<", ">>", "/"):
                return Expression("binary", node.value, [visit(node.parts[0], None if node.value != "<<" else bits),
                                                         node.parts[1]], 0, 0)
            if node.kind == "cast" and bits is not None and WIDTHS.get(node.value, (0, 0))[1].bit_length() \
                    + (node.value[0] == "i") >= bits and self.ranges.type_of(node.parts[0]) in ("uint8_t", "uint16_t", "uint32_t"):
                changed = True
                return node.parts[0]
            return node
        new = visit(node, None)
        return new if changed else None

    def settled(self, node, found):
        """A sum the C works out in 32 bits: the number itself where it does not go round"""
        unsigned = self.ranges.unsigned(node)
        if unsigned is None:
            return self.term(node)
        value = self.interval(found)
        found.exact = value != ANY and inside(value, WIDTHS["uint32_t" if unsigned else "int32_t"])
        return found

    def unmasked(self, node, count):
        """"(x & 0x1Eu) / 2u" as "x / 2" where the mask only takes off what the division does"""
        top = bare(node.parts[0])
        if top.kind == "cast":
            inner = self.ranges.value(top.parts[0], self.state)
            if inner is None or not inside(inner, WIDTHS.get(top.value, (0, -1))):
                return None
            top = bare(top.parts[0])
        if top.kind != "binary" or top.value != "&" or count & count - 1:
            return None
        mask = bare(top.parts[1])
        kept = ~number_of(mask.parts[0]) if mask.kind == "unary" and mask.value == "~" and number_of(mask.parts[0]) is not None \
            else number_of(mask)
        value = self.ranges.value(top.parts[0], self.state)
        if kept is None or value is None or value[0] < 0 or value == ANY:
            return None
        bits = (1 << value[1].bit_length()) - 1
        if (kept | count - 1) & bits != bits or not kept & bits:
            return None
        read = self.read(top.parts[0])
        inner = bare(written(read) if read.exact else top.parts[0])
        if inner.kind == "binary" and inner.value == ">>" and number_of(inner.parts[1]) in (1, 2, 3):
            # (both take off low bits: one division)
            count <<= number_of(inner.parts[1])
            inner = inner.parts[0]
        return Expression("binary", "/", [grouped(inner), number(count)], 0, 0)

    def plain(self, node):
        """The expression without what the addressing put in it, or None where it cannot be told that they are the same"""
        found = self.read(node)
        if not found.exact:
            return None
        if self.interval(found)[0] < 0 and any(self.ranges.unsigned(part) for _, part in found.terms):
            return None
        return written(found)


def number(value):
    return Expression("number", str(value) if value < 10 else f"0x{value:X}", [], 0, 0)


def grouped(node, least=10):
    """In parentheses, but for what binds as tight"""
    if node.kind in ("binary", "ternary", "assign") and c_text.BINARY.get(node.value, 0) < least:
        return Expression("paren", None, [node], 0, 0)
    return node


def written(found):
    """The C of a Sum: what is added first, in its order"""
    result = None
    # (what is taken away goes after what is added)
    for times, node in sorted(found.terms, key=lambda term: term[0] < 0):
        part = node if abs(times) == 1 else Expression("binary", "*", [grouped(node), number(abs(times))], 0, 0)
        if result is None:
            if times < 0:
                if found.number <= 0:
                    part = Expression("unary", "-", [grouped(part, 11)], 0, 0)
                    result = part
                    continue
                result = Expression("binary", "-", [number(found.number), grouped(part)], 0, 0)
                found = Sum(found.terms, 0, True)
                continue
            result = part
        else:
            result = Expression("binary", "+" if times > 0 else "-", [grouped(result, 9), grouped(part, 10)], 0, 0)
    if result is None:
        return number(found.number)
    if found.number:
        result = Expression("binary", "+" if found.number > 0 else "-", [grouped(result, 9), number(abs(found.number))], 0, 0)
    return result


# ---- a number kept doubled ----

def name_node(name):
    return Expression("name", name, [], 0, 0)


def become(node, new):
    """'node', in its place in the tree, is 'new' from now on"""
    node.kind, node.value, node.parts = new.kind, new.value, new.parts


def record_call(node):
    """The macro or the reader of the data an expression calls, or None"""
    if node.kind == "call" and node.parts[0].kind == "name" and (node.parts[0].value.isupper() or node.parts[0].value in DATA):
        return node.parts[0].value
    return None


def in_addresses(unit):
    """The ids of the names that an index, a switch or an address of the data reads"""
    found = set()
    for statement in unit.statements():
        for node in statement.expressions:
            if statement.kind == "switch":
                found |= {id(part) for part in node.walk()}
            for part in node.walk():
                inside_ = [part.parts[1]] if part.kind == "index" else part.parts[1:] if record_call(part) else ()
                found |= {id(one) for inner in inside_ for one in inner.walk()}
    return found


def plain_place(node):
    """Whether an expression is a variable or a field, with nothing worked out"""
    node = bare(node)
    return node.kind == "name" or node.kind == "member" and plain_place(node.parts[0])


class Doubled:
    """The variables that hold a number already times the bytes of an entry: "offset = number << 1; table[offset / 2]".
    The variable holds the number, and what reads it in an index says "(uint8_t)(offset << 1)", which is the same whatever
    the number is; Indexes then takes that out. Where the variable is only another name of the number, the number is read"""

    def __init__(self, unit):
        self.unit, self.names = unit, set()
        try:
            self.look = unit.look()
        except copies.Unreadable:
            return
        self.defined = Counter(atom.events[place][1] for atom, place in self.look.reached.definitions)
        self.reaching = reaching(self.look)
        self.good, gone = in_addresses(unit), []
        for number_, (atom, place) in enumerate(self.look.reached.definitions):
            gone += self.one(number_, atom, atom.events[place][1])
        if self.names:
            unit.tidy({id(statement) for statement in gone})

    def one(self, number_, atom, name):
        """The statements that are no more, with this definition holding the number itself"""
        statement, kind = atom.statement, self.look.variables[name].type if name in self.look.variables else None
        if statement is None or statement.kind != "expression" or statement.expressions[0].kind != "assign" \
                or kind not in ("uint8_t", "uint16_t"):
            return []
        node = statement.expressions[0]
        value = bare(node.parts[1])
        if node.value == "=" and value.kind == "binary" and value.value == "<<":
            entry, count = value.parts
            entry = bare(entry)
            entry = bare(entry.parts[0]) if entry.kind == "cast" and entry.value == "uint32_t" else entry
        elif node.value == "<<=":
            entry, count = None, value
        else:
            return []
        count = number_of(count)
        uses = [(use.index, place, use.events[place]) for use, place in self.look.reached.uses.get(number_, ())]
        if count not in (1, 2, 3) or not uses or any(self.reaching[index, place] != {number_} for index, place, _ in uses):
            return []
        reads = [event[2].node for _, _, event in uses if event[0] == "use" and id(event[2].node) in self.good]
        close = entry is not None and self.close(statement, entry, reads)
        if not reads or len(reads) != len(uses) and not close:
            return []
        for read in reads:
            what = entry if close else name_node(name)
            become(read, Expression("cast", kind, [Expression("paren", None, [
                Expression("binary", "<<", [what, Expression("number", str(count), [], 0, 0)], 0, 0)], 0, 0)], 0, 0))
        self.names.add(f"({kind})({said(entry) if close else name} << {count})")
        if len(reads) != len(uses):
            return []                          # (what else reads it reads it doubled)
        if entry is None or close:
            return [statement]
        node.parts[1] = entry
        return []

    def close(self, statement, entry, reads):
        """Whether 'entry' is a variable or a field that is still the same wherever 'reads' are"""
        if not plain_place(entry):
            return False
        if entry.kind == "name" and entry.value in self.look.variables and self.defined[entry.value] == 1:
            return True
        left = {id(read) for read in reads}
        for block in self.blocks(self.unit.function.body):
            at = next((at for at, one in enumerate(block) if one is statement), None)
            for one in block[at + 1:] if at is not None else ():
                parts = [part for node in one.expressions for part in node.walk()]
                left -= {id(part) for part in parts}
                if one.kind != "expression" or not left:
                    break
                node = one.expressions[0]
                if node.kind != "assign" or node.parts[0].kind != "name" or any(
                        part.kind == "call" and not record_call(part) for part in parts):
                    break
        return not left

    def blocks(self, statements):
        yield statements
        for one in statements:
            for inner in (one.body, one.other):
                if inner:
                    yield from self.blocks(inner)


def by_elements(unit, tables):
    """"TABLE8(name, offset)" of a table of bytes is name[offset], TABLE16 of one of words name[offset / 2]"""
    count = 0
    for statement in unit.statements():
        for node in statement.expressions:
            for part in list(node.walk()):
                if part.kind == "call" and part.parts[0].kind == "name" and part.parts[0].value in ("TABLE8", "TABLE16") \
                        and part.parts[1].value in tables:
                    table, offset = part.parts[1:]
                    if tables[table.value][0] != {"TABLE8": "uint8_t", "TABLE16": "uint16_t"}[part.parts[0].value]:
                        raise IndexError_(f"TABLES: {table.value} is read by {part.parts[0].value} in {unit.name}")
                    if part.parts[0].value == "TABLE16":
                        offset = Expression("binary", "/", [grouped(offset), number(2)], 0, 0)
                    become(part, Expression("index", None, [table, offset], 0, 0))
                    count += 1
    return count


# ---- the changes ----

DATA = {"data_word", "tile_colour_at"}        # what reads the program's data at an address, besides the macros


def addressed(node):
    """Whether an index has what the addressing leaves: a cast to a byte, or a division"""
    return any(part.kind == "cast" and part.value in ("int8_t", "uint8_t", "uint16_t", "uint32_t")
               or part.kind == "binary" and part.value == "/" for part in node.walk())


def signed_byte(node):
    node = bare(node)
    return node.kind == "cast" and node.value == "int8_t"


def one_byte(node):
    """Whether an expression is what a cast to a byte leaves, with its sign or, of a number shifted, without"""
    node = bare(node)
    while node.kind == "cast" and node.value in ("int16_t", "uint16_t", "int32_t", "uint32_t"):
        node = bare(node.parts[0])
    if signed_byte(node):
        return True
    inner = bare(node.parts[0]) if node.kind == "cast" and node.value == "uint8_t" else node
    return inner is not node and inner.kind == "binary" and inner.value == "<<"


class Indexes:
    def __init__(self, ranges):
        self.ranges, self.count, self.left = ranges, Counter(), []

    @staticmethod
    def nodes(statement):
        return [*statement.expressions, *(statement.other[0].expressions if statement.kind == "for" and statement.other
                                          else ())]

    def places(self, one):
        """[(kind, statement, node, the nodes around it)] of what the addressing has left in a function"""
        found = []

        def visit(statement, node, around):
            if node.kind == "index" and addressed(node.parts[1]):
                visit(statement, node.parts[0], (*around, node))
                found.append(("index", statement, node, around))
                return
            if node.kind == "assign" and node.value == "+=" and addressed(node.parts[1]) and node.parts[0].kind == "name" \
                    and one.types.get(node.parts[0].value, (None, 0))[1] > 0:
                found.append(("step", statement, node, around))
            if node.kind == "binary" and node.value == "+" and self.address(one, node, around):
                found.append(("sum", statement, node, around))
            for part in node.parts:
                visit(statement, part, (*around, node))
        for statement in one.unit.statements():
            for node in self.nodes(statement):
                visit(statement, node, ())
            if statement.kind == "switch" and one_byte(statement.expressions[0]):
                found.append(("switch", statement, statement.expressions[0], ()))
        return found

    @staticmethod
    def address(one, node, around):
        """Whether a sum adds a signed byte to an address: in a macro of a record, to a pointer, or a number times the
        bytes of an entry"""
        for part, other in (node.parts, node.parts[::-1]):
            if signed_byte(part):
                other, inner = bare(other), bare(bare(part).parts[0])
                while other.kind == "binary" and other.value == "+":
                    other = bare(other.parts[0])
                return any(record_call(outer) for outer in around if outer.kind != "index") \
                    or other.kind == "name" and one.types.get(other.value, (None, 0))[1] > 0 \
                    or inner.kind == "binary" and inner.value == "<<"
        return False

    def function(self, one):
        self.ranges.now, self.one = one, one
        for kind, statement, node, around in self.places(one):
            state = self.ranges.state_at(one, statement)
            if state is None:
                self.kept(kind, node, "nothing gets there")
                continue
            linear = Linear(self.ranges, state)
            if not getattr(self, kind)(linear, statement, node, around):
                self.kept(kind, node, self.why(linear, node.parts[1] if kind in ("index", "step") else node))
            else:
                one.unit.changed = True
                self.count[kind] += 1

    def kept(self, kind, node, why):
        self.left.append((self.one.name, kind, said(node), why))

    def index(self, linear, statement, node, around):
        new = linear.plain(node.parts[1])
        if new is None or addressed(new) and said(new) == said(node.parts[1]):
            new = linear.low_bits(node.parts[1])
        if new is None:
            return False
        node.parts[1] = new
        return True

    step = index                              # ("entry += (int8_t)(number << 2) / 4", a pointer that goes on so many entries)

    def sum(self, linear, statement, node, around):
        """"RECORD(list + (int8_t)(number << 2))" as the record of that number, or the sum without its cast"""
        at = 1 if signed_byte(node.parts[1]) else 0
        found = linear.read(node.parts[at])
        new = linear.plain(node.parts[at])
        if new is None or signed_byte(new):
            return False
        macro = around[-1] if around else None
        name = record_call(macro) if macro is not None else None
        record = self.ranges.macros.get(name) if name is not None else None
        size = self.ranges.layout.sizes.get(record.replace("const ", ""), 0) if isinstance(record, str) else 0
        pointed = len(around) > 1 and around[-2].kind == "member"
        if size and at == 1 and not pointed and found.terms and not any(one % size for one in
                                                                        [found.number, *(one for one, _ in found.terms)]):
            entry = written(Sum([(one // size, part) for one, part in found.terms], found.number // size, True))
            base = bare(node.parts[0])
            if record.startswith("const "):
                whole = Expression("call", None, [name_node("DATA_LIST"), name_node(record.replace("const ", "")), base], 0, 0)
                become(macro, Expression("unary", "&", [Expression("index", None, [whole, entry], 0, 0)], 0, 0))
            else:
                whole = Expression("call", None, [macro.parts[0], base], 0, 0)
                become(macro, Expression("call", None, [name_node("AFTER"), whole, entry], 0, 0))
            return True
        node.parts[at] = grouped(new, 9)
        return True

    def switch(self, linear, statement, node, around):
        """"switch ((int8_t)(state << 1))", whose cases are doubled as well"""
        cases = [one for one in statement.body[0].body if one.kind == "case" and one.expressions]
        values = [(1, bare(one.expressions[0])) for one in cases]
        values = [(-1, one.parts[0]) if one.kind == "unary" and one.value == "-" else (sign, one) for sign, one in values]
        values = [None if number_of(one) is None else sign * number_of(one) for sign, one in values]
        if None in values:
            return False
        found, new, times = linear.read(node), None, 1
        if found.exact and not any(one_byte(part) for _, part in found.terms):
            times = min([one for one, _ in found.terms if one > 0], default=1)
            if any(one % times for one in [found.number, *(one for one, _ in found.terms), *values]):
                times = 1
            new = written(Sum([(one // times, part) for one, part in found.terms], found.number // times, True))
            values = [value // times for value in values]
        else:
            inner = bare(node)
            while inner.kind == "cast" and inner.value in WIDTHS:
                inner = bare(inner.parts[0])
            count = number_of(inner.parts[1]) if inner.kind == "binary" and inner.value == "<<" else None
            if count not in (1, 2, 3) or any(value % (1 << count) for value in values):
                return False
            # (the bits the doubling loses do not choose)
            new = Expression("binary", "&", [grouped(inner.parts[0], 10), Expression("number", f"0x{0xFF >> count:X}u", [], 0, 0)],
                             0, 0)
            values = [(value & 0xFF) >> count for value in values]
        statement.expressions[0] = new
        for one, value in zip(cases, values):
            one.expressions[0] = Expression("number", str(value), [], 0, 0)
        return True

    def why(self, linear, node):
        """The values an index is worked out from, with what they can be"""
        found = {}
        for part in node.walk():
            if (part.kind in ("name", "index", "call") or part.kind == "member" and part.value.startswith(("->", "."))) \
                    and said(part) not in found:
                found[said(part)] = self.ranges.value(part, linear.state)
        return "; ".join(f"{name} {value}" for name, value in found.items() if value != ANY)


def number_macros(lines):
    return {"#" + name: int(value.rstrip("uU"), 0) for name, value in
            re.findall(r"^#define (\w+) (0x[0-9A-Fa-f]+u?|\d+u?)\b", "\n".join(lines), re.M)}


def record_macros(declarations):
    """{macro: "struct name"} of the macros that give a record of the memory or of the data"""
    found = {}
    for name, const, struct in re.findall(r"^#define (\w+)\([^)]*\) \(\((const )?struct (\w+) \*\)", declarations, re.M):
        found[name] = f"{const}struct {struct}"
    for name, field in re.findall(r"^#define (\w+)\(n\) \(&ELEMENT\(ram\.(\w+), \(n\)\)\)", declarations, re.M):
        struct = re.search(rf"^\t+struct (\w+) {field}\[", declarations, re.M)
        if struct is not None:
            found[name] = f"struct {struct[1]}"
    return found


def tidy(texts, prototypes, parts, opened, said_, report=print):
    """The program's C and prototypes ({entry: text}), changed; see plainer.py"""
    layouts, memory = "\n".join(parts.layouts()), "\n".join(opened.structure.declarations())
    declarations = layouts + "\n" + memory
    kinds = {name: kind for name, (kind, _) in (getattr(parts, "records", None) or {}).items()}
    macros = {**record_macros(declarations), **number_macros(parts.numbers)}
    holds, within, tables = (said_.get(name, {}) for name in ("HOLDS", "IN", "TABLES"))
    kinds.update({name: kind for name, (kind, _) in tables.items()})
    apart = set()                              # the functions whose doubled variables stay as they are
    while True:
        units = {entry: Unit(text) for entry, text in texts.items()}
        read = sum(by_elements(unit, tables) for unit in units.values())
        doubled = {unit.name: Doubled(unit).names for unit in units.values() if unit.name not in apart}
        units = {entry: One(entry, unit, None) for entry, unit in units.items()}
        ranges = Ranges(units, prototypes, declarations, kinds, holds, within, macros)
        indexes = Indexes(ranges)
        ranges.demand([(one, node.parts[1] if kind in ("index", "step") else node) for one in units.values()
                       for kind, _, node, _ in indexes.places(one)])
        ranges.run()
        for one in units.values():
            indexes.function(one)
        # (what is still doubled in an index reads worse with the number in the variable)
        worse = {name for name, _, text, _ in indexes.left if any(one in text for one in doubled.get(name, ()))}
        if not worse:
            break
        apart |= worse
    unread = [name for name in holds if name not in ranges.used] + \
        [f"{name}: {text}" for name, some in within.items() for text in some if (name, text) not in ranges.used]
    if unread:
        raise IndexError_("plain_rules/indexes.py: rules nothing reads: " + ", ".join(unread))
    if tables and not read:
        raise IndexError_("plain_rules/indexes.py: TABLES: nothing reads them by their bytes")
    tidy.last = ranges, indexes
    count = indexes.count
    report(f"indexes:    {count['index'] + count['step']} indexes, {count['sum']} addresses and {count['switch']} switches by the entry's number, "
           f"{read} tables read by their elements, {sum(map(len, doubled.values()))} numbers not kept doubled; {len(indexes.left)} left as they were")
    return {entry: units[entry].unit.text() if units[entry].unit.changed else text for entry, text in texts.items()}, prototypes
