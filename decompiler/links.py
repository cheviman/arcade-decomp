# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        links.py
Description: the records of the memory that hold where another one is, followed and set by name, in one place
Version:     0.1.0
Created:     30-12-2026
Modified:    30-12-2026
Author:      Sebastian Toyos

A record of the original holds where another one is as a 16-bit address of the work RAM: "OBJECT(object->target)" made it a
pointer at each use, and "ADDRESS(player)" the other way round. Here a link has two functions in ram.h, its only place that
knows of the address: "target_of(object)" and "set_target(object, player)". The field keeps its 16 bits.

Why not a pointer in the structure, written as its address only for the state: the bytes of a record have more than one
reading. A link shares its bytes with those of the other kinds of object (some at odd places, half on another field), the
state has them all, and nothing in an object says which of its readings wrote them last: a pointer kept apart is not known to
be the bytes' own. A link of 0 is followed too, to what the memory has at place 0. What it would take is a tag by record of
who wrote each link; until then the functions are the one place to change.

What is done, each case proved by itself:
  links      fields and variables the names file calls links, the rules' LINKS, and those of 16 bits that are never given,
             compared with or handed to anything but places of one kind of record (Places)
  places     the same of parameters, results and variables: pointers from where they are worked out (declare, turn)
  tests      "ADDRESS(a) == ADDRESS(b)" is "a == b" where neither may be NULL, whose place is 0 too (Nulls); with 0, NO_X;
             "<" and such with a record of an array, which one of them it is (ordered, among)
  arrays     the place of a variable of the work RAM where an array of the rules' ARRAYS starts, or a record of it is:
             X_NUMBER(n) (record_at)
A place that also holds something else stays as it was, and is told why ("left as a place").

What only a game can tell, its rules file has: PLAIN, LINKS, NAMES, ARRAYS, GROUPS, TESTS, HEADS and FUNCTIONS, each told
there. One that finds nothing to do is an error.
"""
import re
from collections import Counter, defaultdict

from . import copies, loops
from .board_calls import Locals, Rewriting, Rule
from .c_text import Expression, Statement
from .copies import bare, number_of, said as written
from .leftovers import Unit
from .loops import called

WORD = "uint16_t"
SAME, ORDER = ("==", "!="), ("<", ">", "<=", ">=")


class LinkError(Exception):
    pass


# ---- the tree's pieces ----

def name(value):
    return Expression("name", value, [], 0, 0)


def number(value):
    return Expression("number", f"{value}u" if value < 10 else f"0x{value:X}u", [], 0, 0)


def call(function, *parts):
    return Expression("call", None, [name(function), *parts], 0, 0)


def put(node, new):
    """'new' in the place 'node' has in the tree"""
    node.kind, node.value, node.parts = new.kind, new.value, new.parts


def plain(node):
    """A number of records, as the C has them: "1", not "1u\""""
    value = number_of(node)
    return node if value is None else Expression("number", str(value) if value < 0x100 else f"0x{value:X}", [], 0, 0)


def negative(node):
    value = number_of(node)
    if value is not None:
        return Expression("number", f"-{value}" if value < 10 else f"-0x{value:X}", [], 0, 0)
    return Expression("unary", "-", [node if node.kind in ("name", "call", "paren") else Expression(
        "paren", None, [node], 0, 0)], 0, 0)


def parted(node, size):
    """What an offset in bytes is in records of 'size' bytes: "player * 4u" of 4 is "player"; None where it is not told"""
    inner = bare(node)
    if size == 1:
        return inner
    value = number_of(inner)
    if value is not None:
        return number(value // size) if value % size == 0 else None
    if inner.kind == "binary" and inner.value == "*" and (number_of(inner.parts[1]) or 1) % size == 0:
        many = number_of(inner.parts[1]) // size
        return inner.parts[0] if many == 1 else Expression("binary", "*", [inner.parts[0], number(many)], 0, 0)
    return None


def record_of(kind):
    """The structure of a pointer's type, or None"""
    return kind[0].split("struct ")[1] if kind and kind[1] == 1 and "struct " in kind[0] else None


# ---- what holds a link ----

class Link:
    """A field of a record, or a variable of the work RAM (no record), that holds the place of a record 'pointee'"""

    def __init__(self, record, path, pointee):
        self.record, self.path, self.pointee = record, path, pointee
        self.get = self.set = None              # the names of the functions that follow and set it
        self.followed = self.given = 0          # (how many times each)


class Links:
    """Every link of the program, and the names of the functions for each"""

    def __init__(self, facts, opened, rules, tables):
        self.facts, self.rules, self.tables = facts, rules, tables
        self.found = {}
        for (record, path), pointee in opened.links.items():
            self.add(record if record != "global" else None, path, pointee)
        for text, pointee in rules.get("LINKS", {}).items():
            record, path = text.split(".", 1)
            if record != "ram" and f"struct {record}" not in facts.structs or record == "ram" and path not in facts.ram:
                raise SystemExit(f"links: LINKS: the program has no {text}")
            self.add(record if record != "ram" else None, path, pointee)
        self.address = {name: address for name, (address, *_) in facts.ram.items()}

    def add(self, record, path, pointee):
        link = self.found[record, path] = Link(record, path, pointee)
        return link

    def key(self, node, types):
        """((record, path), the record's expression) of a field or a variable of the work RAM; None of what is neither"""
        node, path = bare(node), []
        if node.kind != "member":
            return None
        while node.kind == "member" and node.value.startswith("."):
            path.insert(0, node.value[1:])
            node = bare(node.parts[0])
        if node.kind == "name" and node.value == "ram":
            return (None, ".".join(path)), None
        if node.kind != "member":
            return None
        record = self.record(node.parts[0], types)
        return ((record, ".".join([node.value[2:], *path])), node.parts[0]) if record else None

    def record(self, node, types):
        """The structure of what a pointer points at: one in a table of pointers to records too"""
        node = bare(node)
        if node.kind == "index" and node.parts[0].value in self.tables:
            return self.tables[node.parts[0].value]
        return record_of(types.type(node))

    def of(self, node, types):
        """(its link, the record's expression) of a field or variable that is one"""
        found = self.key(node, types)
        return (self.found[found[0]], found[1]) if found and found[0] in self.found else None

    def name_all(self, taken):
        """Gives each link its functions' names: "target_of" and "set_target"; "flyer_of" of a field only one view has, and
        with the view's name where more have it, "wrestler_target_of"; with its record's of any other record"""
        plain, names = self.rules.get("PLAIN"), dict(self.rules.get("NAMES", {}))
        many = Counter(path.split(".")[-1] for record, path in self.found if record == plain)
        used = {}
        for (record, path), link in sorted(self.found.items(), key=lambda pair: (pair[0][0] or "", pair[0][1])):
            words = path.split(".")
            stem = names.pop(f"{record or 'ram'}.{path}", None)
            if isinstance(stem, tuple):
                link.get, link.set = stem
            else:
                if stem is None:
                    stem = "_".join(words if record is None or record == plain and (len(words) == 1 or many[words[-1]] > 1)
                                    else words[-1:] if record == plain else [record, *words])
                link.get, link.set = stem if record is None else f"{stem}_of", f"set_{stem}"
            for one in (link.get, link.set):
                if one in taken or one in used:
                    raise SystemExit(f"links: {one}, of {record or 'ram'}.{path}, is a name the program has already: "
                                     "say another in NAMES")
                used[one] = link
        if names:
            raise SystemExit("links: NAMES has no link's: " + ", ".join(names))


# ---- the places that are pointers from where they are worked out to where they are used ----

class Places:
    """The variables, parameters and results of 16 bits that never hold but the place of a record of one kind, or 0:
    every one, and what it is given, compared with and handed to, together"""

    def __init__(self, program):
        self.program = program
        self.up, self.kinds, self.starts = {}, defaultdict(set), defaultdict(list)
        self.steps = defaultdict(list)
        self.bad, self.tested, self.given = {}, set(), defaultdict(list)
        self.words = {}
        for unit in program.units.values():
            for kind, stars, param, *_ in unit.function.params:
                if (kind, stars) == (WORD, 0):
                    self.words[unit.name, param] = "param"
            for statement in unit.function.body:
                for local, stars, _ in statement.names if statement.kind == "declare" else ():
                    if (statement.type, stars) == (WORD, 0):
                        self.words[unit.name, local] = "local"
            if (unit.function.type, unit.function.stars) == (WORD, 0):
                self.words[unit.name, None] = "result"
        for unit in program.units.values():
            self.unit, self.types = unit, program.types[unit.name]
            for statement in unit.statements():
                self.statement(statement)

    # -- which are one with which --

    def root(self, node):
        while node in self.up:
            node = self.up[node]
        return node

    def join(self, one, other):
        one, other = self.root(one), self.root(other)
        if one != other:
            self.up[one] = other
            self.kinds[other] |= self.kinds.pop(one, set())
            self.starts[other] += self.starts.pop(one, [])
            self.steps[other] += self.steps.pop(one, [])
            self.given[other] += self.given.pop(one, [])
            if one in self.bad:
                self.bad.setdefault(other, self.bad[one])
            if one in self.tested:
                self.tested.add(other)

    def what(self, node):
        """What an expression is: ("place", its node here), ("record", structure, pointer), ("start", variable, the bytes
        from it), ("none",) of a 0, or ("other",)"""
        node, more = bare(node), None
        if node.kind == "binary" and node.value == "+" and called(bare(node.parts[0])) == "ADDRESS":
            node, more = bare(node.parts[0]), node.parts[1]
        if number_of(node) == 0:
            return ("none",)
        if node.kind == "binary" and node.value == "+" and bare(node.parts[0]).kind in ("name", "member"):
            found = self.what(node.parts[0])
            if found[0] == "place":
                self.steps[self.root(found[1])].append(node.parts[1])
                return found
            if found[0] == "record" and parted(node.parts[1], self.program.size(found[1])) is not None:
                return "record", found[1], None
        if node.kind == "name" and (self.unit.name, node.value) in self.words:
            return "place", (self.unit.name, node.value)
        function = called(node)
        if function == "ADDRESS":
            pointer = bare(node.parts[1])
            record = record_of(self.types.type(pointer))
            if record and more is None:
                return "record", record, pointer
            if record and parted(more, self.program.size(record)) is not None:
                return "record", record, call("AFTER", pointer, more)    # (never NULL)
            if pointer.kind == "unary" and pointer.value == "&":
                key = self.program.links.key(pointer.parts[0], self.types)
                if key and key[0][0] is None:
                    return "start", key[0][1], more
        if function and (function, None) in self.words:
            return "place", (function, None)
        if node.kind == "member":
            link = self.program.links.of(node, self.types)
            if link:
                return "record", link[0].pointee, None
            key = self.program.links.key(node, self.types)
            if key and self.types.type(node) == (WORD, 0):
                return "place", ("field", *key[0])
        return ("other",)

    def relate(self, one, other, why, test=False, order=None):
        for this, that in ((one, other), (other, one)):
            if this[0] == "place":
                here = self.root(this[1])
                if that[0] == "place":
                    self.join(this[1], that[1])
                elif that[0] == "record":
                    self.kinds[here].add(that[1])
                    if that[2] is not None:
                        self.given[here].append(that[2])
                elif that[0] == "start":
                    self.starts[here].append((*that[1:], order))
                elif that[0] == "other":
                    self.bad.setdefault(here, why)
                elif test:
                    self.tested.add(here)

    # -- every use --

    def statement(self, statement):
        if statement.kind == "declare":
            for local, _, value in statement.names:
                if value is not None:
                    self.relate(self.what(name(local)), self.what(value), written(value))
                    self.look(value, True)
        elif statement.kind == "return" and statement.expressions:
            value = statement.expressions[0]
            if (self.unit.name, None) in self.words:
                self.relate(("place", (self.unit.name, None)), self.what(value), "returns " + written(value))
                self.look(value, True)
            else:
                self.look(value, False)
        else:
            for node in statement.expressions:
                self.look(node, statement.kind == "expression")

    def look(self, node, known):
        """'known': what is done with the value has been told"""
        inner = bare(node)
        what = self.what(inner)
        if what[0] == "place" and not known:
            self.bad.setdefault(self.root(what[1]), "a number of " + self.unit.name)
        if inner.kind == "assign" and inner.value == "=":
            left, right = inner.parts
            self.relate(self.what(left), self.what(right), written(inner))
            self.look(left, True)
            self.look(right, True)
        elif inner.kind == "assign" and inner.value in ("+=", "-=") and self.what(inner.parts[0])[0] == "place":
            self.steps[self.root(self.what(inner.parts[0])[1])].append(inner.parts[1])
            self.look(inner.parts[0], True)
            self.look(inner.parts[1], False)
        elif inner.kind == "binary" and inner.value in SAME + ORDER:
            self.relate(*(self.what(part) for part in inner.parts), written(inner), True,
                        inner.value if inner.value in ORDER else None)
            for part in inner.parts:
                self.look(part, True)
        elif inner.kind == "call":
            function = called(inner)
            macro = self.program.records.get(function)
            if macro:
                self.relate(self.what(inner.parts[1]), ("record", macro, None), written(inner))
                self.look(inner.parts[1], True)
                return
            takes = self.program.facts.takes.get(function, ()) if function in self.program.units else ()
            for at, part in enumerate(inner.parts[1:]):
                if at < len(takes) and takes[at] == (WORD, 0):
                    param = self.program.units[function].function.params[at][2]
                    self.relate(("place", (function, param)), self.what(part), written(inner))
                    self.look(part, True)
                else:
                    self.look(part, False)
            if function is None:
                self.look(inner.parts[0], False)
        elif inner.kind == "name":
            if (inner.value, None) in self.words:
                self.bad.setdefault(self.root((inner.value, None)), "its address is taken")
        elif what[0] != "place" or inner.kind not in ("member", "binary"):
            for part in inner.parts:
                self.look(part, inner.kind == "member" and part.kind == "member")
        else:
            node = inner
            if node.kind == "binary":
                self.look(node.parts[1], False)
                node = bare(node.parts[0])
            while node.kind == "member" and node.value.startswith("."):
                node = bare(node.parts[0])
            for part in node.parts if node.kind == "member" else ():
                self.look(part, False)

    # -- what was found --

    def pointers(self):
        """{a place's node: the structure it points at}, and why each of those that lead to a record is none"""
        found, why = {}, {}
        members = defaultdict(set)
        for node in {*self.words, *self.up, *self.kinds, *self.bad, *self.starts}:
            members[self.root(node)].add(node)
        for root, nodes in members.items():
            kinds = self.kinds.get(root, set())
            if not kinds:
                continue
            reason = self.bad.get(root)
            if not reason and len(kinds) > 1:
                reason = "records of " + " and ".join(sorted(kinds))
            if not reason:
                kind, = kinds
                reason = next((f"the place of ram.{start}" for start, more, order in self.starts.get(root, ())
                               if self.program.record_at(kind, start, more, order) is None), None) \
                    or next(("a step of " + written(step) for step in self.steps.get(root, ())
                             if parted(step, self.program.size(kind)) is None), None)
                if not reason and root in self.tested and not all(
                        self.program.nulls.never(node) for node in self.given.get(root, ())):
                    reason = "a pointer to nothing, and a test of it"
            for node in nodes:
                if reason:
                    why[node] = reason
                else:
                    found[node] = kind
        return found, why


# ---- pointers that lead somewhere ----

class Nulls:
    """Which pointers may be NULL where they are read: a link's 0 is the place 0, and is not NULL"""

    def __init__(self, program):
        self.program = program
        self.spots, self.uses, self.calls = {}, {}, None
        self.assigned = {}               # what a variable is set to, by where it is
        self.safe = set()                # the pointers whose place is compared, those that are never NULL
        self.kept = []                   # (their nodes, so that no other takes their id)

    def compare(self):
        """Looks at every place of a record that is compared, before the C is changed"""
        for unit in self.program.units.values():
            for statement in unit.statements():
                for expression in statement.expressions:
                    for node in expression.walk():
                        if node.kind == "binary" and node.value in SAME:
                            for part in map(bare, node.parts):
                                if called(part) == "ADDRESS" and self.never(part.parts[1]):
                                    self.safe.add(id(part))
                                    self.kept.append(part)

    def of(self, unit):
        """What reaches each read of the function's variables, its pointers too"""
        if unit.name not in self.spots:
            look = Pointers(unit.function)
            look.look()
            reached = defaultdict(list)
            for definition, uses in look.reached.uses.items():
                for atom, place in uses:
                    reached[atom.index, place].append(definition)
            self.spots[unit.name] = look, reached
            for statement in unit.statements():
                for one in [*statement.expressions, *(each for first in statement.other if statement.kind == "for"
                                                      for each in first.expressions)]:
                    self.assigned.update((id(node.parts[0]), node.parts[1]) for node in one.walk() if node.kind == "assign")
            for atom in look.way.atoms:
                for place, event in enumerate(atom.events):
                    if event[0] == "use":
                        self.uses[id(event[2].node)] = unit, atom, place
        return self.spots[unit.name]

    def never(self, node, seen=frozenset()):
        """True if the pointer an expression is, read where it is, is never NULL"""
        node = bare(node)
        if node.kind == "unary" and node.value == "&":
            return True
        if node.kind == "call":
            function = called(node)
            if function == "AFTER":
                return self.never(node.parts[1], seen)
            if function in self.program.records or function and function.endswith("_NUMBER"):
                return True
            return self.answers(function, seen)
        if node.kind == "ternary":
            return all(self.never(part, seen) for part in node.parts[1:])
        if node.kind != "name" or node.value == "NULL":
            return False
        if id(node) not in self.uses:
            for unit in self.program.units.values():
                if unit.name not in self.spots:
                    self.of(unit)
        if id(node) not in self.uses:
            return False
        unit, atom, place = self.uses[id(node)]
        look, reached = self.spots[unit.name]
        return all(self.gives(unit, look, reached, one, node.value, seen) for one in reached[atom.index, place])

    def gives(self, unit, look, reached, definition, variable, seen):
        """True if what a definition leaves in a variable is never NULL"""
        mark = unit.name, definition
        if mark in seen:
            return True                  # (round a loop: what comes from elsewhere tells)
        seen = seen | {mark}
        atom, place = look.reached.definitions[definition]
        event = atom.events[place]
        if atom.statement is None and atom.index == 0:
            return self.handed(unit, variable, seen)
        if event[0] == "both":
            if len(event) < 5:
                return False
            # (handed to be written: what it held, or what the function puts there)
            _, _, _, one, at = event
            return self.leaves(called(one), at, seen) and (self.always(called(one), at) or all(
                self.gives(unit, look, reached, other, variable, seen) for other in reached.get((atom.index, place), ())))
        if len(event) < 3:
            value = next(value for local, _, value in atom.statement.names if local == variable)
        else:
            value = self.assigned.get(id(event[2]))
        return value is not None and self.never(value, seen)

    def sites(self):
        if self.calls is None:
            self.calls = defaultdict(list)
            for unit in self.program.units.values():
                for statement in unit.statements():
                    for expression in statement.expressions:
                        for node in expression.walk():
                            if node.kind == "call" and called(node):
                                self.calls[called(node)].append(node)
        return self.calls

    def handed(self, unit, param, seen):
        at = [each[2] for each in unit.function.params].index(param)
        calls = self.sites().get(unit.name, ())
        return bool(calls) and all(self.never(node.parts[at + 1], seen) for node in calls)

    def answers(self, function, seen):
        unit = self.program.units.get(function)
        if unit is None or ("result", function) in seen:
            return unit is not None
        self.of(unit)
        return all(self.never(statement.expressions[0], seen | {("result", function)})
                   for statement in unit.statements() if statement.kind == "return" and statement.expressions)

    def always(self, function, at):
        """True if a function puts something in what its parameter points at before it can end"""
        unit = self.program.units[function]
        param = unit.function.params[at][2]
        for statement in unit.function.body:
            node = statement.expressions[0] if statement.kind == "expression" else None
            if node is not None and node.kind == "assign" and written(node.parts[0]) == "*" + param:
                return True
            if any(inner.kind == "return" for inner in statement.walk()):
                return False
        return False

    def leaves(self, function, at, seen):
        """True if a function puts no NULL in what its parameter points at"""
        unit = self.program.units.get(function)
        if unit is None or ("leaves", function, at) in seen:
            return unit is not None
        self.of(unit)
        seen = seen | {("leaves", function, at)}
        param = unit.function.params[at][2]
        for statement in unit.statements():
            for expression in statement.expressions:
                for node in expression.walk():
                    if node.kind == "assign" and node.parts[0].kind == "unary" and node.parts[0].value == "*" \
                            and bare(node.parts[0].parts[0]).value == param and not self.never(node.parts[1], seen):
                        return False
                    if node.kind == "call" and any(bare(part).value == param for part in node.parts[1:]) and not \
                            self.leaves(called(node), [bare(part).value for part in node.parts[1:]].index(param), seen):
                        return False
        return True


class Pointers(Locals):
    """The function's variables, its pointers too"""

    def look(self):
        self.variables = {param: copies.Variable(param, kind, True) for kind, _, param, _, _ in self.function.params}
        for statement in self.function.body:
            for local, _, _ in statement.names if statement.kind == "declare" else ():
                self.variables[local] = copies.Variable(local, statement.type, False)
        self.way = copies.Way(self.function, self.variables)
        self.reached = copies.Reached(self.way)


# ---- the program ----

class Program:
    def __init__(self, texts, prototypes, parts, opened, rules):
        self.rules, self.prototypes = rules, prototypes
        self.units, self.keys = {}, {}
        for key, text in texts.items():
            unit = Unit(text)
            self.units[unit.name], self.keys[unit.name] = unit, key
        self.count, self.left = Counter(), Counter()
        self.ruled()
        self.facts = loops.Facts(self.prototypes, parts, opened)
        tables = {table: kind.split()[-1] for table, (_, _, kind, _) in parts.pointers.items() if kind.startswith("struct ")}
        self.facts.tables.update({table: f"struct {kind}" for table, kind in tables.items()})
        self.records = {macro: kind.split()[-1] for macro, kind in self.facts.macros.items() if not kind.startswith("const")}
        self.types = {name: loops.Types(self.facts, unit.function) for name, unit in self.units.items()}
        self.links = Links(self.facts, opened, rules, tables)
        self.arrays = rules.get("ARRAYS", {})
        self.nulls = Nulls(self)
        self.numbered, self.counted, self.nones, self.cleared = set(), set(), set(), set()
        self.tests = {tuple(text.split(".", 1)): test for text, test in rules.get("TESTS", {}).items()}
        self.groups = rules.get("GROUPS", {})
        self.asked, self.grouped = set(), set()

    def ruled(self):
        """The game's rules by function, done to the C as it comes: "HEADS" ({function: {parameter: as it is declared}})
        and "FUNCTIONS" ({function: [(old, new, why[, times])]})"""
        problems = []
        for function, heads in self.rules.get("HEADS", {}).items():
            unit = self.units[function]
            old = unit.head.rstrip("\n").rsplit("\n", 1)[-1]
            new = old
            for at, (kind, stars, param, *rest) in enumerate(unit.function.params):
                if param in heads:
                    new = new.replace(f"{kind} {'*' * stars}{param}", heads[param])
                    base, many, one = re.fullmatch(r"(.*?) (\**)(\w+)", heads[param]).groups()
                    unit.function.params[at] = (base, len(many), one, *rest)
            if new == old or not any(old + ";" in one for one in self.prototypes):
                problems.append(f"{function}: its head is not as its rule says")
                continue
            unit.set_head(old + "\n", new + "\n")
            unit.changed = True
            self.prototypes = [one.replace(old + ";", new + ";") for one in self.prototypes]
        for function, some in self.rules.get("FUNCTIONS", {}).items():
            if function not in self.units:
                problems.append(f"no function named {function}")
                continue
            unit = self.units[function]
            rewriting = Rewriting(unit.function)
            for rule in (Rule(*one) for one in some):
                times = rewriting.apply(rule)
                if times != (rule.times or 1):
                    problems.append(f"{function}: {times} times, not {rule.times or 1}, what its rule says: {rule.old!r}")
                self.count["rules"] += times
            unit.tidy()
        if problems:
            raise LinkError("links:\n  " + "\n  ".join(problems))

    def named(self):
        """Every name the C has of its own: the functions', and those of their variables"""
        return {one for unit in self.units.values() for one in (
            unit.name, *(param for _, _, param, *_ in unit.function.params),
            *(local for statement in unit.statements() if statement.kind == "declare" for local, *_ in statement.names))}

    def record_at(self, kind, start, more=None, order=None):
        """Which record of the array of 'kind' is where a variable of the work RAM is, 'more' bytes on: its number, or an
        expression; None where it is none. With 'order', the first one the place is not before (a limit: the end too)"""
        if kind not in self.arrays or self.arrays[kind][0] not in self.links.address:
            return None
        first, many, _ = self.arrays[kind]
        size, value = self.size(kind), 0 if more is None else number_of(more)
        at = self.links.address[start] - self.links.address[first] + (value or 0)
        if value is None:
            return parted(more, size) if at == 0 else None
        if order in (">", "<="):
            at += 1                      # (after the last byte of one: from the next on)
        if order:
            at += -at % size
        return number(at // size) if at % size == 0 and 0 <= at // size < many + bool(order) else None

    def size(self, kind):
        return max(start + long for start, long, *_ in self.facts.structs[f"struct {kind}"].values())


# ---- the C with its pointers ----

class Writer:
    """One function's C, each link followed and set by name, each place that is a pointer one"""

    def __init__(self, program, unit, places):
        self.program, self.unit, self.places = program, unit, places
        self.facts, self.links, self.types = program.facts, program.links, program.types[unit.name]
        self.count = Counter()

    # -- what an expression of 16 bits is as a pointer --

    def kind(self, node):
        """The structure an expression is the place of a record of, or None"""
        node = bare(node)
        function = called(node)
        if function == "ADDRESS":
            return record_of(self.types.type(node.parts[1]))
        if node.kind == "name":
            return self.places.get((self.unit.name, node.value))
        if function:
            return self.places.get((function, None))
        link = self.links.of(node, self.types) if node.kind == "member" else None
        return link[0].pointee if link else None

    def pointer(self, node, kind):
        """The pointer that says what an expression of 16 bits does, to a record of 'kind'; None where there is none"""
        node = bare(node)
        if number_of(node) == 0:
            return self.none(kind)
        if self.kind(node) == kind:
            if called(node) == "ADDRESS":
                return bare(node.parts[1])
            if node.kind == "member":
                link, record = self.links.of(node, self.types)
                return self.follow(link, record)
            return node
        more = None
        if node.kind == "binary" and node.value == "+" and called(bare(node.parts[0])) == "ADDRESS":
            node, more = bare(node.parts[0]), node.parts[1]
            if self.kind(node) == kind:
                on = parted(more, self.program.size(kind))
                return call("AFTER", bare(node.parts[1]), plain(on)) if on is not None else None
        elif node.kind == "binary" and node.value == "+" and self.kind(node.parts[0]) == kind:
            on = parted(node.parts[1], self.program.size(kind))
            return call("AFTER", self.pointer(node.parts[0], kind), plain(on)) if on is not None else None
        start = self.start(node)
        at = self.program.record_at(kind, start, more) if start else None
        return self.numbered_one(kind, at) if at is not None else None

    def start(self, node):
        """The variable of the work RAM whose place an expression is, or None"""
        node = bare(node)
        if called(node) == "ADDRESS" and node.parts[1].kind == "unary" and node.parts[1].value == "&":
            key = self.links.key(node.parts[1].parts[0], self.types)
            return key[0][1] if key and key[0][0] is None else None
        return None

    def numbered_one(self, kind, at):
        if f"struct {kind}" not in self.facts.arrays:
            self.program.numbered.add(kind)
        if number_of(at) is not None:
            at = Expression("number", str(number_of(at)), [], 0, 0)
        return call(f"{kind.upper()}_NUMBER", at)

    def none(self, kind):
        self.program.nones.add(kind)
        return name(f"NO_{kind.upper()}")

    def follow(self, link, record):
        link.followed += 1
        self.count["followed"] += 1
        return call(link.get, *([record] if record is not None else []))

    # -- the C --

    def run(self):
        for statement in self.unit.statements():
            if statement.kind == "for":
                self.stepped(statement)
        for statement in self.unit.statements():
            if statement.kind == "declare":
                for _, _, value in statement.names:
                    if value is not None:
                        self.visit(value)
                continue
            for node in statement.expressions:
                self.visit(node)
                if statement.kind == "expression":
                    self.stored(node)
            if statement.kind == "return" and statement.expressions and (self.unit.name, None) in self.places:
                self.turn(statement.expressions[0], self.places[self.unit.name, None])
        self.known(self.unit.function.body)
        self.declare()
        if self.count:
            self.unit.changed = True

    def turn(self, node, kind):
        """An expression of 16 bits that is given where a pointer is wanted"""
        found = self.pointer(node, kind)
        if found is None:
            raise LinkError(f"{self.unit.name}: no pointer to a record of {kind}: {written(node)}")
        if found is not bare(node):
            put(node, found)
            self.count["pointers"] += 1

    def visit(self, node):
        for part in node.parts:
            self.visit(part)
        function = called(node)
        if function in self.program.records:
            kind = self.program.records[function]
            found = self.pointer(node.parts[1], kind)
            if found is None and kind in self.program.arrays and written(node.parts[1]) == self.program.arrays[kind][0]:
                found = self.numbered_one(kind, number(0))        # (an array that starts at a place with a name)
            if found is not None and not (number_of(node.parts[1]) == 0):
                put(node, found)
                self.count["made"] += 1
        elif function in self.program.units:
            for at, part in enumerate(node.parts[1:]):
                param = self.program.units[function].function.params[at][2]
                if (function, param) in self.places:
                    self.turn(part, self.places[function, param])
        elif function == "AFTER" and (called(bare(node.parts[1])) or "").endswith("_NUMBER"):
            inner = bare(node.parts[1])
            one, more = number_of(inner.parts[1]), number_of(node.parts[2])
            if one == 0 or one is not None and more is not None:
                put(node, call(called(inner), node.parts[2] if more is None else Expression("number", str(one + more), [], 0, 0)))
                self.count["numbered"] += 1
        elif function == "fill_words" and called(bare(node.parts[1])) == "ADDRESS" and number_of(node.parts[2]) == 0:
            kind = self.kind(node.parts[1])
            if kind and number_of(node.parts[3]) == self.program.size(kind) // 2:
                self.program.cleared.add(kind)
                put(node, call(f"clear_{kind}", bare(node.parts[1]).parts[1]))
                self.count["cleared"] += 1
        elif node.kind == "binary" and node.value in SAME:
            self.tested(node) or self.compared(node)
        elif node.kind == "binary" and node.value in ORDER:
            self.ordered(node)
        elif node.kind == "binary" and node.value in ("&&", "||"):
            self.among(node)

    def tested(self, node):
        """"(player->held >> 8) != 0u" of a link that may hold another thing: "holds_object(player)\""""
        left, right = map(bare, node.parts)
        if left.kind != "binary" or left.value != ">>" or number_of(left.parts[1]) != 8 or number_of(right) != 0:
            return False
        found = self.links.of(left.parts[0], self.types)
        test = found and self.program.tests.get((found[0].record, found[0].path))
        if not test:
            return False
        asked = call(test[0], found[1])
        put(node, asked if node.value == "!=" else Expression("unary", "!", [asked], 0, 0))
        self.program.asked.add((found[0].record, found[0].path))
        self.count["tested"] += 1
        return True

    def among(self, node):
        """"object_number(x) >= 14 && object_number(x) < 22", or its contrary: "is_enemy(x)\""""
        bounds = []
        for part in map(bare, node.parts):
            kind = (called(bare(part.parts[0])) or "")[:-7] if part.kind == "binary" and part.value in ORDER else None
            at = number_of(part.parts[1]) if kind in self.program.counted else None
            if at is None:
                return
            mark, at = {">": (">=", at + 1), "<=": ("<", at + 1)}.get(part.value, (part.value, at))
            bounds.append((kind, mark, at, written(part.parts[0]), bare(part.parts[0]).parts[1]))
        (kind, mark, first, one, record), (_, other, end, another, _) = bounds
        inside = node.value == "&&"
        if one != another or record.kind != "name" or (mark, other) != ((">=", "<") if inside else ("<", ">=")):
            return
        group = next((name for name, (some, start, last, _) in self.program.groups.items()
                      if (some, start, last) == (kind, first, end)), None)
        if group:
            self.program.grouped.add(group)
            put(node, call(group, record) if inside else Expression("unary", "!", [call(group, record)], 0, 0))
            self.count["grouped"] += 1

    def known(self, statements):
        """"held = held_of(player); if (held != NO_OBJECT && holds_object(player))": the second test tells the first too"""
        tests = {test[0]: key for key, test in self.program.tests.items()}
        for before, statement in zip([None, *statements], statements):
            self.known(statement.body)
            self.known(statement.other)
            node = before.expressions[0] if before is not None and before.kind == "expression" else None
            if statement.kind != "if" or node is None or node.kind != "assign" or node.value != "=":
                continue
            test = bare(statement.expressions[0])
            if test.kind != "binary" or test.value not in ("&&", "||"):
                continue
            first, second = map(bare, test.parts)
            asked = second if test.value == "&&" else bare(second.parts[0]) if (second.kind, second.value) == ("unary", "!") else None
            key = tests.get(called(asked)) if asked is not None else None
            link = self.links.found.get(key)
            if link and first.kind == "binary" and first.value == ("!=" if test.value == "&&" else "==") \
                    and written(first.parts[0]) == written(node.parts[0]) and node.parts[0].kind == "name" \
                    and written(first.parts[1]) == f"NO_{link.pointee.upper()}" \
                    and written(node.parts[1]) == written(call(link.get, asked.parts[1])):
                put(test, second)
                self.count["known"] += 1

    def compared(self, node):
        kinds = {self.kind(part) for part in node.parts} - {None}
        if len(kinds) != 1:
            return
        kind, = kinds
        if any(called(part) == "ADDRESS" and id(part) not in self.program.nulls.safe for part in map(bare, node.parts)):
            self.program.left["compared with a pointer that may be NULL: " + self.unit.name] += 1
            return
        if any(self.kind(part) is None and number_of(part) != 0 for part in node.parts):
            return
        node.parts = [self.pointer(part, kind) for part in node.parts]
        self.count["compared"] += 1

    def ordered(self, node):
        """The place of a record compared with one of an array's: its number"""
        left, right = map(bare, node.parts)
        mark = node.value
        if self.limit(right, mark, None) is None:
            left, right, mark = right, left, {"<": ">", ">": "<", "<=": ">=", ">=": "<="}[mark]
        kind = self.kind(left)
        limit = self.limit(right, mark, kind) if kind and self.limit(left, mark, None) is None else None
        if limit is None:
            return
        mark, at = limit
        self.program.counted.add(kind)
        node.value, node.parts = mark, [call(f"{kind}_number", self.pointer(left, kind)),
                                        Expression("number", str(at), [], 0, 0)]
        self.count["compared"] += 1

    def limit(self, node, mark, kind):
        """(the mark, the number) a place is compared with, where it is one of an array's records or what ends it"""
        found = self.numbered(node)
        if found:
            return (mark, found[1]) if kind in (None, found[0]) else None
        more = None
        if node.kind == "binary" and node.value == "+":
            node, more = bare(node.parts[0]), node.parts[1]
        start = self.start(node)
        if start is None or kind is None:
            return True if start else None
        at = self.program.record_at(kind, start, more, mark)
        return ({">": ">=", "<=": "<"}.get(mark, mark), number_of(at)) if at is not None else None

    def numbered(self, node):
        """(the structure, which one) of the place of a record of an array"""
        if called(node) == "ADDRESS" and (called(bare(node.parts[1])) or "").endswith("_NUMBER"):
            at = number_of(bare(node.parts[1]).parts[1])
            return (called(bare(node.parts[1]))[:-7].lower(), at) if at is not None else None
        return None

    def stored(self, node):
        """A link that is set, or a variable that is a pointer now; "+=" of bytes is so many records on"""
        if node.kind != "assign" or node.value not in ("=", "+=", "-="):
            return
        left, right = node.parts
        found = self.links.of(left, self.types) if bare(left).kind == "member" else None
        kind = found[0].pointee if found else self.places.get((self.unit.name, left.value)) if left.kind == "name" else None
        if kind is None:
            return
        if node.value != "=":
            on = parted(right, self.program.size(kind))
            if on is None:
                return                   # (a link's; of a variable that is a pointer now there is none)
            pointer = call("AFTER", self.pointer(left, kind), plain(on) if node.value == "+=" else negative(on))
        else:
            pointer = self.pointer(right, kind)
        if found is None:
            if pointer is None:
                raise LinkError(f"{self.unit.name}: no pointer to a record of {kind}: {written(right)}")
            node.value, node.parts = "=", [left, pointer]
            self.count["pointers"] += 1
        elif pointer is not None:
            link, record = found
            put(node, call(link.set, *([record] if record is not None else []), pointer))
            link.given += 1
            self.count["set"] += 1

    def stepped(self, statement):
        """"for (x = X_NUMBER(1); ADDRESS(x) < ADDRESS(X_NUMBER(9)); x = AFTER(x, 1))": until it is number 9"""
        if not statement.other or len(statement.expressions) != 2:
            return
        first, (test, step) = statement.other[0], statement.expressions
        test = bare(test)
        if first.kind != "expression" or test.kind != "binary" or test.value != "<":
            return
        start, (left, right) = first.expressions[0], map(bare, test.parts)
        end = self.numbered(right)
        if end is None or called(left) != "ADDRESS" or bare(left.parts[1]).kind != "name" or start.kind != "assign":
            return
        variable = bare(left.parts[1]).value
        begin = self.numbered(call("ADDRESS", start.parts[1]))
        if written(start.parts[0]) != variable or begin is None or begin[0] != end[0] or begin[1] > end[1] \
                or written(step) != f"{variable} = AFTER({variable}, 1)":
            return
        for inner in statement.body:
            for one in inner.walk():
                for node in one.expressions:
                    for part in node.walk():
                        if (part.kind == "assign" or part.kind == "unary" and part.value == "&") \
                                and written(part.parts[0]) == variable:
                            return
        test.value, test.parts = "!=", [left.parts[1], right.parts[1]]
        self.count["compared"] += 1

    # -- its variables --

    def declare(self):
        """The function's head and variables, those that are pointers as such"""
        unit = self.unit
        for at, (kind, stars, param, start, end) in enumerate(unit.function.params):
            pointee = self.places.get((unit.name, param))
            if pointee:
                unit.set_head(f"{WORD} {param}", f"struct {pointee} *{param}")
                unit.function.params[at] = (f"struct {pointee}", 1, param, start, end)
                self.count["pointers"] += 1
        if (unit.name, None) in self.places:
            pointee = self.places[unit.name, None]
            unit.set_head(f"{WORD} {unit.name}(", f"struct {pointee} *{unit.name}(")
            self.count["pointers"] += 1
        body, moved = [], {}
        for statement in unit.function.body:
            if statement.kind == "declare":
                stay = []
                for local, stars, value in statement.names:
                    pointee = None if stars else self.places.get((unit.name, local))
                    if pointee:
                        moved.setdefault(pointee, []).append(local)
                    else:
                        stay.append((local, stars, value))
                if len(stay) != len(statement.names):
                    statement.names = stay
                    statement.expressions = [value for *_, value in stay if value is not None]
                if not stay:
                    continue
            body.append(statement)
        for pointee, names in moved.items():
            one = next((each for each in body if each.kind == "declare" and each.type == f"struct {pointee}"), None)
            if one is None:
                one = Statement("declare", 0)
                one.type = f"struct {pointee}"
                body.insert(0, one)
            for local in names:
                one.names.append((local, 1, name("NULL")))
                one.expressions.append(name("NULL"))
                self.count["pointers"] += 1
        unit.function.body = body


# ---- what the header says ----

class Declarations:
    """The work RAM's declarations, and after them the functions of the links"""

    def __init__(self, declarations, lines):
        self.declarations, self.lines = declarations, lines

    def __call__(self):
        return [*self.declarations(), *self.lines]


def header(program):
    """ram.h's lines for the links the C follows and sets: only what it calls; and those functions' prototypes"""
    calls, names = set(), set()
    for unit in program.units.values():
        if unit.changed:
            for statement in unit.statements():
                for expression in [*statement.expressions, *(value for *_, value in statement.names if value is not None)] \
                        if statement.kind == "declare" else statement.expressions:
                    for node in expression.walk():
                        if called(node):
                            calls.add(called(node))
                        elif node.kind == "name":
                            names.add(node.value)
    calls |= {f"{program.groups[group][0]}_number" for group in program.grouped}
    lines, heads = ["", *HEADER.strip("\n").split("\n"), ""], []
    lines += [f"#define NO_{kind.upper()} {kind.upper()}(0u)" for kind in sorted(program.nones) if f"NO_{kind.upper()}" in names]
    counted = {kind for kind in program.counted if f"{kind}_number" in calls}
    for kind in sorted(program.numbered):
        if f"{kind.upper()}_NUMBER" in calls or kind in counted:
            first, many, what = program.arrays[kind]
            first = f"ADDRESS(&ram.{first})" if first in program.facts.ram else first
            lines.append(f"#define {kind.upper()}_NUMBER(n) AFTER({kind.upper()}({first}), (n))    /* {what} */")

    def function(result, title, params, body, why=None):
        heads.append(f"{result}{title}({params});")
        lines.extend(["", *([f"/* {why} */"] if why else []), f"static inline {result}{title}({params})", "{", *body, "}"])

    for kind in sorted(counted):
        function("int ", f"{kind}_number", f"const struct {kind} *{kind}", [
            f"\tconst uint16_t place = ADDRESS({kind}), first = ADDRESS({kind.upper()}_NUMBER(0));", "",
            f"\treturn place < first ? -1 : (place - first) / (int)sizeof *{kind};"],
            "Which one of theirs a record is, from 0; -1 of one before them")
    for group in sorted(program.grouped):
        kind, first, end, why = program.groups[group]
        function("int ", group, f"const struct {kind} *{kind}", [
            f"\treturn {kind}_number({kind}) >= {first} && {kind}_number({kind}) < {end};"], why)
    for kind in sorted(program.cleared):
        function("void ", f"clear_{kind}", f"struct {kind} *{kind}", [
            f"\tfill_words(ADDRESS({kind}), 0u, 0x{program.size(kind) // 2:X}u);"], "The whole record to 0")
    for key in sorted(program.asked):
        test, why = program.tests[key]
        function("int ", test, f"const struct {key[0]} *{key[0]}", [f"\treturn ({key[0]}->{key[1]} >> 8) != 0u;"], why)
    for link in sorted(program.links.found.values(), key=lambda one: (one.record or "", one.path)):
        field = f"{link.record}->{link.path}" if link.record else f"ram.{link.path}"
        own = f"struct {link.record} *{link.record}" if link.record else ""
        if link.get in calls:
            function(f"struct {link.pointee} *", link.get, f"const {own}" if own else "void", [
                f"\treturn {link.pointee.upper()}({field});"])
        if link.set in calls:
            to = "to" if link.pointee == link.record or link.pointee in link.path else link.pointee
            function("void ", link.set, f"{own + ', ' if own else ''}const struct {link.pointee} *{to}", [
                f"\t{field} = ADDRESS({to});"])
    return lines, heads


HEADER = """
/* ---- links: a record that holds where another one is ----
   The game keeps a link as the 16-bit place of the record, which its state has byte for byte, and only what is here knows:
   X_of(record) is the record a link leads to, set_X(record, other) makes it lead to another. A link to none is 0, a place
   as any other to the game, which follows it now and then: NO_X, and not NULL. */
"""


def tidy(texts, prototypes, parts, opened, said, report=print):
    """The program's C and prototypes ({entry: text}), changed; see plainer.py"""
    program = Program(texts, prototypes, parts, opened, said)
    asked = Places(program)
    places, why = asked.pointers()
    fields = {node[1:]: kind for node, kind in places.items() if node[0] == "field"}
    for (record, path), kind in fields.items():
        program.links.add(record, path, kind)
    taken = set(re.findall(r"\w+", "\n".join([*parts.layouts(), *parts.numbers, *opened.structure.declarations(), *prototypes])))
    taken = {one for one in taken if one not in program.facts.ram} | program.named()
    program.links.name_all(taken)
    for link in program.links.found.values():
        program.facts.gives[link.get] = f"struct {link.pointee}", 1
    # (what may be NULL is asked of the C as it was)
    program.nulls.compare()
    done, total = dict(texts), Counter()
    for key, unit in program.keys.items():
        unit = program.units[key]
        writer = Writer(program, unit, places)
        writer.run()
        total.update(writer.count)
        if unit.changed:
            done[program.keys[key]] = unit.text()
    for kind, some, used in (("TESTS", program.tests, program.asked), ("GROUPS", program.groups, program.grouped)):
        for one in set(some) - used:
            raise LinkError(f"links: {kind}: nothing in the C is {one}")
    lines, parts.links = header(program)     # (the prototypes for the steps after this one: loops.Facts)
    opened.structure.declarations = Declarations(opened.structure.declarations, lines)
    made = [prototype_of(line, places) for line in program.prototypes]
    total.update(program.count)
    report(f"links: {dict(total)}; {sum(1 for one in program.links.found.values() if one.followed or one.given)} links")
    reasons = defaultdict(list)
    for node, reason in why.items():
        if node[0] != "field" or node[1:] not in program.links.found:
            reasons[reason].append(".".join(one or "its result" for one in node))
    for reason, some in sorted(reasons.items(), key=lambda pair: (-len(pair[1]), pair[0])):
        report(f"  left as a place, by \"{reason}\": {', '.join(sorted(some)[:3])}{f' and {len(some) - 3} more' if len(some) > 3 else ''}")
    for one, many in program.left.items():
        report(f"  left: {one} ({many})")
    return done, made


def prototype_of(text, places):
    """A prototype with the parameters and the result that are pointers now"""
    found = re.search(r"^\w.*?\b(\w+)\(.*\);$", text, re.M)
    if not found:
        return text
    function = found[1]
    if (function, None) in places:
        text = text.replace(f"{WORD} {function}(", f"struct {places[function, None]} *{function}(", 1)
    for (one, *param), kind in places.items():
        if one == function and param != [None]:
            text = text.replace(f"{WORD} {param[0]}", f"struct {kind} *{param[0]}", 1)
    return text
