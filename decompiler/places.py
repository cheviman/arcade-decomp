# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        places.py
Description: the places the C still has as numbers: of the screen, of the settings, of the objects, of the data
Version:     0.2.0
Created:     30-12-2026
Modified:    30-12-2026
Author:      Sebastian Toyos

A program for a small computer knows what it works with by its place: a tile of the screen, a record of the memory, a list
of its data. The passes before this one read and write through names; what is left is the number itself, put in a variable,
stepped, compared, handed to a routine. What a number is a place of is told by where it goes: this step works out the kind
of every variable of the program (a tile's place, a tile's colour's, a setting's...), from the routines that take one and
through what the variables are set to, handed to and compared with, and says each number that meets one as a person would.

  - functions   the game's rules for what no general step can tell, as leftovers.py's; first of all
  - by name     the place of some data, or of a record, handed to what takes a pointer now is the pointer; none at place 0
  - handed      a place of the program's data every caller hands a routine, the same one, is the routine's own
  - data        a place of the data put in a field of the state is data_place() of the data's name, which the game loads
  - rebased     a variable whose every use adds the step between two kinds starts there
  - kinds       the numbers, by the kind of what they meet
  - named       the parameters of a kind that has a name of its own, by it

The game's file gives ('said'):

  FUNCTIONS   {function: [(old, new, why[, times])]}
  HEADS       {function: {a parameter: what it is now, None: out; "return": the type of its result}}
  KINDS       {kind: {"first", "end": the numbers that are places of it; "form": what says one (a function of the number,
              None: as it is); "names": {a name that is one: what says it}; "row": (name, size) of a step to the next row; "all": (name, size) of a bigger one;
              "to": (another kind, the step from this one to it, its name)}}
  TAKES       {function or macro: {argument: kind}}
  FIELDS      {field of a record: kind} (the variables of the memory are worked out as the others)
  VARIABLES   {function: {variable: kind}}
  BASES       {expression: kind}, and RECORDS {structure: kind} of ADDRESS(a pointer to one), MACROS {what gives the
              pointer to a record at a place: its structure}
  DATA        {field: the type of its data}, and LOADED {data: its type} the rules' own
  NAMES       {kind: the name of a parameter or a variable that is only handed on as one}
  NUMBERS     [the lines of the header its names need], a "#define" each, with the comment before it
"""
import re
from collections import Counter

from . import copies
from .board_calls import Rewriting, Rule, expression_of
from .c_text import Expression, Statement
from .copies import bare, number_of, said as written
from .leftovers import Unit

WORDS = {"uint16_t", "uint32_t"}
SAME = {"uint16_t", "int16_t", "uint32_t"}        # (a place through one of these casts is the place)
COMPARED = {"==", "!=", "<", ">", "<=", ">="}
STEP = "+"                                        # (KIND + STEP: what is added to a place of the kind)
SMALL = {"uint8_t", "int8_t"}
LOOSE = {"binary", "ternary", "assign"}


class PlaceError(SystemExit):
    pass


def a_place(kind):
    """True of the kind of a place, not of none and not of what is added to one"""
    return kind is not None and not kind.endswith(STEP)


def step_of(kind):
    return kind if kind.endswith(STEP) else kind + STEP


def number(value):
    return Expression("number", f"{value}u" if value < 10 else f"0x{value:X}u", [], 0, 0)


def inside(node):
    """An expression as an operand of another"""
    return Expression("paren", None, [node], 0, 0) if node.kind in LOOSE else node


def through(node):
    """What a place is, whatever casts that keep it are around"""
    node = bare(node)
    while node.kind == "cast" and node.value in SAME:
        node = bare(node.parts[0])
    return node


def expressions_of(statement):
    """(where it is kept, its index) of each expression of one statement"""
    if statement.kind == "for" and statement.other and statement.other[0].kind != "declare":
        for at in range(len(statement.other[0].expressions)):
            yield statement.other[0].expressions, at
    if statement.kind != "declare":
        for at in range(len(statement.expressions)):
            yield statement.expressions, at


class Places:
    def __init__(self, texts, prototypes, parts, opened, said):
        self.prototypes, self.parts, self.opened, self.said = prototypes, parts, opened, said
        self.units, self.keys, self.count, self.changed = {}, {}, Counter(), set()
        # (the data the game loads by name whatever this step says)
        self.loaded = {item.name for item in parts.named.tables.values()} | set(
            re.findall(r"^#define (\w+) \(\(const ", "\n".join(parts.layouts()), re.M))
        self.turned = set()                            # (the parameters the game's rules made pointers)
        for key, text in texts.items():
            unit = Unit(text)
            if not unit.same and unit.function.body:
                raise PlaceError(f"PLACES: {unit.name}: not written back as it was")
            self.units[unit.name], self.keys[unit.name] = unit, key
        self.kinds = said.get("KINDS", {})
        self.takes = said.get("TAKES", {})
        self.fields = said.get("FIELDS", {})
        self.bases = {written(expression_of(text)): kind for text, kind in said.get("BASES", {}).items()}
        self.known = {(name, one): kind for name, some in said.get("VARIABLES", {}).items() for one, kind in some.items()}
        self.declared()

    def declared(self):
        self.types = {}
        for name, unit in self.units.items():
            types = {one: (kind, stars) for kind, stars, one, *_ in unit.function.params}
            for statement in unit.statements():
                if statement.kind == "declare":
                    types.update({one: (statement.type, stars) for one, stars, _ in statement.names})
            types.update({"*" + one: (kind, 0) for kind, stars, one, *_ in unit.function.params if stars == 1})
            self.types[name] = types
        self.params = {name: [one[2] for one in unit.function.params] for name, unit in self.units.items()}

    # ---- the game's rules ----

    def rules(self):
        problems = []
        for name, some in self.said.get("FUNCTIONS", {}).items():
            if name not in self.units:
                problems.append(f"no function named {name}")
                continue
            unit = self.units[name]
            rewriting = Rewriting(unit.function)
            for rule in (Rule(*one) for one in some):
                times = rewriting.apply(rule)
                if times != (rule.times or 1):
                    problems.append(f"{name}: {times} times, not {rule.times or 1}, what its rule says: {rule.old!r}")
                self.count["rules"] += times
            problems += [f"{name}: a rule done to what another one wrote: {written(node)}" for statement in unit.statements()
                         for one in statement.expressions for node in one.walk()
                         if node.kind == "assign" and node.value == "=" and written(node.parts[0]) == written(node.parts[1])]
            self.changed.add(name)
        for name, some in self.said.get("HEADS", {}).items():
            unit = self.units[name]
            for old, new in some.items():
                if old == "return":
                    self.head(unit, None, old, new)
                    continue
                self.head(unit, lambda words, old=old, new=new: [new if word == old else word for word in words if word != old or new], old)
            self.turned |= {(name, new.rsplit("*", 1)[1]) for new in some.values() if new and "*" in new}
        if problems:
            raise PlaceError("PLACES:\n  " + "\n  ".join(problems))
        for name in self.said.get("FUNCTIONS", {}):
            self.units[name].tidy()
        self.declared()

    def head(self, unit, change, what, result=None):
        """The function's first line and its prototype with other parameters, or with another type of its result"""
        old = unit.head.rstrip("\n").rsplit("\n", 1)[-1]
        start, words = re.match(r"^(.*)\(([^()]*)\)$", old).groups()
        before = [] if words == "void" else words.split(", ")
        after = change(before) if change else before
        if result is not None:
            start = result + unit.name
            unit.function.type, stars = re.match(r"^(.*?) (\**)$", result + ("" if result.endswith("*") else " ")).groups()
            unit.function.stars = len(stars)
        elif after == before:
            raise PlaceError(f"PLACES: {unit.name}: no parameter {what}")
        new = f"{start}({', '.join(after) or 'void'})"
        unit.set_head(old + "\n", new + "\n")
        if not any(old + ";" in one for one in self.prototypes):
            raise PlaceError(f"PLACES: {unit.name}: no prototype")
        self.prototypes = [one.replace(old + ";", new + ";") for one in self.prototypes]
        params = []
        for word in after:
            kind, stars, name = re.match(r"^(.*?) (\**)(\w+)$", word).groups()
            params.append((kind, len(stars), name, 0, 0))
        unit.function.params = params
        self.changed.add(unit.name)

    # ---- what every caller hands the same ----

    def calls(self):
        """{function: [(caller, call)]}, and the functions something else than a call names"""
        found, other = {name: [] for name in self.units}, set(self.parts.handlers)
        for name, unit in self.units.items():
            for statement in unit.statements():
                for node in (part for one in statement.expressions for part in one.walk()):
                    named = {id(node.parts[0])} if node.kind == "call" else set()
                    if named and node.parts[0].kind == "name" and node.parts[0].value in found:
                        found[node.parts[0].value].append((name, node))
                    other |= {part.value for part in node.parts
                              if part.kind == "name" and part.value in found and id(part) not in named}
        return found, other

    def by_name(self):
        """The place of some data handed to what takes a pointer now: the data, by its name"""
        calls, _ = self.calls()
        for name, some in calls.items():
            for at, (kind, _, one, *_) in enumerate(self.units[name].function.params):
                for caller, call in some if (name, one) in self.turned else ():
                    given = bare(call.parts[at + 1])
                    if given.kind == "name" and given.value.endswith("_ADDRESS"):
                        data = given.value[:-len("_ADDRESS")]
                        self.load(data, kind.removeprefix("const "))
                        call.parts[at + 1] = Expression("name", data, [], 0, 0)
                        self.count["data"] += 1
                    elif not kind.startswith("const ") and (self.kind_of(caller, given) is not None or number_of(given) == 0
                                                            or self.key(caller, given) is not None):
                        call.parts[at + 1] = self.record_at(given, kind)
                    else:
                        continue
                    self.changed.add(caller)

    def record_at(self, given, kind):
        """The pointer to the record of the memory at a place: none at 0, the one it was the place of"""
        if number_of(given) == 0:
            return Expression("name", "NULL", [], 0, 0)
        if given.kind == "call" and written(given.parts[0]) == "ADDRESS":
            return given.parts[1]
        macro = next(one for one, struct in self.said.get("MACROS", {}).items() if struct == kind and one == kind[7:].upper())
        return Expression("call", None, [Expression("name", macro, [], 0, 0), given], 0, 0)

    def none(self):
        """struct object *other = OBJECT(0u), a variable only a routine it is handed to by its address sets: none"""
        for name, unit in self.units.items():
            for statement in unit.statements():
                for at, (one, stars, value) in enumerate(statement.names if statement.kind == "declare" else ()):
                    if stars and value is not None and value.kind == "call" and len(value.parts) == 2 \
                            and written(value.parts[0]) in self.said.get("MACROS", {}) and number_of(value.parts[1]) == 0 \
                            and self.only_filled(unit, one):
                        statement.names[at] = one, stars, Expression("name", "NULL", [], 0, 0)
                        statement.expressions = [have for _, _, have in statement.names if have is not None]
                        self.count["none"] += 1
                        self.changed.add(name)

    @staticmethod
    def only_filled(unit, one):
        nodes = [node for statement in unit.statements() if statement.kind != "declare"
                 for some in statement.expressions for node in some.walk()]
        return sum(node.kind == "name" and node.value == one for node in nodes) \
            == sum(node.kind == "unary" and node.value == "&" and written(bare(node.parts[0])) == one for node in nodes)

    def handed(self):
        while True:
            calls, other = self.calls()
            done = False
            for name, some in calls.items():
                if name in other or not some:
                    continue
                for place, (kind, stars, one, *_) in enumerate(self.units[name].function.params):
                    given = {written(call.parts[place + 1]) for _, call in some}
                    if len(given) != 1 or not (next(iter(given)) in self.loaded | set(self.parts.records) if (name, one) in self.turned
                                               else not stars and kind in WORDS and next(iter(given)).endswith("_ADDRESS")
                                               and re.fullmatch(r"\w+", next(iter(given)))):
                        continue
                    self.own(name, place, one, kind, next(iter(given)))
                    for caller, call in some:
                        del call.parts[place + 1]
                        self.changed.add(caller)
                    self.count["handed"] += 1
                    done = True
                    break
            if not done:
                self.declared()
                return

    def own(self, name, place, one, kind, value):
        """The parameter 'one' is the constant 'value': a variable of the function's own where it is set to another"""
        unit = self.units[name]
        self.head(unit, lambda words: words[:place] + words[place + 1:], one)
        constant = Expression("name", value, [], 0, 0)
        written_to = any(node.kind in ("assign", "unary", "postfix") and node.value in ("=", "+=", "-=", "&=", "|=", "&", "++", "--")
                         and bare(node.parts[0]).kind == "name" and bare(node.parts[0]).value == one
                         for statement in unit.statements() for some in statement.expressions for node in some.walk())
        if written_to:
            new = Statement("declare", 0)
            stars = int(value in self.parts.records or not value.endswith("_ADDRESS"))
            new.type, new.names, new.expressions = kind, [(one, stars, constant)], [constant]
            unit.function.body.insert(0, new)
            return
        self.replace(unit, one, constant)

    @staticmethod
    def replace(unit, one, new):
        def visit(node):
            if node.kind == "name" and node.value == one:
                return new
            node.parts = [visit(part) for part in node.parts]
            return node
        for statement in unit.statements():
            if statement.kind == "declare":
                statement.names = [(name, stars, value if value is None else visit(value))
                                   for name, stars, value in statement.names]
                statement.expressions = [value for _, _, value in statement.names if value is not None]
            for where, at in expressions_of(statement):
                where[at] = visit(where[at])

    # ---- the data's places in the state ----

    def data(self):
        """object->path = 0x7B36: the data that is there, in the function's own bank or in the program always there"""
        fields, labels = self.said.get("DATA", {}), {}
        fixed, bank = self.said.get("FIXED", (0, 0)), self.said.get("BANK", 1)
        first, window = self.said.get("PLACES", 0), self.said.get("WINDOW", 0)
        for key, name in self.parts.data_labels.items():
            labels.setdefault(key - first, name)
        for name, unit in self.units.items():
            entry = self.keys[name] - first if self.keys[name] >= first else self.keys[name]
            for statement in unit.statements():
                for node in (part for one in statement.expressions for part in one.walk()):
                    if node.kind != "assign" or node.value != "=" or node.parts[0].kind != "member" \
                            or node.parts[0].value.lstrip("->.") not in fields:
                        continue
                    at, given = number_of(node.parts[1]), bare(node.parts[1])
                    if at is not None and at >= window:
                        if at >= fixed[1]:
                            at += fixed[0] - fixed[1]
                        elif entry >= fixed[0]:
                            raise PlaceError(f"PLACES: {name}: a place of a bank no one knows: {written(node)}")
                        else:
                            at += entry // bank * bank - window
                        data = labels.get(at)
                        if data is None:
                            raise PlaceError(f"PLACES: {name}: no data has a name there: {written(node)}")
                    elif given.kind == "name" and given.value.endswith("_ADDRESS"):
                        data = given.value[:-len("_ADDRESS")]
                    else:
                        continue
                    node.parts[1] = Expression("call", None, [Expression("name", "data_place", [], 0, 0),
                                                              Expression("name", data, [], 0, 0)], 0, 0)
                    self.load(data, fields[node.parts[0].value.lstrip("->.")])
                    self.count["data"] += 1
                    self.changed.add(name)

    def load(self, data, kind):
        """The game loads 'data' by name, with what follows it"""
        if data not in self.loaded:
            struct, _ = self.parts.records.get(data, (kind, True))
            self.parts.records[data] = (struct, True)

    # ---- the kinds ----

    def key(self, name, node):
        """What a variable is known by: the function's own, what a parameter points at, a variable of the memory, a field"""
        node = through(node)
        if node.kind == "name":
            return (name, node.value) if self.types[name].get(node.value, ("", 1))[1] == 0 \
                and self.types[name][node.value][0] in WORDS else None
        if node.kind == "unary" and node.value == "*" and node.parts[0].kind == "name":
            one = "*" + node.parts[0].value
            return (name, one) if self.types[name].get(one, ("",))[0] in WORDS else None
        if node.kind == "member":
            field = node.value.lstrip("->.")
            if field in self.fields:
                return ("->", field)
            return ("ram", field) if written(node) == f"ram.{field}" else None
        if node.kind == "call" and node.parts[0].kind == "name" and node.parts[0].value in self.units:
            unit = self.units[node.parts[0].value]
            return (unit.name, "()") if unit.function.type in WORDS and not unit.function.stars else None
        return None

    def kind_of(self, name, node):
        """The kind of an expression, or None"""
        node = through(node)
        key = self.key(name, node)
        if key is not None:
            return self.fields[key[1]] if key[0] == "->" else self.known.get(key)
        if node.kind == "call":
            kind = self.bases.get(written(node))
            if kind is None and written(node.parts[0]) == "ADDRESS" and len(node.parts) == 2:
                record = bare(node.parts[1])
                struct = self.types[name].get(record.value, ("",))[0] if record.kind == "name" else None
                if record.kind == "call" and record.parts[0].kind == "name":
                    struct = self.said.get("MACROS", {}).get(record.parts[0].value)
                kind = self.said.get("RECORDS", {}).get(struct)
            return kind
        if node.kind == "ternary":
            return self.kind_of(name, node.parts[1]) or self.kind_of(name, node.parts[2])
        if node.kind == "binary" and node.value in ("+", "-"):
            left, right = (self.kind_of(name, part) for part in node.parts)
            if node.value == "-" and a_place(right):
                return None                            # (how far one is from another)
            found = next((kind for kind in (left, right) if a_place(kind)), None)
            step = number_of(node.parts[1])
            return self.other(found, step if node.value == "+" else -step) if found and step is not None else found
        return None

    def other(self, kind, step):
        """The kind of a place of 'kind' and 'step' more"""
        for one, how in self.kinds.items():
            if "to" in how:
                to, size, _ = how["to"]
                if (one, size) == (kind, step):
                    return to
                if (to, -size) == (kind, step):
                    return one
        return kind

    def mark(self, key, kind):
        if key is None or key[0] == "->" or kind is None:
            return
        have = self.known.get(key)
        if have is None or have in self.said.get("RECORDS", {}).values() and a_place(kind) and kind != have:
            self.known[key] = kind                     # (a record's place may be handed on as another kind: that one tells)
            self.more = True
        elif have != kind and kind not in self.said.get("RECORDS", {}).values():
            self.clashes.add((key, *sorted((have, kind))))

    def base(self, kind, node):
        """True if 'node' is a number that is a place of the kind"""
        value, how = number_of(node), self.kinds.get(kind, {})
        return value is not None and how.get("form") is not None and how["first"] <= value <= how["end"] \
            and how["form"](value) is not None

    def want(self, name, node, kind):
        """'node' is where a place of 'kind' goes (or what is added to one)"""
        node = through(node)
        key = self.key(name, node)
        if key is not None:
            self.mark(key, kind)
        elif node.kind == "ternary":
            self.want(name, node.parts[1], kind)
            self.want(name, node.parts[2], kind)
        elif node.kind == "binary" and node.value in ("+", "-"):
            left, right = node.parts
            if not a_place(kind):
                self.want(name, left, kind)
                self.want(name, right, kind)
                return
            value = number_of(right)
            if value is not None:
                to = self.other_way(kind, value if node.value == "+" else -value)
                based = self.base(kind, right) and node.value == "+"
                if to is not None and self.kind_of(name, left) in (None, to) and (
                        self.kind_of(name, left) == to or not based or self.alone(name, left)):
                    self.want(name, left, to)
                else:
                    self.want(name, left, step_of(kind) if based else kind)
                return
            if self.base(kind, left) and node.value == "+":
                self.want(name, right, step_of(kind))
                return
            one, two = self.kind_of(name, left), self.kind_of(name, right)
            if one == kind or one is None and self.small(name, right):
                self.want(name, left, kind)
                self.want(name, right, step_of(kind))
            elif node.value == "+" and (two == kind or two is None and self.small(name, left)):
                self.want(name, right, kind)
                self.want(name, left, step_of(kind))

    def small(self, name, node):
        """A byte: no place"""
        node = bare(node)
        return node.kind == "name" and self.types[name].get(node.value, ("", 1)) in {(kind, 0) for kind in SMALL}

    def alone(self, name, node):
        """A variable the function steps by itself: a place, not what is added to one"""
        key = self.key(name, node)
        return key is not None and not (self.kind_of(name, node) or "").endswith(STEP) and any(
            part.kind == "assign" and part.value == "+=" and self.key(name, part.parts[0]) == key
            for statement in self.units[name].statements() for one in statement.expressions for part in one.walk())

    def other_way(self, kind, step):
        """The kind whose places and 'step' more are the ones of 'kind'"""
        found = {one for one in self.kinds if one != kind and self.other(one, step) == kind}
        return found.pop() if found else None

    def meet(self, name, one, other):
        """Two expressions one of which goes where the other is, or is compared with it"""
        for left, right in ((one, other), (other, one)):
            kind = self.kind_of(name, left)
            if a_place(kind):
                self.want(name, right, kind)

    def arguments(self, name, call):
        """(an argument, what the parameter it goes to is known by, its kind) of a call"""
        function = call.parts[0].value if call.parts[0].kind == "name" else None
        given = self.takes.get(function, {})
        for place, node in enumerate(call.parts[1:]):
            if place in given:
                yield node, None, given[place]
            elif function in self.units:
                one = self.params[function][place]
                pointed = bare(node)
                if pointed.kind == "unary" and pointed.value == "&":
                    yield pointed.parts[0], (function, "*" + one), self.known.get((function, "*" + one))
                elif pointed.kind == "name" and self.types[name].get(pointed.value, ("", 0))[1] == 1:
                    yield Expression("unary", "*", [pointed], 0, 0), (function, "*" + one), self.known.get((function, "*" + one))
                else:
                    yield node, (function, one), self.known.get((function, one))

    def work_out(self):
        self.clashes = set()
        self.more = True
        while self.more:
            self.more = False
            for name, unit in self.units.items():
                for statement in unit.statements():
                    if statement.kind == "declare":
                        for one, stars, value in statement.names:
                            if value is not None and not stars and number_of(value) != 0:
                                self.meet(name, Expression("name", one, [], 0, 0), value)
                        continue
                    if statement.kind == "return" and statement.expressions:
                        kind = self.known.get((name, "()"))
                        if kind:
                            self.want(name, statement.expressions[0], kind)
                        elif unit.function.type in WORDS and not unit.function.stars:
                            found = self.kind_of(name, statement.expressions[0])
                            self.mark((name, "()"), found if a_place(found) else None)
                    for where, at in expressions_of(statement):
                        for node in where[at].walk():
                            self.step(name, node)

    def step(self, name, node):
        if node.kind == "assign" and node.value == "=" or node.kind == "binary" and node.value in COMPARED:
            self.meet(name, *node.parts)
        elif node.kind == "assign" and node.value in ("+=", "-="):
            if a_place(self.kind_of(name, node.parts[0])):
                self.want(name, node.parts[1], step_of(self.kind_of(name, node.parts[0])))
        elif node.kind == "binary" and node.value == "+" and a_place(self.kind_of(name, node)):
            self.want(name, node, self.kind_of(name, node))
        elif node.kind == "call":
            for given, key, kind in self.arguments(name, node):
                if kind is not None:
                    self.want(name, given, kind)
                elif key is not None and self.types.get(key[0], {}).get(key[1], ("",))[0] in WORDS:
                    found = self.kind_of(name, given)
                    self.mark(key, found if a_place(found) else None)

    # ---- a variable that starts a step away from what it is of ----

    def rebased(self):
        for (name, one), kind in list(self.known.items()):
            if name in self.units and not one.startswith("*") and one not in self.params[name] and one != "()" \
                    and "to" in self.kinds.get(kind, {}):
                self.rebase(name, one, *self.kinds[kind]["to"][:2])

    def rebase(self, name, one, into, step):
        """'one' is always read as "one + step", a place of the kind 'into': it is that place"""
        unit, uses, starts, fine, seen = self.units[name], [], [], 0, 0
        for statement in unit.statements():
            if statement.kind == "declare":
                if any(first == one and value is not None and number_of(value) != 0 for first, _, value in statement.names):
                    return
                continue
            for where, at in expressions_of(statement):
                for node in where[at].walk():
                    seen += node.kind == "name" and node.value == one
                    if node.kind == "binary" and node.value == "+" and bare(node.parts[0]).kind == "name" \
                            and bare(node.parts[0]).value == one and number_of(node.parts[1]) == step:
                        uses.append(node)
                    elif node.kind in ("assign", "postfix") and node.parts[0].kind == "name" and node.parts[0].value == one:
                        if node.value == "=" and number_of(node.parts[1]) is not None:
                            starts.append(node)
                        elif node.value not in ("+=", "-=", "++", "--") or copies.mentions(
                                Expression("paren", None, node.parts[1:], 0, 0), one):
                            return
                        else:
                            fine += 1
        if not uses or not starts or seen != len(uses) + len(starts) + fine:
            return
        for node in uses:
            node.kind, node.value, node.parts = "name", one, []
        for node in starts:
            node.parts[1] = number(number_of(node.parts[1]) + step)
        self.known[name, one] = into
        self.count["rebased"] += 1
        self.changed.add(name)

    # ---- the numbers ----

    def say(self, name, node, kind):
        """'node' with its numbers as places of 'kind', or as what is added to one"""
        how, step = self.kinds.get(kind.removesuffix(STEP), {}), not a_place(kind)
        if node.kind == "paren" or node.kind == "cast" and node.value in SAME:
            node.parts[0] = self.say(name, node.parts[0], kind)
            return node
        if node.kind == "name" and node.value in how.get("names", {}):
            return self.made(name, how["names"][node.value], node)
        if not step and self.base(kind, node):
            return self.made(name, how["form"](number_of(node)), node)
        if node.kind == "ternary":
            node.parts[1:] = [self.say(name, part, kind) for part in node.parts[1:]]
            return node
        if node.kind == "binary" and node.value == "*" and step:
            node.parts = [self.stepped(name, part, how) for part in node.parts]
            return node
        if node.kind != "binary" or node.value not in ("+", "-"):
            return node
        for at in (1, 0):
            part, other = node.parts[at], node.parts[1 - at]
            value = number_of(part)
            if value is None:
                continue
            if at and not step:
                to = self.other_way(kind, value if node.value == "+" else -value)
                if to is not None and self.kind_of(name, other) == to:
                    called = next(one["to"][2] for one in self.kinds.values() if "to" in one and abs(one["to"][1]) == value)
                    node.parts = [self.say(name, other, to), self.made(name, called, part)]
                    return node
            if not step and node.value == "+" and self.base(kind, part) and not a_place(self.kind_of(name, other)):
                node.parts[at] = self.made(name, how["form"](value), part, True)
                node.parts[1 - at] = self.say(name, other, step_of(kind))
                return node
            node.parts[at] = self.stepped(name, part, how)
            node.parts[1 - at] = self.say(name, other, kind)
            more = bare(node.parts[at])
            if at and node.value == "+" and more.kind == "binary" and more.value in ("+", "-") and more is not bare(part):
                node.value = more.value                # (place + (a + b): place + a + b)
                node.parts = [Expression("binary", "+", [node.parts[0], more.parts[0]], 0, 0), more.parts[1]]
            return node
        node.parts = [self.say(name, part, kind) if not step and self.kind_of(name, part) == kind
                      else self.say(name, part, step_of(kind)) for part in node.parts]
        return node

    def made(self, name, text, old, operand=False):
        if text is None or text == written(old):
            return old
        self.count["numbers"] += 1
        self.changed.add(name)
        new = expression_of(text)
        return inside(new) if operand else new

    def stepped(self, name, node, how):
        """A number added to a place, by the rows it goes over"""
        value, text = number_of(node), None
        if value is None:
            return node
        for called, size in filter(None, (how.get("all"), how.get("row"))):
            near = (value + 1) // size
            if value and (value % size in (0, 1) and value >= size or value % size == size - 1 and value >= size - 1):
                times = near if value % size == size - 1 else value // size
                text = called if times == 1 else f"{times} * {called}"
                text += {0: "", 1: " + 1u"}.get(value % size, " - 1u")
                break
        if text is None:
            return node
        new = self.made(name, text, node)
        return new if new.kind == "name" or new.kind == "binary" and new.value == "*" else inside(new)

    def numbers(self):
        for name, unit in self.units.items():
            for statement in unit.statements():
                if statement.kind == "declare":
                    statement.names = [(one, stars, value if value is None or stars or number_of(value) == 0
                                        or self.known.get((name, one)) is None else self.say(name, value, self.known[name, one]))
                                       for one, stars, value in statement.names]
                    statement.expressions = [value for _, _, value in statement.names if value is not None]
                    continue
                if statement.kind == "return" and statement.expressions and self.known.get((name, "()")) is not None:
                    statement.expressions[0] = self.say(name, statement.expressions[0], self.known[name, "()"])
                for where, at in expressions_of(statement):
                    for node in list(where[at].walk()):
                        self.number(name, node)

    def number(self, name, node):
        if node.kind == "assign" and node.value == "=" or node.kind == "binary" and node.value in COMPARED:
            for at in (1, 0):
                kind = self.kind_of(name, node.parts[1 - at])
                if kind is not None and (at or node.kind == "binary" and a_place(kind)):
                    node.parts[at] = self.say(name, node.parts[at], kind)
            self.pointed(name, node)
        elif node.kind == "assign" and node.value in ("+=", "-="):
            kind = self.kind_of(name, node.parts[0])
            if a_place(kind):
                node.parts[1] = bare(self.say(name, node.parts[1], step_of(kind)) if number_of(node.parts[1]) is None
                                     else self.stepped(name, node.parts[1], self.kinds[kind]))
        elif node.kind == "call":
            for at, (given, _, kind) in enumerate(list(self.arguments(name, node))):
                if not a_place(kind):
                    continue
                for place, part in enumerate(node.parts[1:], 1):
                    if part is given:
                        node.parts[place] = self.say(name, part, kind)

    def pointed(self, name, node):
        """ADDRESS(a) == ADDRESS(b) of two records of the memory: a == b; which is first needs no sign, they are all below 8000"""
        some = [through(part) for part in node.parts]
        if node.kind != "binary" or not all(one.kind == "call" and written(one.parts[0]) == "ADDRESS" for one in some):
            return
        kind = self.kind_of(name, some[0])
        if kind in self.said.get("RECORDS", {}).values() and self.kind_of(name, some[1]) == kind:
            if node.value not in ("==", "!="):
                node.parts = some
                return
            node.parts = [one.parts[1] for one in some]
            self.count["pointers"] += 1
            self.changed.add(name)

    # ---- the parameters of a kind that has a name ----

    def named(self):
        for kind, new in self.said.get("NAMES", {}).items():
            # (a parameter that is something else too, and what is handed to one, keep their names)
            self.other_too, more = set(), True
            while more:
                found = {key for key, have in self.known.items() if have == kind and key[0] in self.units
                         and key[1] in self.params[key[0]] and not self.only_handed(*key, kind)}
                more, self.other_too = found != self.other_too, found
            for name, unit in self.units.items():
                ones = [one for (where, one), have in self.known.items() if where == name and have == kind
                        and one in self.types[name] and not one.startswith("*")]
                given = [one for one in ones if one in self.params[name] and self.only_handed(name, one, kind)]
                ones = given or [one for one in ones if one not in self.params[name] and self.only_handed(name, one, kind)]
                if len(ones) != 1 or new in self.types[name]:
                    self.count["unnamed"] += len(ones)
                    continue
                one, = ones
                if given:
                    self.head(unit, lambda words, one=one: [re.sub(rf"\b{one}$", new, word) for word in words], one)
                for statement in unit.statements():
                    if statement.kind == "declare":
                        statement.names = [(new if have == one else have, *rest) for have, *rest in statement.names]
                self.replace(unit, one, Expression("name", new, [], 0, 0))
                self.changed.add(name)
                self.count["named"] += 1

    def only_handed(self, name, one, kind):
        """True if a variable of the function is only set and handed on as what takes the kind"""
        if name in self.takes and self.params[name].index(one) in self.takes[name]:
            return True
        seen = fine = 0
        for statement in self.units[name].statements():
            for node in (part for some in statement.expressions for part in some.walk()):
                seen += node.kind == "name" and node.value == one
                if node.kind == "assign" and node.value == "=":
                    fine += bare(node.parts[0]).kind == "name" and bare(node.parts[0]).value == one
                elif node.kind == "call":
                    for given, key, have in self.arguments(name, node):
                        given = bare(given)
                        given = bare(given.parts[0]) if given.kind == "unary" and given.value == "*" else given
                        fine += have == kind and key not in self.other_too and given.kind == "name" and given.value == one
        return seen == fine

    # ---- all of it ----

    def run(self, report):
        self.rules()
        self.by_name()
        self.none()
        self.handed()
        self.data()
        for data, kind in self.said.get("LOADED", {}).items():
            self.load(data, kind)
        self.work_out()
        self.rebased()
        self.numbers()
        self.named()
        texts = {self.keys[name]: unit.text() for name, unit in self.units.items() if name in self.changed}
        used = set(re.findall(r"\w+", "\n".join(texts.values())))
        lines, wanted = self.said.get("NUMBERS", ()), set()
        for text in reversed(lines):
            called = re.search(r"^#define (\w+)", text, re.M)[1]
            if called in used or called in wanted:
                wanted |= {called} | set(re.findall(r"\w+", re.sub(r"/\*.*?\*/", "", text, flags=re.S)))
            else:
                raise PlaceError(f"PLACES: a number nothing uses: {called}")
        self.parts.numbers = [*self.parts.numbers, *lines]
        clashes = sorted(self.clashes)
        report(f"places:     {self.count['numbers']} numbers said as what they are places of ({sum(map(a_place, self.known.values()))} "
               f"variables hold one; {len(clashes)} of two kinds), {self.count['pointers']} comparisons of records by their "
               f"pointers, {self.count['data']} places of the data by its name, "
               f"{self.count['handed']} parameters every caller handed the same place gone, {self.count['rebased']} variables rebased, "
               f"{self.count['named']} parameters named, {self.count['none']} records at place 0 none, "
               f"{self.count['rules']} places by the game's rules")
        for one in clashes:
            report(f"            two kinds: {one}")
        return texts


def tidy(texts, prototypes, parts, opened, said, report=print):
    """The program's C and prototypes ({entry: text}), changed; see plainer.py"""
    if not said.get("KINDS"):
        return texts, prototypes
    places = Places(texts, prototypes, parts, opened, said)
    done = places.run(report)
    return {key: done.get(key, text) for key, text in texts.items()}, places.prototypes
