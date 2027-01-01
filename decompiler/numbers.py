# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        numbers.py
Description: the numbers with a meaning, by name: sounds, modes, scenes, states, kinds, animations, flags
Version:     0.1.0
Created:     30-12-2026
Modified:    30-12-2026
Author:      Sebastian Toyos

A program keeps what a thing is, or what it is doing, as a number: "object->state = 5u;", "queue_sound(0x6300u);". A person
gives each of those numbers a name. What a number says is told by where it is, never by which it is:

  - the family of a place: a field of a structure, a variable of the work RAM, a parameter or an answer of a function. The
    profile's rules give the names of a family and the places that hold it (FAMILIES).
  - the steps of a dispatcher: "switch (object->state) { case 5u: bluebird_jump(object); break; ... }" says by itself what each
    of the state's values is, the function it runs. What the functions it reaches put in that state, of that object, is one
    of its values: found by following the object, or the variable of the work RAM, through the calls (Dispatchers).

A local variable, a parameter or an answer is of a family when everything it is copied from and to is (Links): one that is
copied to two places of different families is left alone, and so is a value that no name is known for.
The names go to the header of the work RAM, with the other numbers: flags as macros ("0x80u"), the rest as enums.
"""
import re
from collections import Counter, defaultdict

from .c_text import Expression
from .copies import bare, number_of, said as c_of
from .leftovers import Unit

MASK = 0x7F                      # ("switch (state & 0x7Fu)": the sign the index into the program's table lost)
NEXT = "next"                    # (what "++" sets: the value after the one it had)
COMPARED = {"==", "!=", "<", ">", "<=", ">="}
BITS = {"&", "|", "^"}


def bared(node):
    """An expression without its casts and parentheses"""
    node = bare(node)
    while node.kind == "cast":
        node = bare(node.parts[0])
    return node


def name(value):
    return Expression("name", value, [], 0, 0)


def binary(mark, one, other):
    return Expression("binary", mark, [one, other], 0, 0)


def paren(node):
    return Expression("paren", None, [node], 0, 0)


class Site:
    """A number and what it is set to, compared with or passed as: the place (Look.place's), and how; 'call': the call it
    is an argument of"""
    __slots__ = ("node", "place", "how", "function", "call", "statement")

    def __init__(self, node, place, how, function, call=None, statement=None):
        self.node, self.place, self.how, self.function, self.call = node, place, how, function, call
        self.statement = statement


class Look:
    """What one function does with its numbers: 'sites', what it copies from a place to another ('copies': from, to, the
    call it is an argument of), its 'calls' and its 'switches'.
    A place: ("var", function, name) / ("answer", function) / ("ram", name) / ("field", structure, field, what is pointed) /
    ("data", name)"""

    def __init__(self, unit, program):
        self.unit, self.program = unit, program
        self.name = unit.name
        self.sites, self.copies, self.calls, self.switches, self.puts = [], [], [], [], []
        self.types = {one: (kind, stars) for kind, stars, one, _, _ in unit.function.params if one}
        statements = list(unit.statements())
        for statement in statements:
            if statement.kind == "declare":
                for one, stars, _ in statement.names:
                    self.types[one] = (statement.type, stars)
        self.set_to, self.doubled = defaultdict(list), set()
        for statement in statements:
            for whole in statement.expressions:
                for node in whole.walk():
                    if node.kind == "assign" and bare(node.parts[0]).kind == "name":
                        one = bare(node.parts[0]).value
                        self.set_to[one].append((node.value, node.parts[1]))
                        if node.value == "<<=" and number_of(node.parts[1]) == 1:
                            self.doubled.add(one)
        self.now, self.above = None, {}         # (the statement read; {a statement's id: (the list it is in, the one above)})
        self.nest(unit.function.body, None)
        for statement in statements:
            self.now = statement
            self.statement(statement)

    def nest(self, statements, over):
        for one in statements:
            self.above[id(one)] = statements, over
            for inner in (one.body, one.other):
                if inner:
                    self.nest(inner, one)

    def along(self, statement):
        """The statements that run together with one: those of its list and of the lists above it, up to where each ends in
        a jump, but for the branches that leave"""
        found = []
        while statement is not None:
            around, over = self.above[id(statement)]
            at = next(number for number, one in enumerate(around) if one is statement)
            first = next((number + 1 for number in range(at - 1, -1, -1) if leaves(around[number])), 0)
            last = next((number for number in range(at, len(around)) if leaves(around[number])), len(around))
            for number in range(first, last):
                if number != at:
                    found += staying(around[number])
            statement = over
        return found

    def structure(self, node):
        """The structure an expression points to, or None"""
        node = bare(node)
        if node.kind == "cast":
            found = re.match(r"(?:const )?struct (\w+) \*$", node.value)
            return found and found[1]
        if node.kind == "name":
            kind = self.types.get(node.value)
            return kind[0].split()[-1] if kind and kind[1] == 1 and "struct " in kind[0] else None
        if node.kind == "unary" and node.value == "&":
            inner = bare(node.parts[0])
            return self.structure(inner.parts[0]) if inner.kind == "index" else None
        if node.kind == "call" and bare(node.parts[0]).kind == "name":
            called = bare(node.parts[0]).value
            if called in ("AFTER", "ELEMENT"):
                return self.structure(node.parts[1])
            if called == "OBJECT_NUMBER":
                return "object"
            if called in self.program.pointing:
                return self.program.pointing[called]
            if called.isupper():
                return called.lower()
        return None

    def handed_on(self, one, called, pointing):
        """The parameter of a function a dispatcher runs that gets its object, or None"""
        if not pointing:
            return None
        for function, arguments in self.calls:
            if function == called:
                for param, argument in zip(self.program.params.get(called, ()), arguments):
                    if one.pointer is None or self.program.pointer(self.name, c_of(bare(argument))) == one.pointer:
                        return param
        return None

    def halves(self, one):
        """What a word a variable is only ever set to has in its high and low bytes ("word = (kind << 8) | state;")"""
        found = None
        for mark, value in self.set_to.get(one, ()):
            value = bared(value)
            if mark != "=" or value.kind != "binary" or value.value != "|" or found is not None:
                return None
            for high, low in (value.parts, value.parts[::-1]):
                high = bared(high)
                if high.kind == "binary" and high.value == "<<" and number_of(high.parts[1]) == 8:
                    found = high.parts[0], low
        return found

    def place(self, node):
        """The place an expression reads, or None"""
        node = bared(node)
        if node.kind == "name":
            return ("var", self.name, node.value) if node.value in self.types else None
        if node.kind == "member":
            path = []
            while node.kind == "member":
                path.insert(0, node.value.lstrip("->."))
                node = bare(node.parts[0])
            if node.kind == "name" and node.value == "ram":
                return "ram", ".".join(path)
            if node.kind == "index":
                node = node.parts[0]
            if node.kind == "name" and node.value not in self.types:
                return "data", node.value + "." + ".".join(path)
            of, field = self.structure(node), ".".join(path)
            alike = self.program.alike.get(f"{of}.{field}")
            if alike:                               # (it holds what the other field does)
                self.program.alike_seen.add(f"{of}.{field}")
                of, field = alike.split(".", 1)
            return "field", of, field, c_of(bare(node))
        if node.kind == "call" and node.parts[0].kind == "name" and node.parts[0].value in self.program.units:
            return "answer", node.parts[0].value
        if node.kind == "index":
            inner = self.place(node.parts[0])
            return ("data", bared(node.parts[0]).value) if inner is None and bared(node.parts[0]).kind == "name" else \
                inner if inner is not None and inner[0] in ("ram", "field") else None
        if node.kind == "unary" and node.value == "*":
            inner = bared(node.parts[0])
            return ("var", self.name, "*" + inner.value) if inner.kind == "name" and inner.value in self.types else None
        if node.kind == "binary" and node.value == "&" and number_of(node.parts[1]) == MASK:
            return self.place(node.parts[0])
        if node.kind == "binary" and node.value == ">>" and number_of(node.parts[1]) == 8:
            word = bared(node.parts[0])
            two = self.halves(word.value) if word.kind == "name" else None
            return two and self.place(two[0])
        return None

    def narrow(self, place):
        """True for a variable of a byte"""
        if place is None or place[0] != "var":
            return False
        kind = self.types.get(place[2], (None,))[0] if place[1] == self.name else self.program.kinds.get(place[1:])
        return kind in ("uint8_t", "int8_t")

    def value(self, node, place, how, call=None):
        """What goes to, or is compared with, a place: its numbers are sites, its places copies"""
        inner = bared(node)
        if inner.kind == "ternary":
            for part in inner.parts[1:]:
                self.value(part, place, how, call)
        elif inner.kind == "number":
            self.sites.append(Site(inner, place, how, self.name, call, self.now))
        elif inner.kind == "unary" and inner.value == "~" and bared(inner.parts[0]).kind == "number":
            self.sites.append(Site(bared(inner.parts[0]), place, "~" + how, self.name, call, self.now))
        elif inner.kind == "binary" and inner.value == "+" and bared(inner.parts[0]).kind == "number":
            self.sites.append(Site(bared(inner.parts[0]), place, "+", self.name, call, self.now))
        elif inner.kind == "binary" and inner.value in BITS and number_of(inner.parts[1]) != MASK:
            # (its numbers are bits of what goes to the place; its places, but for a mask of them, copied)
            for part in inner.parts:
                self.value(part, place, inner.value, call)
        else:
            if inner.kind == "name" and self.narrow(place):
                two = self.halves(inner.value)
                if two is not None:
                    inner = two[1]
            if inner.kind == "binary" and inner.value == "<<" and number_of(inner.parts[1]) == 1 and place is not None \
                    and place[0] == "var" and place[1] == self.name:
                self.doubled.add(place[2])
                inner = inner.parts[0]
            other = self.place(inner)
            if other is not None and place is not None and other != place:
                self.copies.append((other, place, call))

    def statement(self, statement):
        if statement.kind == "declare":
            for one, _, value in statement.names:
                if value is not None and c_of(value) not in ("0", "NULL"):
                    self.value(value, ("var", self.name, one), "=")
                    self.expression(value)
            return
        if statement.kind == "case":
            return
        for expression in statement.expressions:
            self.expression(expression)
        if statement.kind == "return" and statement.expressions:
            self.value(statement.expressions[0], ("answer", self.name), "return")
        if statement.kind == "switch":
            self.switches.append(statement)

    def expression(self, whole):
        for node in whole.walk():
            if node.kind == "assign":
                place = self.place(node.parts[0])
                if node.value == "=" and place is not None and place[0] in ("ram", "field"):
                    self.puts.append((place, node.parts[1]))
                if place is not None and node.value in ("=", "|=", "&=", "^="):
                    self.value(node.parts[1], place, node.value)
            elif node.kind == "binary" and node.value in COMPARED:
                for one, other in (node.parts, node.parts[::-1]):
                    place = self.place(one)
                    tested = bared(one)
                    if place is None and tested.kind == "binary" and tested.value == "&":
                        place = self.place(tested.parts[0])    # ("(flags & 0xC0u) == 0x40u")
                        if place is not None and bared(other).kind == "number" and number_of(other):
                            self.sites.append(Site(bared(other), place, "masked", self.name, None, self.now))
                        continue
                    if place is not None and bared(other).kind == "number":
                        self.sites.append(Site(bared(other), place, node.value, self.name, None, self.now))
            elif node.kind == "binary" and node.value in BITS:
                for one, other in (node.parts, node.parts[::-1]):
                    place, inner = self.place(one), bared(other)
                    how = node.value
                    if inner.kind == "unary" and inner.value == "~":
                        inner, how = bared(inner.parts[0]), "~" + how
                    if place is not None and inner.kind == "number":
                        self.sites.append(Site(inner, place, how, self.name, None, self.now))
            elif node.kind == "call" and node.parts[0].kind == "name":
                called = node.parts[0].value
                self.calls.append((called, node.parts[1:]))
                taken = self.program.params.get(called)
                if taken is not None and len(taken) == len(node.parts) - 1:
                    for one, argument in zip(taken, node.parts[1:]):
                        self.value(argument, ("var", called, one), "argument", node)


def leaves(statement):
    return statement.kind in ("jump", "return")


def staying(statement):
    """A statement and those inside it, without the branches that leave the function or the loop"""
    found = [statement]
    for inner in (statement.body, statement.other):
        last = inner[-1] if inner else None
        while last is not None and last.kind == "block" and last.body:
            last = last.body[-1]
        if inner and (statement.kind == "switch" or not leaves(last)):
            for one in inner:
                found += staying(one)
    return found


class Dispatcher:
    """A switch that runs a function for each value of a place: 'steps' {value: the function}, 'labels' [(the case's
    expression, value)], 'field' the place without what is pointed ("object.state"), 'pointer' the parameter of the function that
    points to it (None: in the work RAM, or not one of its parameters), 'twice' where the switch is of the value doubled"""

    def __init__(self, look, switch):
        self.function, self.switch, self.look = look.name, switch, look
        self.steps, self.labels, self.twice = {}, [], False
        self.field = self.pointer = None
        self.names = {}
        waiting = []
        body = []
        for statement in switch.body[0].body + [None]:
            if statement is None or statement.kind == "case":
                if body or statement is None:
                    called = the_call(body)
                    for value in waiting:
                        self.steps[value] = called
                    waiting, body = [], []
                if statement is not None and statement.expressions:
                    label = statement.expressions[0]
                    value = case_value(label)
                    waiting.append(value)
                    self.labels.append((label, value))
            else:
                body.append(statement)


def case_value(label):
    """The value of a case: "3u", "-4", "0xFEu & 0x7Fu" (the value the program's table had it for: 0xFE)"""
    label = bared(label)
    if label.kind == "unary" and label.value == "-":
        return -number_of(label.parts[0])
    if label.kind == "binary" and label.value == "&":
        return number_of(label.parts[0])
    return number_of(label)


def the_call(body):
    """The function a case only calls, or None"""
    body = [one for one in body if not (one.kind == "jump" and one.value == "break")
            and not (one.kind == "return" and not one.expressions)]
    if len(body) != 1 or body[0].kind not in ("expression", "return"):
        return None
    node = bared(body[0].expressions[0])
    if node.kind == "assign":
        node = bared(node.parts[1])
    return node.parts[0].value if node.kind == "call" and node.parts[0].kind == "name" else None


class Program:
    """The functions of the program and what each does with its numbers"""

    def __init__(self, units, alike, links=()):
        self.units, self.alike, self.alike_seen = units, alike, set()
        self.params = {one: [param[2] for param in unit.function.params if param[2]] for one, unit in units.items()}
        self.kinds = {(one, param[2]): param[0] for one, unit in units.items() for param in unit.function.params}
        self.pointing = {one: unit.function.type.split()[-1] for one, unit in units.items()
                         if unit.function.stars == 1 and "struct " in unit.function.type}
        self.pointing.update((found[2], found[1]) for found in (       # (the header's functions of links.py)
            re.match(r"(?:const )?struct (\w+) \*(\w+)\(", line) for line in links) if found)
        self.looks = {}
        for one, unit in units.items():
            self.looks[one] = Look(unit, self)
        self.into, self.out = defaultdict(list), defaultdict(list)    # (the copies, by where they go and come from)
        for look in self.looks.values():
            for source, target, call in look.copies:
                self.into[target].append((source, look, call))
                self.out[source].append((target, look, call))
        self.callers = defaultdict(list)
        for look in self.looks.values():
            for called, arguments in look.calls:
                self.callers[called].append((look, arguments))
        self.aliases = {one: self.same_pointers(look) for one, look in self.looks.items()}
        self.dispatchers = [Dispatcher(look, switch) for look in self.looks.values() for switch in look.switches]
        for one in self.dispatchers:
            self.dispatched(one)

    @staticmethod
    def same_pointers(look):
        """{a local pointer: the one it is a copy of}, for those set once and to another pointer"""
        found = {}
        for one, values in look.set_to.items():
            if len(values) == 1 and values[0][0] == "=" and look.types.get(one, (None, 0))[1] == 1:
                other = bared(values[0][1])
                if other.kind == "name" and look.types.get(other.value, (None, 0))[1] == 1 \
                        and all(mark == "=" for mark, _ in look.set_to.get(other.value, ())) \
                        and not look.set_to.get(other.value):
                    found[one] = other.value
        return found

    def pointer(self, function, text):
        """The pointer of a function a text is, by the first name it has"""
        return self.aliases[function].get(text, text)

    def dispatched(self, one):
        """What a switch is of: its field and, of an object's, the parameter that points to it"""
        look, tested = one.look, bared(one.switch.expressions[0])
        while tested.kind == "binary" and (tested.value == "&" and number_of(tested.parts[1]) == MASK
                                           or tested.value == "<<" and number_of(tested.parts[1]) == 1):
            one.twice |= tested.value == "<<"
            tested = bared(tested.parts[0])
        place = look.place(tested)
        if place is None:
            return
        found = {(name_of_field(*place[:1], *place[1:]), self.pointer(look.name, place[3]) if place[0] == "field" else None)} \
            if place[0] in ("ram", "field") else self.sources(place, set())
        if place[0] == "var":
            one.twice |= place[2] in look.doubled
        fields = {field for field, _ in found}
        if len(fields) == 1:
            one.field, = fields
            pointers = {pointer for _, pointer in found}
            one.pointer = pointers.pop() if len(pointers) == 1 else None

    def sources(self, place, seen):
        """The fields a variable is a copy of: {(field, the pointer of its function it is through)}"""
        if place in seen:
            return set()
        seen.add(place)
        found = set()
        for source, look, call in self.into[place]:
            if source[0] in ("ram", "field"):
                pointer = None
                if source[0] == "field":
                    if look.name == place[1]:
                        pointer = self.pointer(look.name, source[3])
                    elif call is not None:
                        pointer = self.handed(look, call, source[3])
                found.add((name_of_field(*source), pointer))
            elif source[0] == "var":
                for field, pointer in self.sources(source, seen):
                    if pointer is not None and look.name != place[1]:
                        pointer = self.handed(look, call, pointer)
                    found.add((field, pointer))
            else:
                found.add((name_of_field(*source), None))
        return found

    def handed(self, look, call, text):
        """The parameter a call hands a pointer to, or None"""
        for param, argument in zip(self.params[call.parts[0].value], call.parts[1:]):
            if self.pointer(look.name, c_of(bare(argument))) == self.pointer(look.name, text):
                return param
        return None


def name_of_field(kind, *rest):
    return f"ram.{rest[0]}" if kind == "ram" else f"{rest[0]}.{rest[1]}" if kind == "field" else f"{kind} {rest[-1]}"


class Reach:
    """Which dispatchers a function's object (or the whole function, for the work RAM's) is in the hands of: found by
    following the object through the calls, down from the switch and, for who hands it to only one, up"""

    def __init__(self, program):
        self.program = program
        self.down, self.up = defaultdict(set), defaultdict(set)    # (field, function, pointer) -> the dispatchers' numbers
        self.of = [one for one in program.dispatchers if one.field is not None]
        roots = defaultdict(set)
        for number, one in enumerate(self.of):
            roots[one.field, one.function, one.pointer].add(number)
        self.roots, self.firsts = roots, {}
        self.before = defaultdict(set)          # ((a variable of the work RAM, function) -> the first dispatchers it comes to)
        called_by = {called: {look.name for look, _ in found} for called, found in program.callers.items()}
        for number, one in enumerate(self.of):
            if one.field.startswith("ram."):
                waiting, seen = [one.function], set()
                while waiting:
                    function = waiting.pop()
                    if function in seen or function != one.function and roots.get((one.field, function, None)):
                        continue
                    seen.add(function)
                    self.before[one.field, function].add(number)
                    waiting += called_by.get(function, ())
        for number, one in enumerate(self.of):
            self.follow(number, one, roots)
        for number, one in enumerate(self.of):
            self.back(number, one, roots)

    def follow(self, number, one, roots):
        in_ram = one.field.startswith("ram.")
        waiting = [(one.function, one.pointer)]
        while waiting:
            function, pointer = waiting.pop()
            key = one.field, function, pointer
            if number in self.down[key] or function not in self.program.looks:
                continue
            if roots.get(key) and number not in roots[key]:
                continue                            # (another switch of the same field takes it from here on)
            self.down[key].add(number)
            if not in_ram and pointer is None:
                continue
            for called, arguments in self.program.looks[function].calls:
                if in_ram:
                    waiting.append((called, None))
                    continue
                for param, argument in zip(self.program.params.get(called, ()), arguments):
                    if self.program.pointer(function, c_of(bare(argument))) == pointer:
                        waiting.append((called, param))

    def back(self, number, one, roots):
        waiting, seen = [(one.function, one.pointer)], set()
        in_ram = one.field.startswith("ram.")
        while waiting:
            function, pointer = waiting.pop()
            if (function, pointer) in seen or not in_ram and pointer is None:
                continue
            seen.add((function, pointer))
            self.up[one.field, function, pointer].add(number)
            for look, arguments in self.program.callers[function]:
                if in_ram:
                    waiting.append((look.name, None))
                    continue
                params = self.program.params[function]
                if pointer in params and len(params) == len(arguments):
                    handed = c_of(bare(arguments[params.index(pointer)]))
                    waiting.append((look.name, self.program.pointer(look.name, handed)))

    def first(self, field, function, pointer):
        """The first dispatchers of a field that a function (and its object) comes to"""
        key = field, function, pointer
        if key in self.firsts:
            return self.firsts[key]
        if field.startswith("ram."):
            return [self.of[number] for number in sorted(self.before[field, function])]
        found, waiting, seen = set(), [(function, pointer)], set()
        while waiting:
            function, pointer = waiting.pop()
            if (function, pointer) in seen or function not in self.program.looks or pointer is None:
                continue
            seen.add((function, pointer))
            here = self.roots.get((field, function, pointer))
            if here:
                found |= here
                continue
            for called, arguments in self.program.looks[function].calls:
                for param, argument in zip(self.program.params.get(called, ()), arguments):
                    if self.program.pointer(function, c_of(bare(argument))) == pointer:
                        waiting.append((called, param))
        self.firsts[key] = [self.of[number] for number in sorted(found)]
        return self.firsts[key]

    def inner(self, one, field, pointing):
        """{a function a dispatcher runs: the first dispatchers of another field in it}"""
        key = one, field, pointing
        if key not in self.firsts:
            self.firsts[key] = {called: self.first(field, called, one.look.handed_on(one, called, pointing))
                                for called in one.steps.values() if called}
        return self.firsts[key]

    def at(self, field, function, pointer):
        """The dispatchers that run a field there"""
        key = field, function, None if field.startswith("ram.") else pointer
        return [self.of[number] for number in sorted(self.down.get(key) or self.up.get(key) or ())]


class Links:
    """The variables, parameters and answers that hold the same as one another, and the fields they are copied from or to"""

    def __init__(self, program, families):
        self.program, self.above, self.fields = program, {}, defaultdict(set)
        for look in program.looks.values():
            for source, target, _ in look.copies:
                ends = [one for one in (source, target) if one[0] in ("var", "answer") and self.said(one, families) is None]
                if len(ends) == 2:
                    self.join(*ends)
        for look in program.looks.values():
            for source, target, _ in look.copies:
                for one, other in ((source, target), (target, source)):
                    if one[0] in ("var", "answer") and self.said(one, families) is None:
                        if self.said(other, families) is not None or other[0] in ("ram", "field"):
                            self.fields[self.top(one)].add(self.said(other, families) or name_of_field(*other))

    @staticmethod
    def said(place, families):
        """The family the rules say a place is of (its number), or None"""
        return families.get(spelled(place))

    def top(self, place):
        while place in self.above:
            place = self.above[place]
        return place

    def join(self, one, other):
        one, other = self.top(one), self.top(other)
        if one != other:
            self.above[one] = other

    def held(self, place):
        """What a variable holds: the families (numbers) and fields it is copied from and to"""
        return self.fields.get(self.top(place), set())


def spelled(place):
    """A place as the rules write it: object.flags, ram.scene, queue_sound(command), story_scene()"""
    if place[0] == "var":
        return f"{place[1]}({place[2]})"
    if place[0] == "answer":
        return f"{place[1]}()"
    return name_of_field(*place)


def pointed(place):
    """A field as the rules write it where it is of the family only through one pointer ("byte_variable.value of status")"""
    return f"{name_of_field(*place)} of {place[3]}" if place[0] == "field" else None


class Naming:
    """The names, and the numbers they take the place of"""

    def __init__(self, program, said, taken):
        self.program, self.taken = program, taken
        self.families = said.get("FAMILIES", ())
        self.of_place = {}
        for number, family in enumerate(self.families, 1):
            for place in family["at"]:
                if place in self.of_place:
                    raise SystemExit(f"NUMBERS: {place} is of two families")
                self.of_place[place] = number
        self.words = said.get("WORDS", ())
        self.same_as = said.get("SAME_AS", {})
        self.shared = said.get("SHARED", {})
        self.renamed = said.get("NAMES", {})
        self.others = said.get("OTHERS", ())
        self.reach = Reach(program)
        self.links = Links(program, self.of_place)
        self.used = defaultdict(set)            # (a family's number, or a dispatcher's names) -> the values used
        self.lists, self.set_in = {}, {}
        self.whose = {}                         # (a switch -> the one whose names it has: SAME_AS)
        self.count, self.left = Counter(), Counter()
        self.changed = set()
        self.name_steps()

    # ---- the dispatchers' names ----

    def name_steps(self):
        """Gives each value of each dispatcher the name of the function it runs; one that several values run, a number after
        it; one that dispatchers run for different values, the dispatcher's before it"""
        stems, run_for = {}, defaultdict(Counter)
        for one in self.program.dispatchers:
            shared, stems[one], times = self.shared_by(one), {}, Counter(one.steps.values())
            for value, called in one.steps.items():
                if value is None or called is None and value not in shared:
                    continue
                if times[called] > 1 and called in self.program.units \
                        and not [each for each in self.program.units[called].function.body if each.kind != "return"]:
                    continue                        # (the values that do nothing: nothing says what each is)
                value = value // 2 if one.twice and value % 2 == 0 else value
                stems[one][value] = shared.get(value) or self.renamed.get((one.function, value)) \
                    or self.step_name(one, called)
                if value in shared:
                    self.used["shared", one.field].add(value)
                elif (one.function, value) in self.renamed:
                    self.used["renamed"].add((one.function, value))
            for stem in set(stems[one].values()):
                run_for[stem][tuple(value for value in stems[one] if stems[one][value] == stem)] += 1
        # (the values most of its dispatchers have for a function keep its name as it is)
        usual = {}
        for stem, found in run_for.items():
            most = found.most_common(2)
            usual[stem] = most[0][0] if len(most) == 1 or most[0][1] > most[1][1] else None
        common = {name_ for table in self.shared.values() for name_ in table["names"].values()}
        values_of, lists = {}, {}
        for one in self.program.dispatchers:
            names = {}
            for value, stem in stems[one].items():
                if stem in common:
                    names[value] = stem
                    continue
                runs = tuple(other for other in stems[one] if stems[one][other] == stem)
                if runs != usual[stem]:
                    stem = joined(self.stem(one.function), stem)
                number, tried = 1, stem
                while tried in self.taken or values_of.get(tried, value) != value or tried in names.values():
                    number += 1
                    tried = f"{stem}_{chr(64 + number) if stem[-1].isdigit() else number}"
                names[value] = tried
                values_of[tried] = value
            one.names = lists.setdefault(tuple(sorted(names.items())), names)
        for function, other in self.same_as.items():
            of = [one for one in self.program.dispatchers if one.function == function]
            whose = [one for one in self.program.dispatchers if one.function == other]
            if not of or not whose:
                raise SystemExit(f"NUMBERS: no switch of {function if not of else other}")
            for one in of:
                self.whose[one] = next(each for each in whose if each.field == one.field)
                one.names = self.whose[one].names
        self.lists = lists

    def shared_by(self, one):
        """The names of the values any function of the program may put in the dispatcher's field (SHARED), where one of
        those functions gets its object"""
        table = self.shared.get(one.field)
        if table is None or one.pointer is None or one not in self.reach.of:
            return {}
        if one.field not in self.set_in:
            numbers = {number for (field, function, _), found in self.reach.down.items()
                       if field == one.field and function in table["set by"] for number in found}
            self.set_in[one.field] = numbers, {(value, other.steps.get(value)) for number in numbers
                                               for other in [self.reach.of[number]] for value in table["names"]}
        numbers, runs = self.set_in[one.field]
        # (or that runs for them what one of those switches does)
        return table["names"] if self.reach.of.index(one) in numbers or \
            any(one.steps.get(value) and (value, one.steps[value]) in runs for value in table["names"]) else {}

    def stem(self, function):
        for number, (where, pattern, new) in enumerate(self.words):
            if where is None:
                function = re.sub(pattern, new, function)
        return re.sub(r"_(?:update|run|frame|step|steps|action|phase)$", "", function).upper()

    def step_name(self, one, called):
        """A function's name as that of the value it is run for"""
        plain = re.sub(r"^vector_", "", called)
        for number, (where, pattern, new) in enumerate(self.words):
            if where in (None, one.field, one.function):
                plain, times = re.subn(pattern, new, plain)
                self.used["word", number] |= {None} if times else set()
        return plain.upper()

    # ---- the places ----

    def meaning(self, site):
        """What a number is one of there: ("family", number) / ("steps", [the dispatchers' names]) or None"""
        place = site.place
        if place is None:
            return None
        number = self.of_place.get(spelled(place)) or self.of_place.get(pointed(place))
        if number:
            return "family", number
        if place[0] in ("ram", "field"):
            if site.how == "=":
                other = self.of_another(site, place)
                if other is not None:
                    return other
            return self.steps_at(name_of_field(*place), site.function, place[3] if place[0] == "field" else None)
        held = self.links.held(place)
        if len(held) != 1:
            return None
        what, = held
        if isinstance(what, int):
            return "family", what
        if what in self.of_place:
            return "family", self.of_place[what]
        # (what one variable holds is of the dispatcher that takes it from there, or of the one its value ends in)
        found = []
        own = [one for one in self.reach.of if one.field == what and one.function == place[1]]
        if own:
            found = own
        else:
            for function, pointer in self.ends(place, site, what, set()):
                steps = self.steps_at(what, function, pointer)
                found += steps[1] if steps else [None]
        return ("steps", found) if found and None not in found else None

    def ends(self, place, site, field, seen):
        """Where the value of a variable is put in the field, or taken from it: [(function, pointer)], for the object the
        site's own function has where it is one of the call's arguments"""
        if place in seen or place[0] != "var":
            return []
        seen.add(place)
        found = []
        for other, look, call in self.program.out[place] + self.program.into[place]:
            if other[0] in ("ram", "field"):
                pointer = other[3] if other[0] == "field" else None
                if look.name == place[1] == site.function or place[0] == "ram":
                    found.append((look.name, pointer))
                elif look.name == place[1] and site.call is not None and pointer is not None:
                    params = self.program.params[place[1]]
                    inner = self.program.pointer(look.name, pointer)
                    if inner in params:
                        found.append((site.function, c_of(bare(site.call.parts[1 + params.index(inner)]))))
                    else:
                        found.append((look.name, pointer))
                else:
                    found.append((look.name, pointer))
            elif other[0] == "var" and other[1] != place[1] and site.function == place[1] and call is not None \
                    and call.parts[0].value == other[1]:
                # (handed on: where the called function puts it, of the object it is given)
                inner = Site(site.node, other, site.how, site.function, call)
                found += self.ends(other, inner, field, seen)
        return found

    def of_another(self, site, place):
        """The dispatchers of the step the program goes to there, for the phase it starts it with ("object->state = 3u;
        object->action = 0u;": the action is one of the third state's): ("steps", them), [] where it has none, or None if
        the step stays the same"""
        field, look = name_of_field(*place), self.program.looks[site.function]
        pointer = self.program.pointer(look.name, place[3]) if place[0] == "field" else None
        own, found, moved = set(self.reach.at(field, look.name, pointer)), [], False
        for outer, of, value in self.moves(look, look.along(site.statement)):
            if outer == field or pointer is not None and of not in (None, pointer):
                continue
            for one in dict.fromkeys(self.whose.get(one, one) for one in self.reach.at(outer, look.name, of)):
                if pointer is None and any(self.reach.of.index(each) in self.reach.down.get((field, one.function, None), ())
                                           for each in own):
                    continue                        # (the other way round: it is a phase of this one's step)
                inner = self.reach.inner(one, field, pointer is not None)
                if not any(own & set(steps) for steps in inner.values()) and not inner.get(one.steps.get(value)):
                    continue                        # (a field that does not say which of the steps runs)
                moved, values = True, [value]
                if value == NEXT:                   # ("ram.game_step++": the one after those this function is of)
                    values = [each + 1 for each, called in one.steps.items()
                              if each is not None and called and own & set(inner[called])] or [None]
                for value in values:
                    found += inner.get(one.steps.get(value)) or [None]
        if not moved or None in found and pointer is None and number_of(site.node):
            return None                             # (a later phase of the mode's own is no step's first)
        return ("steps", found) if None not in found else ("steps", [])

    def moves(self, look, statements):
        """What some statements set: [(field, what is pointed, the value, NEXT or None)], also through the functions they call"""
        found, counted = [], []                 # (what is set, what only goes one on: to which step is not said)
        for statement in statements:
            if statement.kind == "case":
                continue
            for whole in statement.expressions:
                for node in whole.walk():
                    if node.kind == "assign" and node.value == "=":
                        place = look.place(node.parts[0])
                        if place and place[0] in ("ram", "field"):
                            found.append((name_of_field(*place), self.program.pointer(look.name, place[3])
                                          if place[0] == "field" else None, number_of(bared(node.parts[1]))))
                    elif node.kind == "assign" or node.kind in ("unary", "postfix") and node.value in ("++", "--"):
                        place = look.place(node.parts[0])
                        if place and place[0] in ("ram", "field"):
                            counted.append((name_of_field(*place), self.program.pointer(look.name, place[3])
                                            if place[0] == "field" else None, NEXT if node.value == "++" else None))
                    elif node.kind == "call" and node.parts[0].kind == "name" and node.parts[0].value in self.program.looks:
                        called = self.program.looks[node.parts[0].value]
                        given = dict(zip(self.program.params[called.name], node.parts[1:]))
                        for place, value in called.puts:
                            of = given.get(self.program.pointer(called.name, place[3])) if place[0] == "field" else None
                            if place[0] == "field" and of is None:
                                continue
                            value = bared(value)
                            if value.kind == "name" and value.value in given:
                                value = bared(given[value.value])
                            found.append((name_of_field(*place), self.program.pointer(look.name, c_of(bare(of)))
                                          if of is not None else None, number_of(value)))
        fields = {one[:2] for one in found}
        return found + [one for one in counted if one[:2] not in fields]

    def steps_at(self, field, function, pointer):
        if pointer is not None:
            for number, (of, where, names, switch) in enumerate(self.others):
                if of == field and re.fullmatch(where, function) and re.fullmatch(names, pointer):
                    self.used["other", number].add(function)
                    return "steps", [one for one in self.program.dispatchers if one.function == switch and one.field == field]
            pointer = self.program.pointer(function, pointer)
        found = self.reach.at(field, function, pointer)
        return ("steps", found) if found else None

    # ---- the numbers ----

    def run(self):
        for look in self.program.looks.values():
            for site in look.sites:
                self.site(look, site)
        for one in self.program.dispatchers:
            self.cases(one)

    def site(self, look, site):
        if site.node.kind != "number":
            return                                  # (seen already, as the other side of a comparison)
        what = self.meaning(site)
        if what is None:
            return
        value = number_of(site.node)
        if value == 0 and site.how in ("<", ">=", ">", "<="):
            return                                  # (its sign, not what it is)
        if what[0] == "family":
            self.in_family(look, site, what[1], value)
            return
        if site.how.lstrip("~") in BITS or site.how in ("|=", "&=", "^=", "~&=", "masked", "+"):
            return                                  # (bits of a step say nothing)
        if not what[1]:
            self.left["the first phase of a step whose phases are not known"] += 1
            return
        field = next((one.field for one in what[1]), "")
        signed = 0x7F < value < 0x100 and site.how == "=" and site.place[0] == "field"
        names = {one.names.get(value, one.names.get(value - 0x100) if signed else None) for one in what[1]}
        if len(names) > 1:
            names.discard(None)                     # (a switch without that value is not the one it is for)
        if len(names) != 1 or None in names:
            shared = self.shared.get(field, {}).get("names", {}).get(value)
            if shared and names == {None}:
                self.put(look, site.node, shared)
                self.used["shared", field].add(value)
                self.count["steps"] += 1
                return
            self.left["a step several dispatchers name differently" if len(names) > 1 else "a step no switch runs"] += 1
            return
        self.put(look, site.node, names.pop())
        self.count["steps"] += 1

    def cases(self, one):
        for label, value in one.labels:
            single = value // 2 if one.twice and value % 2 == 0 else value
            family = self.of_place.get(one.field)
            name_ = one.names.get(single)
            if family:
                name_ = self.families[family - 1].get("names", {}).get(single)
                if name_:
                    self.used[family].add(single)
            if name_ is None:
                self.left["a case that runs no function of its own"] += 1
                continue
            node = bared(label)
            if node.kind == "binary" and node.value == "&":
                node = bared(node.parts[0])
            node.kind, node.parts = "name", []
            node.value = name_
            if one.twice:
                node.kind, node.value, node.parts = "binary", "*", [name(name_), Expression("number", "2", [], 0, 0)]
            self.count["cases"] += 1
            self.changed.add(one.function)

    def put(self, look, node, text):
        node.kind, node.value, node.parts = "name", text, []
        self.changed.add(look.name)

    def in_family(self, look, site, number, value):
        family = self.families[number - 1]
        names, bits = family.get("names", {}), family.get("bits", {})
        how = site.how
        if site.function in family.get("not in", ()):
            self.used["not in", number].add(site.function)
            return
        if 0x7F < value < 0x100 and value - 0x100 in names and site.how == "=" and site.place[0] == "field":
            value -= 0x100                          # (a byte with its sign)
        masking = how.lstrip("~") in ("&", "&=", "|", "|=", "^", "^=", "masked")
        if value in names and not (masking and bits):
            if masking and not bits:
                self.left[f"{titled(family)}: bits of one"] += 1
                return
            self.used[number].add(value)
            self.put(look, site.node, names[value])
            self.count[titled(family)] += 1
            return
        if value == 0:
            return
        if not bits or how == "+":
            self.left[f"{titled(family)}: no name"] += 1
            return
        inverted = how in ("&", "&=") and (site.place[0] != "var" or look.narrow(site.place)) \
            and self.kept(value, bits, family.get("width", 8))
        rest = (~value & (1 << family.get("width", 8)) - 1) if inverted else value
        taken = []
        if how not in ("&", "&=") and not how.startswith("~"):
            for mask, values in family.get("fields", {}).items():
                if rest & mask in values:
                    taken.append((rest & mask, True))
                    rest &= ~mask
        for bit in sorted(bits, reverse=True):
            if rest & bit == bit:
                taken.append((bit, False))
                rest &= ~bit
        if not taken or inverted and rest:
            self.left[f"{titled(family)}: no name"] += 1
            return
        known = {**{(value, True): name_ for values in family.get("fields", {}).values() for value, name_ in values.items()},
                 **{(bit, False): name_ for bit, name_ in bits.items()}}
        taken = sorted(taken, reverse=True)
        self.used[number] |= {("bit", *one) for one in taken}
        node = name(known[taken[0]])
        for one in taken[1:]:
            node = binary("|", node, name(known[one]))
        if rest:
            node = binary("|", node, Expression("number", f"0x{rest:X}u" if rest > 9 else f"{rest}u", [], 0, 0))
        plain = node.kind == "name"
        if inverted:
            node = Expression("unary", "~", [node if plain else paren(node)], 0, 0)
        elif not plain and (how in ("&", "^", "masked") or how.startswith("~") or how in COMPARED):
            node = paren(node)
        target = site.node
        target.kind, target.value, target.parts = node.kind, node.value, node.parts
        self.changed.add(look.name)
        self.count[titled(family)] += 1

    @staticmethod
    def kept(value, bits, width):
        """True for a mask that says what goes: "flags & 0xBFu" takes one named bit away"""
        gone = ~value & (1 << width) - 1
        known = 0
        for bit in bits:
            if gone & bit == bit:
                known |= bit
        return known == gone and (value not in bits)

    # ---- what the rules say of nothing ----

    def unused(self):
        """Stops for a rule that matches nothing; the names no number of the code has are only said"""
        places = {spelled(place) for look in self.program.looks.values()
                  for place in [site.place for site in look.sites if site.place] + [end for one in look.copies for end in one[:2]]}
        places |= {pointed(site.place) for look in self.program.looks.values() for site in look.sites if site.place}
        gone = [place for place in self.of_place if place not in places]
        gone += [f"the word {self.words[number][1]}" for number in range(len(self.words)) if not self.used.get(("word", number))]
        gone += [f"{function} {value}" for function, value in self.renamed if (function, value) not in self.used["renamed"]]
        gone += [function for number, family in enumerate(self.families, 1) for function in family.get("not in", ())
                 if function not in self.used["not in", number]]
        gone += [f"the other object {self.others[number][1:3]}" for number in range(len(self.others))
                 if not self.used.get(("other", number))]
        gone += [field for field in self.program.alike if field not in self.program.alike_seen]
        gone += [field for field in self.shared if not self.used.get(("shared", field))]
        if gone:
            raise SystemExit("NUMBERS: rules that match nothing: " + ", ".join(gone))
        return [name_ for number, family in enumerate(self.families, 1) if not family.get("whole")
                for value, name_ in [*family.get("names", {}).items(),
                                     *((("bit", bit, False), name_) for bit, name_ in family.get("bits", {}).items())]
                if value not in self.used.get(number, ()) and name_ not in self.taken]

    # ---- the header's lines ----

    def lines(self):
        found = []
        for number, family in enumerate(self.families, 1):
            used = self.used.get(number)
            if not used:
                continue
            found.append("")
            found.append(f"/* {family['name']} */")
            known = {("bit", bit, False): name_ for bit, name_ in family.get("bits", {}).items()}
            known.update({("bit", value, True): name_ for values in family.get("fields", {}).values()
                          for value, name_ in values.items()})
            bits = sorted((one[1], known[one]) for one in used if isinstance(one, tuple) and known[one] not in self.taken)
            values = sorted(one for one in (family["names"] if family.get("whole") else used)
                            if not isinstance(one, tuple) and family["names"][one] not in self.taken)
            if not bits and not values:
                del found[-2:]                      # (the header has them already)
                continue
            found += [f"#define {name_} 0x{bit:X}u" for bit, name_ in bits]
            values = [value for value in values if family["names"][value] not in {name_ for _, name_ in bits}]
            if family.get("macros"):
                found += [f"#define {family['names'][value]} 0x{value:X}u" for value in values]
            elif values:
                found += enumeration({value: family["names"][value] for value in values}, True)
        for (_, field), values in sorted((key, one) for key, one in self.used.items()
                                         if isinstance(key, tuple) and key[0] == "shared"):
            names = self.shared[field]["names"]
            found += ["", f"/* {self.shared[field]['name']} */"] + enumeration({value: names[value] for value in values}, True)
        done = {self.shared[key[1]]["names"][value] for key, values in self.used.items()
                if isinstance(key, tuple) and key[0] == "shared" for value in values}
        for names in self.lists.values():
            owners = [one for one in self.program.dispatchers if one.names is names]
            if not owners:
                continue                            # (another switch's names are used there: SAME_AS)
            family = self.of_place.get(owners[0].field)
            new = {value: name_ for value, name_ in sorted(names.items()) if name_ not in done
                   and not family}
            if not new:
                continue
            done |= set(new.values())
            what = owners[0].field or "what it is asked for"
            found += ["", f"/* {owners[0].function}: {what} */"] + enumeration(new, False)
        return found


def joined(stem, name_):
    """A dispatcher's name before a step's, without the words both have"""
    stem, words = stem.split("_"), name_.split("_")
    if words[:len(stem)] == stem:
        return name_
    while len(words) > 1 and stem[:1] == words[:1] and words[0] not in stem[1:]:
        same = 0
        while same < min(len(stem), len(words) - 1) and stem[same] == words[same]:
            same += 1
        words = words[same:]
        break
    for size in range(min(len(stem), len(words)), 0, -1):
        if stem[-size:] == words[:size]:
            words = words[size:]
            break
    return "_".join(stem + words)


def titled(family):
    """A family's name for the report, without what its values are"""
    return re.split("[:;,]", family["name"])[0]


def enumeration(names, hexadecimal):
    lines = [f"\t{name_} = {f'0x{value:X}' if hexadecimal and value > 9 else value}," for value, name_ in sorted(names.items())]
    return ["enum", "{"] + lines + ["};"]


def tidy(texts, prototypes, parts, opened, said, report=print):
    """The program's C and prototypes ({entry: text}), changed; see plainer.py"""
    units, keys = {}, {}
    for key, text in texts.items():
        unit = Unit(text)
        if unit.function.body is None or not unit.same:
            continue
        units[unit.name], keys[key] = unit, unit.name
    program = Program(units, said.get("ALIKE", {}))
    # (a comment may say one of the names this gives: it is not taken by that)
    taken = set(re.findall(r"\b[A-Z][A-Z0-9_]+\b", re.sub(r"/\*.*?\*/", "", "\n".join([*texts.values(), *parts.numbers]), flags=re.S)))
    naming = Naming(program, said, taken)
    naming.run()
    report(f"numbers:    {sum(naming.count.values())} by name: "
           + ", ".join(f"{count} {what}" for what, count in naming.count.most_common()))
    unused = naming.unused()
    parts.numbers += naming.lines()
    if unused:
        report(f"            {len(unused)} names no number has: " + ", ".join(unused))
    report("            left: " + ", ".join(f"{count} {what}" for what, count in naming.left.most_common()))
    return {key: units[keys[key]].text() if keys.get(key) in naming.changed else text for key, text in texts.items()}, prototypes
