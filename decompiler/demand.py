# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        demand.py
Description: what no routine reads of what the program's routines give one another, gone: the register a routine left as it
             was, which the C hands back, takes and passes on from one function to the next
Version:     0.1.0
Created:     30-12-2026
Modified:    30-12-2026
Author:      Sebastian Toyos

A game's profile turns it on (DEMAND = True). It is a step over the C the decompiler has written, after handed.py's. A
processor's registers hold something whether anyone wants it or not: a routine that reads one before it sets it on some
way through takes it as a parameter, one after which it is read hands it back, and between them goes what an earlier
routine happened to leave ("states = OBJECT(goon_hat_update(object, state));"), through hundreds of functions, for no one.

demanded() works out, for the whole program at once, what is really read: a value is where it decides something (a test, a
place of the memory, a call of the runtime), and what it is worked out from is only where it is itself: a parameter, where
its function reads it for such a thing; a result, where a caller does; what a pointer to a caller's variable leaves there,
where that caller reads the variable afterwards. It starts with nothing read and adds what is, until nothing more is.

What is not goes: a result (the function is void), a parameter (and what its calls give there), a pointer to a variable no
one reads afterwards (a variable of the function's own), and every value put in a variable for no one.
"""
import re

from . import copies
from .c_text import Expression, Statement
from .copies import bare, block_of, said
from .handed import clean
from .leftovers import Unit
from .steady import Whole, settled, steady_step, told

ENDS = {"unreachable", "invalid_jump"}         # calls that do not come back


def is_out(kind, stars):
    """True for a parameter that points at a variable of the caller's"""
    return stars == 2 or stars == 1 and not kind.startswith(("struct", "const"))


def macro(name):
    return name.upper() == name


class Function:
    """What demanded() keeps of a function"""

    def __init__(self, unit):
        self.unit, self.name = unit, unit.name
        function = unit.function
        self.params = [(name, is_out(kind, stars)) for kind, stars, name, *_ in function.params]
        self.outs = {name for name, out in self.params if out}
        self.locals = {name for name, out in self.params if not out}
        self.types = {("*" + name if is_out(kind, stars) else name): (kind, stars - is_out(kind, stars))
                      for kind, stars, name, *_ in function.params}
        for statement in unit.statements():
            if statement.kind == "declare":
                self.locals |= {name for name, _, _ in statement.names}
                self.types.update({name: (statement.type, stars) for name, stars, _ in statement.names})
        self.result = function.type != "void" or bool(function.stars)
        self.gives = (function.type, function.stars)
        self.calls = set()
        self.loose = set()                     # variables two pointers may point at, or whose address goes somewhere else
        self.kept = set()                      # variables whose address goes where it is not followed: always read


RESULT = "return"                              # the name a condition gives a call's own result


def truth(node):
    """Whether a constant is not 0; None for what is no constant"""
    value = copies.number_of(bare(node))
    return None if value is None else bool(value)


def holds(into, value):
    """True if a variable of the type 'into' has every value of one of the type 'value': it is 0 only where that is"""
    if into == value:
        return True
    widths = [re.fullmatch(r"u?int(\d+)_t", kind) for kind, _ in (into, value)]
    return not into[1] and not value[1] and all(widths) and int(widths[0][1]) >= int(widths[1][1])


class Walk:
    """The function's variables that are read later, backwards through it: a set of (name, None, or where only the function's
    caller may read it, when it ends: (the place of the pointer it is left at, and, after it, a flag it is given and True or
    False: where that is, or is not, 0 then);
    the condition: None, or (a variable, True or False): only read if that one is, or is not, 0
    here). "if (found == 0u) return; use(player);" reads player only where found is not 0, and a call that leaves player as
    it was only where it leaves found at 0 needs nothing in it"""

    def __init__(self, program, function, mark=None):
        self.program, self.function = program, function
        self.mark = mark                       # {id of an assignment, a step or a call: whether what it gives is read}

    def note(self, node, live):
        if self.mark is not None:
            self.mark[id(node)] = self.mark.get(id(node), False) or live

    # ---- the set ----

    def read(self, live, name):
        """True if something reads 'name' later (the function's caller too, where one does)"""
        if name in self.function.kept:
            return True
        return any(one == name and (end is None or self.wanted(end)) for one, end, _ in live)

    def type_of(self, name):
        return self.function.gives if name == RESULT else self.function.types[name]

    def wanted(self, end):
        """True if some caller reads what the function leaves in the place 'end' is of"""
        return (self.function.name, ("out", end[0])) in self.program.read

    def copied(self, live, target, value, want):
        """What is read before "target = value;", of what is after it"""
        source = self.variable(value)
        read = want or self.read(live, target)
        before = self.without(live, target, value)
        if source is None or not read or target in self.function.kept:
            return self.expression(value, before, read)
        same = holds(self.function.types[target], self.function.types[source]) and source not in self.function.kept
        for one, end, when in live:
            if one == target:
                when = when if when is None or when[0] != target else (source, when[1]) if same else None
                before = before | {(source, end, when)}
        return before | {(source, None, None)} if want else before

    def without(self, live, name, value=None):
        """What is read before "name = value;": nothing of what it had; what is read by whether it is 0, by what 'value' says"""
        if not any(one == name or when is not None and when[0] == name for one, _, when in live):
            return live
        known = truth(value) if value is not None else None
        other = self.variable(value) if value is not None else None
        if other is not None and (other in self.function.kept
                                  or not holds(self.type_of(name), self.function.types[other])):
            other = None
        found = set()
        for one, end, when in live:
            if one == name:
                continue
            if when is not None and when[0] == name:
                if known is not None:
                    if known != when[1]:
                        continue
                    when = None
                else:
                    when = None if other is None else (other, when[1])
            found.add((one, end, when))
        return found

    # ---- expressions ----

    def variable(self, node):
        """The name of the function's own variable 'node' is ("*p_x" where p_x points at a caller's), or None"""
        node = bare(node)
        if node.kind == "name" and node.value in self.function.locals:
            return node.value
        if node.kind == "unary" and node.value == "*" and bare(node.parts[0]).kind == "name" \
                and bare(node.parts[0]).value in self.function.outs:
            return "*" + bare(node.parts[0]).value
        return None

    def pointed(self, node):
        """The variable a call is given the address of: "&x", or the function's own p_x"""
        node = bare(node)
        if node.kind == "unary" and node.value == "&":
            return self.variable(node.parts[0])
        if node.kind == "name" and node.value in self.function.outs:
            return "*" + node.value
        return None

    def expression(self, node, live, want):
        """What is read later before 'node' runs: 'live' is what is after it, 'want' whether its value is"""
        kind = node.kind
        if kind in ("number", "text", "string"):
            return live
        if kind == "name":
            name = node.value
            if name in self.function.outs:
                self.function.kept.add("*" + name)
                return live | {("*" + name, None, None)}
            return live | {(name, None, None)} if want and name in self.function.locals else live
        if kind == "assign":
            target, value = self.variable(node.parts[0]), node.parts[1]
            if target is None:
                return self.expression(value, self.expression(node.parts[0], live, True), True)
            read = want or self.read(live, target)
            self.note(node, read)
            if node.value != "=":
                return self.expression(value, self.without(live, target) if not read else self.unknown(live, target), read) \
                    | ({(target, None, None)} if read else set())
            inner = bare(value)
            while inner.kind == "cast":
                inner = bare(inner.parts[0])
            if inner.kind == "call" and inner.parts[0].kind == "name" and inner.parts[0].value in self.program.functions:
                known = holds(self.function.types[target], self.program.functions[inner.parts[0].value].gives) \
                    and not any(part.kind == "cast" for part in value.walk() if not any(part is one for one in inner.walk()))
                live = self.unknown(live, RESULT)
                live = {(one, end, ((RESULT, when[1]) if known else None) if when is not None and when[0] == target else when)
                        for one, end, when in live if one != target}
                return self.call(inner, live, read)
            return self.copied(live, target, value, want)
        if kind == "postfix" and node.value in ("++", "--") or kind == "unary" and node.value in ("++", "--"):
            target = self.variable(node.parts[0])
            if target is None:
                return self.expression(node.parts[0], live, True)
            read = want or self.read(live, target)
            self.note(node, read)
            return self.unknown(live, target) | {(target, None, None)} if read else self.without(live, target)
        if kind == "call":
            return self.call(node, live, want)
        if kind == "binary" and node.value in ("&&", "||"):
            does = want or self.does(node.parts[1])
            return self.expression(node.parts[0], live | self.expression(node.parts[1], live, want), does)
        if kind == "ternary":
            does = want or self.does(node.parts[1]) or self.does(node.parts[2])
            return self.expression(node.parts[0], self.expression(node.parts[1], live, want)
                                   | self.expression(node.parts[2], live, want), does)
        target = self.variable(node)
        if target is not None:
            return live | {(target, None, None)} if want else live
        if kind == "unary" and node.value == "&" and self.variable(node.parts[0]) is not None:
            self.function.kept.add(self.variable(node.parts[0]))
            return live | {(self.variable(node.parts[0]), None, None)}
        for part in reversed(node.parts):
            live = self.expression(part, live, want)
        return live

    @staticmethod
    def unknown(live, name):
        """The same with nothing known of 'name', which changes here"""
        return {(one, end, None if when is not None and when[0] == name else when) for one, end, when in live}

    @staticmethod
    def does(node):
        """True where 'node' does something besides giving a value"""
        return any(part.kind == "assign" or part.kind in ("postfix", "unary") and part.value in ("++", "--")
                   or part.kind == "call" and not (part.parts[0].kind == "name" and macro(part.parts[0].value))
                   for part in node.walk())

    def test(self, node, if_true, if_false):
        """What is read before a condition, of what is after it where it holds and where it does not"""
        node = bare(node)
        if node.kind == "binary" and node.value == "&&":
            return self.test(node.parts[0], self.test(node.parts[1], if_true, if_false), if_false)
        if node.kind == "binary" and node.value == "||":
            return self.test(node.parts[0], if_true, self.test(node.parts[1], if_true, if_false))
        if node.kind == "unary" and node.value == "!":
            return self.test(node.parts[0], if_false, if_true)
        if node.kind == "binary" and node.value in ("==", "!=") and copies.number_of(node.parts[1]) == 0:
            inner = bare(node.parts[0])
            if self.variable(inner) is not None:
                return self.test(inner, if_false, if_true) if node.value == "==" else self.test(inner, if_true, if_false)
        called = node.kind == "call" and node.parts[0].kind == "name" and node.parts[0].value in self.program.functions
        name = RESULT if called else self.variable(node)
        if name is None or name in self.function.kept:
            return self.expression(node, if_true | if_false, True)
        if called:
            if_true, if_false = self.unknown(if_true, RESULT), self.unknown(if_false, RESULT)
        both = if_true & if_false
        found = both if called else {(name, None, None)} | both
        for some, way in ((if_true, True), (if_false, False)):
            for one, end, when in some - both:
                if when is None:
                    found.add((one, end, (name, way)))
                elif when[0] != name or when[1] == way:
                    found.add((one, end, when))
        return self.call(node, found, True) if called else found

    def call(self, node, live, want):
        program = self.program
        name = node.parts[0].value if node.parts[0].kind == "name" else None
        given = node.parts[1:]
        called = program.functions.get(name)
        if name in ENDS:
            live = set()
        if called is None:
            live = self.unknown(live, RESULT)
            want = want or name is None or not macro(name)
            for part in reversed(given):
                live = self.expression(part, live, want)
            return live if name is not None else self.expression(node.parts[0], live, True)
        self.function.calls.add(name)
        self.note(node, want)
        if want:
            program.ask(name, "result")
        points = {}                            # the variables the call is given to leave something in: their places
        plain = []
        for place, part in enumerate(given):
            if not called.params[place][1]:
                plain.append((place, part))
                continue
            variable = self.pointed(part)
            if variable is None or variable in points:
                program.ask(name, ("out", place))
                program.ask(name, ("in", place))
                live = self.expression(part, live, True)
                if variable is not None:
                    self.function.kept.add(variable)
                continue
            points[variable] = place
            if self.read(live, variable):
                program.ask(name, ("out", place))
        found = set()
        for one, end, when in live:
            place = points.get(one)
            flag = None if when is None else RESULT if when[0] == RESULT else points.get(when[0])
            if place is not None and one not in self.function.kept:
                left = ("left", place) if flag is None else ("left", place, flag, when[1])
                if (name, left) not in program.read:
                    continue
            found.add((one, end, None if flag is not None else when))
        live = found | {(variable, None, None) for variable, place in points.items() if (name, ("in", place)) in program.read}
        for place, part in reversed(plain):
            live = self.expression(part, live, (name, ("param", place)) in program.read)
        return live

    # ---- the statements ----

    def sequence(self, statements, live, breaks, continues):
        for statement in reversed(statements):
            live = self.statement(statement, live, breaks, continues)
        return live

    def around(self, turn):
        start = set()
        while True:
            new = turn(start)
            if new <= start:
                return start
            start = start | new

    def statement(self, statement, live, breaks, continues):
        kind, nodes = statement.kind, statement.expressions
        if kind == "expression":
            return self.expression(nodes[0], live, False)
        if kind == "declare":
            for name, _, value in reversed(statement.names):
                if value is not None:
                    live = self.copied(live, name, value, False)
            return live
        if kind == "return":
            live = set(self.end)
            if not nodes:
                return live
            want = (self.function.name, "result") in self.program.read
            inner = bare(nodes[0])
            if inner.kind == "call" and inner.parts[0].kind == "name" and inner.parts[0].value in self.program.functions:
                return self.call(inner, live, want)
            return self.expression(nodes[0], self.without(live, RESULT, nodes[0]), want)
        if kind == "block":
            return self.sequence(statement.body, live, breaks, continues)
        if kind == "if":
            return self.test(nodes[0], self.sequence(statement.body, live, breaks, continues),
                             self.sequence(statement.other, live, breaks, continues))
        if kind == "while":
            return self.around(lambda start: self.test(
                nodes[0], self.sequence(statement.body, start, live, start), live if nodes[0].kind != "number" else set()))
        if kind == "do":
            def turn(start):
                test = self.test(nodes[0], start, live)
                return self.sequence(statement.body, test, live, test)
            return self.around(turn)
        if kind == "for":
            def turn(start):
                step = self.expression(nodes[1], start, False) if len(nodes) > 1 else start
                body = self.sequence(statement.body, step, live, step)
                return self.test(nodes[0], body, live) if nodes else body
            start = self.around(turn)
            for first in reversed(statement.other):
                start = self.statement(first, start, set(), set())
            return start
        if kind == "switch":
            now, entry, default = live, set(), False
            for inner in reversed(statement.body[0].body):
                if inner.kind == "case":
                    entry = entry | now
                    default = default or not inner.expressions
                else:
                    now = self.statement(inner, now, live, continues)
            return self.expression(nodes[0], entry | (set() if default else live), True)
        if kind == "jump" and statement.value in ("break", "continue"):
            return breaks if statement.value == "break" else continues
        if kind == "case":
            return live
        raise SystemExit(f"DEMAND: a {kind} is not followed")

    def at_end(self):
        """What may be read when the function ends: what its callers' variables hold, and that by what each flag says"""
        outs = [(place, "*" + name) for place, (name, out) in enumerate(self.function.params) if out]
        flags = outs + ([(RESULT, RESULT)] if self.function.result else [])
        return {(name, (place,), None) for place, name in outs} \
            | {(name, (place, at, way), (flag, way)) for place, name in outs for at, flag in flags if flag != name
               for way in (True, False)}

    def run(self):
        function, program = self.function, self.program
        self.end = self.at_end()
        places = {("*" + name if out else name): (place, out) for place, (name, out) in enumerate(function.params)}
        # (each by itself: "x if found" and "x" are not one: what is left there, and what is left there where it says so)
        live = self.sequence(function.unit.function.body, self.end, set(), set())
        for one, end, when in live:
            if one not in places:
                continue
            place, out = places[one]
            if out and end is not None and end[0] == place:    # (left there as it was, whatever the flag held at the start)
                program.ask(function.name, ("left", *end))
            elif end is None or self.wanted(end):
                program.ask(function.name, ("in" if out else "param", place))


class Program:
    """What of the program's functions is read: 'read' has (function, "result"), (function, ("param", place)),
    (function, ("in", place)): what a pointer points at, before the call, and (function, ("out", place)): after it"""

    def __init__(self, units, given=()):
        self.functions = {name: Function(unit) for name, unit in units.items()}
        self.read, self.pending = set(), []
        self.callers = {name: set() for name in self.functions}
        for function in self.functions.values():
            for statement in function.unit.statements():
                for node in statement.expressions:
                    for part in node.walk():
                        if part.kind == "call" and part.parts[0].kind == "name" and part.parts[0].value in self.functions:
                            self.callers[part.parts[0].value].add(function.name)
        self.find_loose()
        for name in given:                     # (the functions the runtime calls: everything of theirs)
            for place, (_, out) in enumerate(self.functions[name].params):
                self.read |= {(name, (what, place)) for what in (("in", "out") if out else ("param",))}
            self.read.add((name, "result"))

    def find_loose(self):
        """Function.loose of every function; what two pointers of a function's may point at is always read"""
        twice, sites = set(), []
        for function in self.functions.values():
            walk = Walk(self, function)
            for statement in function.unit.statements():
                for node in statement.expressions:
                    self.loose_in(walk, node, sites)
        for name, called, points in sites:
            twice |= {(called, one, other) for one in points for other in points if one < other and points[one] == points[other]}
        again = True
        while again:
            again = False
            for name, called, points in sites:
                places = {"*" + one: place for place, (one, out) in enumerate(self.functions[name].params) if out}
                for one in points:
                    for other in points:
                        pair = tuple(sorted((places.get(points[one], -1), places.get(points[other], -1))))
                        if one < other and (name, *pair) in twice and (called, one, other) not in twice:
                            twice.add((called, one, other))
                            again = True
        for name, *places in twice:
            function = self.functions[name]
            names = {"*" + function.params[place][0] for place in places}
            function.loose |= names
            function.kept |= names

    def loose_in(self, walk, node, sites):
        function = walk.function
        own = {}
        if node.kind == "call" and node.parts[0].kind == "name":
            called = self.functions.get(node.parts[0].value)
            for place, part in enumerate(node.parts[1:]):
                variable = walk.pointed(part)
                if variable is not None and (called is None or called.params[place][1]):
                    own[place] = variable
            if called is not None:
                sites.append((function.name, called.name, own))
            for variable in own.values():
                if list(own.values()).count(variable) > 1:
                    function.loose.add(variable)
        elif node.kind == "unary" and node.value == "&" and walk.variable(node.parts[0]) is not None:
            function.loose.add(walk.variable(node.parts[0]))
            return
        elif node.kind == "unary" and node.value == "*" and walk.variable(node) is not None:
            return
        elif node.kind == "name" and node.value in function.outs:
            function.loose.add("*" + node.value)
        for place, part in enumerate(node.parts[1:] if node.kind == "call" else node.parts):
            if node.kind != "call" or place not in own:
                self.loose_in(walk, part, sites)

    def ask(self, name, what):
        if (name, what) in self.read:
            return
        self.read.add((name, what))
        # (what is read of the function's own after it runs changes what it reads; what it reads, its callers)
        again = {name} if what == "result" or what[0] == "out" else self.callers[name]
        for one in again:
            if one not in self.waiting:
                self.waiting.add(one)
                self.pending.append(one)

    def demanded(self):
        self.pending = list(self.functions)
        self.waiting = set(self.pending)
        while self.pending:
            name = self.pending.pop()
            self.waiting.discard(name)
            function = self.functions[name]
            kept = len(function.kept)
            Walk(self, function).run()
            while len(function.kept) != kept:
                kept = len(function.kept)
                Walk(self, function).run()
        return self.read


# ---- what is not read, gone ----

def effects(node):
    """The calls of an expression that do something, in the order it makes them; None where one of them is only made if
    another part of it says so"""
    if node.kind == "call" and not (node.parts[0].kind == "name" and macro(node.parts[0].value)) or node.kind == "assign" \
            or node.kind in ("postfix", "unary") and node.value in ("++", "--"):
        return [node]
    if (node.kind == "binary" and node.value in ("&&", "||") or node.kind == "ternary") \
            and any(Walk.does(part) for part in node.parts[1:]):
        return None
    found = []
    for part in node.parts:
        inner = effects(part)
        if inner is None:
            return None
        found += inner
    return found


def statement_of(node):
    new = Statement("expression", 0)
    new.expressions = [node]
    return new


def branch(statements):
    """What an if or a loop has as its one statement"""
    if len(statements) == 1 and statements[0].kind in ("expression", "return", "jump", "block"):
        return statements
    return [block_of(statements)]


class Rewrite:
    """One function without what Program.read has not"""

    def __init__(self, program, function, fixed):
        self.program, self.function, self.fixed = program, function, fixed
        self.mark = {}
        Walk(program, function, self.mark).run()
        self.changed = 0

    def unread(self, name, place, out):
        """True for a parameter that goes"""
        if (name, place) in self.fixed:
            return False
        read = self.program.read
        return (name, ("in", place)) not in read and (name, ("out", place)) not in read if out \
            else (name, ("param", place)) not in read

    def calls(self, node):
        """The arguments no one reads, out of every call in the expression"""
        for part in node.walk():
            if part.kind != "call" or part.parts[0].kind != "name":
                continue
            called = self.program.functions.get(part.parts[0].value)
            if called is None:
                continue
            kept = [one for place, one in enumerate(part.parts[1:])
                    if not self.unread(called.name, place, called.params[place][1])]
            if len(kept) != len(part.parts) - 1:
                part.parts = [part.parts[0], *kept]
                self.changed += 1

    def alone(self, node):
        """The statements left of an expression whose value no one reads"""
        found = effects(node)
        if found is None:
            raise SystemExit(f"DEMAND: {self.function.name}: a value no one reads, of a call made or not: {said(node)}")
        return [statement_of(one) for one in found]

    def expression(self, statement):
        node = statement.expressions[0]
        inner = bare(node)
        if inner.kind == "assign" and not self.mark.get(id(inner), True):
            self.changed += 1
            return self.alone(inner.parts[1])
        if inner.kind in ("postfix", "unary") and inner.value in ("++", "--") and not self.mark.get(id(inner), True):
            self.changed += 1
            return []
        return [statement]

    def statements(self, some, last=False):
        """'last': nothing of the function comes after them"""
        done = []
        for place, statement in enumerate(some):
            kind = statement.kind
            if kind == "expression":
                done += self.expression(statement)
                continue
            if kind == "declare":
                for at, (name, stars, value) in enumerate(statement.names):
                    if value is not None and name not in self.first \
                            and any(part.kind == "unary" and part.value == "*"
                                    or part.kind == "name" and part.value in self.dropped for part in value.walk()):
                        statement.names[at] = (name, stars, zero(statement.type, stars))
                        self.changed += 1
                statement.expressions = [value for _, _, value in statement.names if value is not None]
            elif kind == "return" and statement.expressions and self.void:
                done += self.alone(statement.expressions[0])
                statement.expressions = []
            elif kind in ("if", "while", "do", "for", "block", "switch"):
                body = self.statements(statement.body)
                if kind in ("block", "switch"):
                    statement.body = body
                else:
                    statement.body = branch(body)
                    if statement.other and kind == "if":
                        other = self.statements(statement.other)
                        # (an else with nothing in it is none)
                        statement.other = [] if not other else other if len(other) == 1 and other[0].kind == "if" \
                            else branch(other)
            done.append(statement)
        return done

    def run(self):
        function = self.function
        unit = function.unit
        self.void = function.result and (function.name, "result") not in self.program.read \
            and (function.name, "result") not in self.fixed
        # the variables whose first value is read
        self.first = self.live_at_start()
        gone = [place for place, (_, out) in enumerate(function.params) if self.unread(function.name, place, out)]
        params = unit.function.params
        self.dropped = {params[place][2] for place in gone}
        unit.function.body = self.statements(unit.function.body)
        if self.void and unit.function.body and unit.function.body[-1].kind == "return":
            unit.function.body.pop()
        for statement in unit.statements():
            for node in statement.expressions:
                self.calls(node)
        own = []
        for place in gone:
            kind, stars, name, *_ = params[place]
            if function.params[place][1]:
                own.append((name, kind, stars - 1, True))
            else:
                own.append((name, kind, stars, False))
        unit.function.params = [one for place, one in enumerate(params) if place not in gone]
        if self.void:
            unit.function.type, unit.function.stars = "void", 0
        for name, kind, stars, out in own:
            self.own(name, kind, stars, out)
        self.gone = gone
        return bool(gone or self.void or self.changed)

    def live_at_start(self):
        """The function's variables read before anything is put in them: of those that start as what a pointer points at"""
        body = [statement for statement in self.function.unit.function.body if statement.kind != "declare"]
        walk = Walk(self.program, self.function)
        walk.end = walk.at_end()
        return {name for name, end, _ in walk.sequence(body, walk.end, set(), set()) if end is None or walk.wanted(end)} \
            | self.function.kept

    def own(self, name, kind, stars, out):
        """A parameter no one gives anything in, which the function still uses, as a variable of its own"""
        unit = self.function.unit
        used = [part for statement in unit.statements() for node in statement.expressions for part in node.walk()
                if part.kind == "name" and part.value == name]
        if not used:
            return
        names = {one for statement in unit.statements() if statement.kind == "declare" for one, _, _ in statement.names} \
            | {one[2] for one in unit.function.params}
        new = name
        if out:
            new = re.sub(r"^p_", "", name)
            while new in names:
                new += "_2"
            for statement in unit.statements():
                statement.expressions = [self.pointer(node, name, new) for node in statement.expressions]
                statement.names = [(one, count, value if value is None else self.pointer(value, name, new))
                                   for one, count, value in statement.names]
        first = Statement("declare", 0)
        first.type, first.names = kind, [(new, stars, zero(kind, stars))]
        first.expressions = [first.names[0][2]]
        same = next((one for one in unit.function.body if one.kind == "declare" and one.type == kind), None)
        if same is None:
            unit.function.body.insert(0, first)
        else:
            same.names = same.names + first.names
            same.expressions = [value for _, _, value in same.names if value is not None]

    def pointer(self, node, name, new):
        """'node' with "*name" as "new", and the pointer itself, which only a call is given, as "&new\""""
        if node.kind == "unary" and node.value == "*" and bare(node.parts[0]).kind == "name" \
                and bare(node.parts[0]).value == name:
            return Expression("name", new, [], 0, 0)
        if node.kind == "name" and node.value == name:
            return Expression("unary", "&", [Expression("name", new, [], 0, 0)], 0, 0)
        node.parts = [self.pointer(part, name, new) for part in node.parts]
        if node.kind == "paren" and node.parts[0].kind == "name" and node.parts[0].value == new:
            return node.parts[0]
        return node


def zero(kind, stars):
    if stars:
        return Expression("name", "NULL", [], 0, 0)
    return Expression("number", "0", [], 0, 0)


def new_line(unit, prototypes, gone, void):
    """The function's first line and its prototype without the parameters in the places 'gone', and with no result"""
    old = unit.head.rstrip("\n").rsplit("\n", 1)[-1]
    start, words = re.match(r"^(.*)\(([^()]*)\)$", old).groups()
    words = [word for place, word in enumerate(words.split(", ")) if place not in gone]
    if void:
        start = re.sub(r"^.*?(\w+(\(\w+\))?)$", r"void \1", start)
    new = f"{start}({', '.join(words) or 'void'})"
    unit.set_head(old + "\n", new + "\n")
    if not any(old + ";" in one for one in prototypes):
        raise SystemExit(f"DEMAND: {unit.name}: no prototype")
    return [one.replace(old + ";", new + ";") for one in prototypes]


def steady_rounds(units, handlers, prototypes, changed, count):
    program = Program(units, handlers)
    changed |= told(Whole(program, set(handlers)), program, set(handlers), count)
    while True:
        some, prototypes = steady_step(Program(units, handlers), set(handlers), prototypes, new_line, count)
        for name in some:
            units[name].tidy()
        changed |= some
        if not some:
            return prototypes


def demanded_texts(texts, prototypes, handlers, report=print):
    """The C of the program ({key: C of a function}, its prototypes) without what no one reads. 'handlers': the functions
    the runtime calls"""
    units, keys = {}, {}
    for key, text in texts.items():
        unit = Unit(text)
        units[unit.name], keys[unit.name] = unit, key
        if not unit.same and unit.function.body:
            raise SystemExit(f"DEMAND: {unit.name}: not written back as it was")
    changed, count = set(), {"results": 0, "parameters": 0, "pointers": 0, "steady": 0, "back": 0, "told": []}
    for name, unit in units.items():
        if settled(unit):
            changed.add(name)
            unit.tidy()
    while True:
        prototypes = steady_rounds(units, handlers, prototypes, changed, count)
        program = Program(units, handlers)
        read = program.demanded()
        # (an argument that does something stays, and with it what is read of it)
        fixed = set()
        for function in program.functions.values():
            for statement in function.unit.statements():
                for node in statement.expressions:
                    for part in node.walk():
                        if part.kind == "call" and part.parts[0].kind == "name" and part.parts[0].value in program.functions:
                            called = program.functions[part.parts[0].value]
                            fixed |= {(called.name, place) for place, one in enumerate(part.parts[1:])
                                      if (called.name, ("param", place)) not in read
                                      and not called.params[place][1] and Walk.does(one)}
        done = 0
        rewrites = [Rewrite(program, function, fixed) for function in program.functions.values()]
        for one in rewrites:
            function = one.function
            if not one.run():
                continue
            done += 1
            changed.add(function.name)
            if one.gone or one.void:
                prototypes = new_line(function.unit, prototypes, set(one.gone), one.void)
                count["results"] += one.void
                for place in one.gone:
                    count["pointers" if function.params[place][1] else "parameters"] += 1
            function.unit.changed = True
        for one in rewrites:
            if one.function.unit.name in changed:
                one.function.unit.tidy()
        if not done:
            break
    whole = [unit.text() for unit in units.values()]
    results, known = copies.result_types(whole), copies.Program(whole)
    for name in sorted(changed):
        clean(units[name], results, known)
    left = {node.parts[0].value for unit in units.values() for statement in unit.statements()
            for expression in statement.expressions for node in expression.walk()
            if node.kind == "call" and node.parts[0].kind == "name" and node.parts[0].value in units
            and units[node.parts[0].value].function.type == "void" and not units[node.parts[0].value].function.stars
            and not (statement.kind == "expression" and bare(expression) is node)}
    if left:
        raise SystemExit("DEMAND: what no one reads is used: " + ", ".join(sorted(left)))
    report(f"steady:     {count['steady']} pointers to a variable of the caller's that is left as it was are its value, and "
           f"{count['back']} results that were a parameter are gone; an if that goes one way only, in "
           + (", ".join(sorted(set(count["told"]))) or "none"))
    report(f"demand:     {count['results']} results, {count['parameters']} parameters and {count['pointers']} pointers to a "
           f"variable of the caller's no one reads, gone")
    return {key: units[one].text() if one in changed else texts[key] for one, key in keys.items()}, prototypes
