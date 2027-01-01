# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        results.py
Description: what a function hands back is its result, not a place its caller gives it to write
Version:     0.1.0
Created:     30-12-2026
Modified:    30-12-2026
Author:      Sebastian Toyos

A routine leaves what it found in registers, all it has: the C has a pointer for each, and its callers a variable for
what they do not read. In order, over the whole program:

  - compared()   the three flags of a comparison ("zero", "negative", "overflow") are the comparison, said where they are
                 tested: "if ((below ^ overflow) | at)" is "if (height <= player->z)".
  - derived()    a result that is worked out from another one, from what the function was given or from what it leaves in
                 the game's memory is worked out by who reads it, and is no result: "*p_cell = cell; *p_wall = cell >> 7;".
                 resolve() follows the function's variables back to what is still the same when it ends; what only the game
                 can tell is in the rules (SAID).
  - or_none()    a pointer that is read only where a flag beside it says it was found: the pointer, or NULL.
  - given()      of the results left, the only one, or the flag among them, is what the function returns; what a pointer
                 was given in it is a parameter by value.
  - twins()      a value given twice, itself and the place it is in, is given by its place.
  - sunk()       "found = 0u; break; ... return found;" is "return 0u;", and what both ways of an "if" end with comes after
                 it (shared()).
  - passed(), direct(), stepped(), halved()
                 what is left of a variable that was a place for a result and now only hands something on.

What no caller reads goes with demand.py's step, and what is left in a variable for one read with loops.py's.
"""
import copy
import re
from collections import Counter

from . import copies, demand
from .board_calls import BoardCallError, Locals, Rewriting, Rule, expression_of
from .c_text import Expression, Statement
from .copies import bare, block_of, number_of, opposite, said as written
from .handed import clean
from .leftovers import Unit, name_in, straight
from .loops import COMPARES, OUT, Effects, Facts, Tidier, Types, called, meet, number, signed, width

FLAG = "uint32_t"                   # what a flag is
NONE = "NULL"
MOST, LONG = 3, 64                  # the operations a caller may have to do for a result that is none any more, and its letters
FEW = 4                             # one caller in so many may read a pointer without asking whether there was one


class Refused(Exception):
    pass


# ---- pieces of C ----

def name(value):
    return Expression("name", value, [], 0, 0)


def unary(mark, node):
    return Expression("unary", mark, [node], 0, 0)


def binary(mark, one, other):
    return Expression("binary", mark, [one, other], 0, 0)


def tight(node):
    """'node' as a part of something else"""
    return Expression("paren", None, [node], 0, 0) if node.kind in ("binary", "ternary", "assign", "cast") else node


def expression(node):
    new = Statement("expression", 0)
    new.expressions = [node]
    return new


def assign(target, value):
    return expression(Expression("assign", "=", [target, value], 0, 0))


def give(value):
    new = Statement("return", 0)
    new.expressions = [value]
    return new


def test(condition, statements):
    new = Statement("if", 0)
    new.expressions, new.body = [condition], demand.branch(statements)
    return new


def pointed(node):
    """The name of the pointer "*p" reads, or None"""
    node = bare(node)
    inner = bare(node.parts[0]) if node.kind == "unary" and node.value == "*" else None
    return inner.value if inner is not None and inner.kind == "name" else None


def operations(node):
    return sum(1 for one in node.walk() if one.kind in ("binary", "ternary", "cast"))


def mapped(node, change):
    """'node' with what change() gives for each of its parts, the innermost first (None: as it is)"""
    node.parts = [mapped(part, change) for part in node.parts]
    new = change(node)
    if new is not None:
        return new
    if node.kind == "paren" and node.parts[0].kind in ("name", "number", "paren", "call", "member"):
        return node.parts[0]
    return node


def everywhere(unit, change):
    for statement in unit.statements():
        if statement.kind == "declare":
            statement.names = [(one, stars, None if value is None else mapped(value, change))
                               for one, stars, value in statement.names]
            statement.expressions = [value for _, _, value in statement.names if value is not None]
        else:
            statement.expressions = [mapped(node, change) for node in statement.expressions]


def lists(unit):
    """(the statement a list is in, the part of it the list is, the list) of every list of statements"""
    yield None, "body", unit.function.body
    for statement in list(unit.statements()):
        for part in ("body", "other"):
            some = getattr(statement, part)
            if some and not (statement.kind == "for" and part == "other"):
                yield statement, part, some


def calls(unit):
    """Every call of a function"""
    return [node for statement in unit.statements() for top in statement.expressions for node in top.walk() if called(node)]


def held(value, kind, types):
    """'value' as a variable of the type 'kind' (its words, its stars) has it: cut to its bits where it may have more"""
    bits, own, most = width(kind), types.type(value), types.most(value)
    if not bits or bits > 16 or own and own[1] or own and own[0] == kind[0] or number_of(value) is not None \
            or most is not None and most >> bits - signed(kind) == 0 \
            or own and signed(own) and signed(kind) and 0 < width(own) <= bits:
        return value
    return Expression("cast", kind[0], [tight(bare(value))], 0, 0)


class All(Locals):
    """Every variable of a function, its pointers too"""

    def look(self):
        self.variables = {one: copies.Variable(one, f"{kind} {'*' * stars}", True)
                          for kind, stars, one, *_ in self.function.params}
        for statement in self.function.body:
            for one, stars, _ in statement.names if statement.kind == "declare" else ():
                self.variables[one] = copies.Variable(one, f"{statement.type} {'*' * stars}", False)
        self.way = copies.Way(self.function, self.variables)
        self.reached = copies.Reached(self.way)


class Site:
    """A call: the function it is in, the list and the statement it is, and the call itself"""

    def __init__(self, unit, owner, part, some, statement, call):
        self.unit, self.owner, self.part, self.some, self.statement, self.call = unit, owner, part, some, statement, call
        self.last = statement

    def where(self, flag, truth, new):
        """Puts a statement where the caller has asked for the flag and it is, or is not, 0, if it asks right after; else after
        the call"""
        at = next(at for at, one in enumerate(self.some) if one is self.last) + 1
        asked = self.some[at] if at < len(self.some) and self.some[at].kind == "if" else None
        if asked is not None and flag.kind == "name":
            text, way = written(bare(asked.expressions[0])), None
            if text in (flag.value, f"{flag.value} != 0u"):
                way = truth
            elif text == f"{flag.value} == 0u":
                way = not truth
            inner = asked.body if way else asked.other if way is False else None
            if inner:
                inner = inner[0].body if inner[0].kind == "block" else inner
                setattr(asked, "body" if way else "other", demand.branch([new] + inner))
                return
            last = (asked.body[0].body if asked.body[0].kind == "block" else asked.body)[-1:]
            if way is False and last and last[0].kind in ("return", "jump"):
                self.some.insert(at + 1, new)
                return
        self.then(new)

    def then(self, new):
        """Puts a statement after the call and what was put there before"""
        self.some.insert(next(at for at, one in enumerate(self.some) if one is self.last) + 1, new)
        self.last = new
        if self.owner is not None and self.owner.kind in ("if", "while", "do", "for"):
            setattr(self.owner, self.part, [block_of(self.some)])
            self.owner = None


# ---- what is read of what a call leaves ----

class Survey(demand.Walk):
    """notes[a call][place]: where what the call leaves there is read: None, always, or (the place of a flag it leaves too, True
    or False), where that is, or is not, 0. A call is known by its 'start', which stays when it is copied"""

    def __init__(self, program, function, notes):
        super().__init__(program, function)
        self.notes = notes

    def expression(self, node, live, want):
        if node.kind == "ternary":             # (what it asks is known in each of its two)
            return self.test(node.parts[0], self.expression(node.parts[1], live, want), self.expression(node.parts[2], live, want))
        return super().expression(node, live, want)

    def call(self, node, live, want):
        function = self.program.functions.get(called(node))
        if function is not None:
            given = {place: self.pointed(part) for place, part in enumerate(node.parts[1:]) if function.params[place][1]}
            places = {variable: place for place, variable in given.items()}
            found = self.notes[node.start]
            for place, variable in given.items():
                for one, end, when in live:
                    if one == variable and (end is None or self.wanted(end)):
                        flag = places.get(when[0]) if when is not None else None
                        found.setdefault(place, set()).add(None if flag is None else (flag, when[1]))
                if variable in self.function.kept:
                    found.setdefault(place, set()).add(None)
        return super().call(node, live, want)


# ---- what a function leaves, said by who calls it ----

class Look:
    """A function and what its pointers are left with"""

    def __init__(self, unit, facts, effects):
        self.unit, self.effects = unit, effects
        self.look = All(unit.function)
        self.look.look()
        self.variables, self.reached = self.look.variables, self.look.reached
        self.atoms, self.ends = self.look.way.atoms, {atom.index for atom in self.look.way.ends}
        self.types = Types(facts, unit.function)
        self.outs = [one for kind, stars, one, *_ in unit.function.params if demand.is_out(kind, stars)]
        self.at, self.sets = {}, {}
        for atom in self.atoms:
            for place, event in enumerate(atom.events):
                if event[0] == "use":
                    self.at[id(event[2].node)] = atom, place
                elif atom.statement is None or atom.statement.kind != "declare":
                    self.sets.setdefault(event[1], []).append(atom)
        self.reaching = {}
        for one, uses in self.reached.uses.items():
            for atom, place in uses:
                self.reaching.setdefault((atom.index, place), []).append(one)
        self.later, self.next = {}, None
        self.finals = {one: self.final(one) for one in self.outs}

    def after(self, atom):
        """The steps that may come after one"""
        if atom.index not in self.later:
            seen, pending = {}, list(atom.after)
            while pending:
                one = pending.pop()
                if one.index not in seen:
                    seen[one.index] = one
                    pending += one.after
            self.later[atom.index] = seen
        return self.later[atom.index]

    def writes(self, atom, pointer):
        """The value a step puts where a pointer says; "call" where one it calls may; None where it does nothing there"""
        node = Tidier.expression_of(atom)
        if node is None:
            return None
        found = None
        for one in node.walk():
            if one.kind == "assign" and pointed(one.parts[0]) == pointer:
                found = one.parts[1] if one is node and one.value == "=" else "call"
            elif one.kind in ("postfix", "unary") and one.value in ("++", "--") and pointed(one.parts[0]) == pointer:
                return "call"
            elif one.kind == "call" and any(bare(part).kind == "name" and bare(part).value == pointer for part in one.parts[1:]):
                return "call"
        return found

    def final(self, pointer):
        """The steps whose write there is the last one when the function ends; None among them: it is as it was"""
        states, pending, found = {0: {None}}, [self.atoms[0]], set()
        own = {atom.index for atom in self.atoms if self.writes(atom, pointer) is not None}
        while pending:
            atom = pending.pop()
            state = {atom.index} if atom.index in own else states[atom.index]
            if atom.index in self.ends:
                found |= state
            for one in atom.after:
                if not state <= states.get(one.index, set()) or one.index not in states:
                    states[one.index] = states.get(one.index, set()) | state
                    pending.append(one)
        self.written_before = getattr(self, "written_before", {})
        self.written_before[pointer] = states
        return found

    def changes(self, atom, one):
        """True if a variable, or what a pointer points at, is set after a step"""
        later = self.after(atom)
        if one[0] == "*":
            return any(self.writes(step, one[1:]) is not None for step in later.values())
        return any(step.index in later for step in self.sets.get(one, ()))

    def value(self, pointer, gone):
        """What is left where a pointer says, as a caller can say it: of what the function was given, of what its other
        pointers are left with ("*p"), of the memory; and "*pointer" itself for what was there before"""
        finals = self.finals[pointer]
        if None in finals or not finals:
            raise Refused("left as it was")
        self.pointer, self.gone = pointer, gone
        found = {}
        for index in finals:
            atom = self.atoms[index]
            node = self.writes(atom, pointer)
            if node == "call":
                raise Refused("left by a call")
            new = self.resolve(node, atom, 0)
            found[written(new)] = new
        if len(found) != 1:
            raise Refused("one thing or another")
        return bare(next(iter(found.values())))

    def apart(self, node):
        """'node' with what only finds a place, or only counts, as the sum of what it is given: it reads nothing itself"""
        def change(one):
            parts = one.parts[1:] if one.kind == "call" and called(one) in self.effects.pure else \
                bare(one.parts[0]).parts if one.kind == "unary" and one.value == "&" and bare(one.parts[0]).kind == "index" else ()
            if not parts:
                return None
            new = parts[0]
            for part in parts[1:]:
                new = binary("+", new, part)
            return Expression("paren", None, [new], 0, 0)
        return mapped(copy.deepcopy(node), change)

    def still(self, node, atom):
        """Refused if what 'node' reads of the memory at a step may be another when the function ends"""
        places = self.effects.read(self.apart(node), self.types)[0] - {OUT}
        if places and any(meet(one, other) for step in self.after(atom).values() if Tidier.expression_of(step) is not None
                          for one in self.effects.written(Tidier.expression_of(step), self.types)[0] for other in places):
            raise Refused("of what changes later")

    def resolve(self, node, atom, depth, address=False):
        if depth > 12:
            raise Refused("too long")
        if node.kind in ("assign", "postfix") or node.kind == "unary" and node.value in ("++", "--") \
                or node.kind == "unary" and node.value == "&" and bare(node.parts[0]).kind == "name" \
                or node.kind == "call" and self.effects.outside(called(node)):
            raise Refused("of what does something")
        for other in self.outs:                # (it is what another pointer is left with)
            if other != self.pointer and other not in self.gone and self.is_final(node, atom, other, address):
                return unary("*", name(other))
        if node.kind == "name":
            return self.variable(node, atom, depth) if node.value in self.variables else copy.copy(node)
        pointer = pointed(node)
        if pointer in self.outs:
            before = self.written_before[pointer].get(atom.index, set())
            if pointer == self.pointer:
                if before != {None}:
                    raise Refused("of what it was left with before")
            elif self.changes(atom, "*" + pointer):
                if len(before) == 1 and None not in before:
                    step = self.atoms[next(iter(before))]
                    if self.writes(step, pointer) != "call":
                        return tight(self.resolve(self.writes(step, pointer), step, depth + 1))
                raise Refused("of what changes later")
            elif pointer in self.gone:
                raise Refused("of one that is none any more")
            return unary("*", name(pointer))
        if node.kind in ("member", "index", "unary", "call") and node.value not in ("-", "~", "!"):
            self.still(node, atom)
        new = copy.copy(node)
        if node.kind == "member" and node.value.startswith("->"):
            inner = bare(self.resolve(node.parts[0], atom, depth + 1))
            if inner.kind == "unary" and inner.value == "&":      # ("(&boxes[2])->width" is "boxes[2].width")
                return Expression("member", "." + node.value[2:], [inner.parts[0]], 0, 0)
        new.parts = [node.parts[0]] if node.kind == "call" else []
        # (a macro of the work RAM's records takes no more than an address's 16 bits of what it is given)
        address = node.kind == "call" and not self.types.facts.macros.get(called(node), "const").startswith("const")
        for part in node.parts[len(new.parts):]:
            inner = self.resolve(part, atom, depth + 1, address)
            new.parts.append(inner if part.kind != "name" or inner.kind == "name" or node.kind == "call" else tight(inner))
        return new

    def is_final(self, node, atom, pointer, address=False):
        """True if 'node', at a step, is what the pointer is left with; 'address': only 16 bits of it are read"""
        finals = self.finals[pointer]
        if len(finals) != 1 or None in finals:
            return False
        step = self.atoms[next(iter(finals))]
        value = self.writes(step, pointer)
        if value == "call" or value is None or written(bare(value)) != written(bare(node)) or bare(node).kind == "number":
            return False
        kind = self.types.type(unary("*", name(pointer)))
        if held(node, kind, self.types) is not node and not (address and width(kind) == 16):
            return False
        names = {one.value for one in node.walk() if one.kind == "name" and one.value in self.variables}
        if any(self.changes(at, one) for one in names for at in (atom, step)) or not names:
            return False
        try:
            self.still(node, atom)
            self.still(node, step)
        except Refused:
            return False
        return True

    def variable(self, node, atom, depth):
        one = node.value
        if self.variables[one].param and one not in self.sets:
            return copy.copy(node)
        step, place = self.at[id(node)]
        return self.had(one, (step.index, place), atom, depth)

    def had(self, one, use, atom, depth):
        """What a variable had at a use of it (a step and the event of it), said after the step 'atom'"""
        found, stored = {}, set()
        for definition in self.reaching.get(use, ()):
            step, place = self.reached.definitions[definition]
            if step.statement is None and self.variables[one].param:
                found[one] = name(one)                 # (what the caller gave)
                stored.add(None)
                continue
            stored.add(self.stored(one, step))
            try:
                new = self.set_there(one, step, place, depth + 1)
                found[written(new)] = new
            except Refused as problem:
                found[id(step)] = problem
        if len(stored) == 1 and None not in stored and not self.changes(atom, one):
            return expression_of(stored.pop())
        if len(found) != 1:
            raise Refused("of one thing or another")
        new, = found.values()
        if isinstance(new, Refused):
            raise new
        return tight(new)

    def set_there(self, one, step, place, depth):
        """What a step leaves a variable with"""
        pair = self.look.assignment(step)
        if pair is not None and pair[0] == one:
            return held(self.resolve(pair[1], step, depth), self.types.type(name(one)), self.types)
        if step.statement is not None and step.statement.kind == "declare":
            value = next((value for local, _, value in step.statement.names if local == one), None)
            if value is not None:
                return held(self.resolve(value, step, depth), self.types.type(name(one)), self.types)
        node = Tidier.expression_of(step)
        if node is not None and step.events[place][0] == "both" and self.types.type(name(one)) is not None:
            if node.kind == "assign" and node.value != "=" and node.parts[0].kind == "name" and node.parts[0].value == one:
                value = binary(node.value[:-1], self.had(one, (step.index, place), step, depth),
                               tight(self.resolve(node.parts[1], step, depth)))
                bits = width(self.types.type(name(one)))
                # (it has no more bits than the variable)
                if value.value in (">>", "&") and bits:
                    return value
        raise Refused("of a call, or of a parameter that changes")

    def stored(self, one, step):
        """The place of the memory the variable is put in right after a step that sets it, if it is still there at the end"""
        if self.next is None:
            self.next = {id(some[at]): some[at + 1] for _, _, some in lists(self.unit) for at in range(len(some) - 1)}
        then = self.next.get(id(step.statement))
        node = then.expressions[0] if then is not None and then.kind == "expression" else None
        if node is None or node.kind != "assign" or node.value != "=" or bare(node.parts[1]).kind != "name" \
                or bare(node.parts[1]).value != one or node.parts[0].kind != "member" \
                or width(self.types.type(node.parts[0])) != width(self.types.type(node.parts[1])):
            return None
        store = next((atom for atom in step.after if atom.statement is then), None)
        try:
            if store is None or self.changes(store, one):
                return None
            self.still(node.parts[0], store)
            return written(self.resolve(node.parts[0], store, 0))
        except Refused:
            return None


# ---- the program ----

class Own(Tidier):
    """loops.py's, which puts in the game's memory no other variables than some: the rest are as that pass left them"""

    def __init__(self, unit, facts, effects, mine):
        super().__init__(unit, facts, effects)
        self.mine, self.only = mine, False

    def definitions(self):
        return [one for one in super().definitions() if not self.only or one[1] in self.mine]

    def store(self, atom):
        found = super().store(atom)
        return None if found is not None and self.only and bare(found[1]).kind == "name" \
            and bare(found[1]).value not in self.mine else found

    def those(self, step):
        self.only = True
        try:
            return step()
        finally:
            self.only = False

    def counted(self):
        return self.those(super().counted)

    def in_place(self):
        return self.those(super().in_place)

    def stored(self):
        return self.those(super().stored)


class Handing:
    def __init__(self, texts, prototypes, parts, opened, said):
        self.parts, self.opened, self.said = parts, opened, said
        self.count, self.left, self.names = Counter(), Counter(), {}
        self.changed, self.used, self.new = set(), set(), {}
        self.prototypes = prototypes
        self.read(texts)
        self.placed, self.given_back = {}, set()
        for one, unit in self.units.items():
            some = self.placed.setdefault(one, set())
            for statement in unit.statements():
                for node in (node for top in statement.expressions for node in top.walk()):
                    if node.kind == "unary" and node.value == "&" and bare(node.parts[0]).kind == "name":
                        some.add(bare(node.parts[0]).value)
                    elif node.kind == "assign" and pointed(node.parts[0]) and bare(node.parts[1]).kind == "name":
                        some.add(bare(node.parts[1]).value)

    def read(self, texts):
        before, self.texts = getattr(self, "texts", {}), dict(texts)
        units, self.units, self.keys = {key: self.units[one] for one, key in self.keys.items()} if before else {}, {}, {}
        for key, text in texts.items():
            unit = units[key] if key in units and before[key] == text and not units[key].changed else Unit(text)
            self.units[unit.name], self.keys[unit.name] = unit, key
            if not unit.same and unit.function.body:
                raise SystemExit(f"RESULTS: {unit.name}: not written back as it was")
        self.effects, self.known = None, {}

    def survey(self):
        self.facts = Facts(self.prototypes, self.parts, self.opened)
        self.effects = self.effects or Effects(self.units, self.facts, self.said)
        self.effects.pure = set(self.said.get("PURE", ()))
        self.program = demand.Program(self.units, self.parts.handlers)
        self.program.demanded()
        self.notes = {}
        gives = {one for one, function in self.program.functions.items() if any(out for _, out in function.params)}
        for function in self.program.functions.values():
            if function.calls & gives:
                for node in calls(function.unit):
                    node.start = len(self.notes) + 1
                    self.notes[node.start] = {}
                Survey(self.program, function, self.notes).run()

    def outs(self, one):
        """The places of a function's results by pointer"""
        function = self.program.functions[one]
        if not any(out for _, out in function.params) or not self.readable(one):
            return []
        return [place for place, (pointer, out) in enumerate(function.params)
                if out and "*" + pointer not in function.loose and not self.table(one, place)]

    def readable(self, one):
        """False for a function whose steps cannot be followed"""
        if one not in self.known:
            try:
                All(self.units[one].function).look()
                self.known[one] = True
            except copies.Unreadable as problem:
                self.left[f"{one} ({problem})"] += 1
                self.known[one] = False
        return self.known[one]

    def table(self, one, place):
        """True for a pointer to a list the function only reads"""
        pointer = self.units[one].function.params[place][2]
        return (one, ("out", place)) not in self.program.read and not any(
            node.kind == "assign" and pointed(node.parts[0]) == pointer
            for statement in self.units[one].statements() for top in statement.expressions for node in top.walk())

    def sites(self, one):
        """Every call of a function; None if one is no statement of its own"""
        found = []
        for caller in sorted(self.program.callers[one]):
            unit, seen = self.units[caller], 0
            for statement in unit.statements():
                seen += sum(called(node) == one for top in statement.expressions for node in top.walk())
            for owner, part, some in list(lists(unit)):
                for statement in some:
                    if statement.kind != "expression":
                        continue
                    node = bare(statement.expressions[0])
                    if node.kind == "assign" and node.value == "=":
                        node = bare(node.parts[1])
                    if called(node) == one:
                        found.append(Site(unit, owner, part, some, statement, node))
                        seen -= 1
            if seen:
                return None
        return found

    def reads(self, site, place):
        return self.notes[site.call.start].get(place, set())

    @staticmethod
    def target(part):
        """The variable a call is given the place of"""
        part = bare(part)
        if part.kind == "unary" and part.value == "&":
            return copy.deepcopy(part.parts[0])
        return unary("*", copy.deepcopy(part)) if part.kind == "name" else None

    # ---- the heads ----

    def head(self, unit, params, kind=None, renamed=()):
        """The function's first line, and its prototype, with what it takes and gives now"""
        function = unit.function
        old = unit.head.rstrip("\n").rsplit("\n", 1)[-1]
        start, words = re.match(r"^(.*)\(([^()]*)\)$", old).groups()
        said = {one[2]: word for one, word in zip(function.params, words.split(", "))}
        inner = ", ".join(said[one[2]] if one[2] in said and one[2] not in renamed and one in function.params
                          else f"{one[0]} {'*' * one[1]}{one[2]}" for one in params)
        if kind is not None:
            start = f"{kind[0]} {'*' * kind[1]}" + re.search(r"\w+$", start)[0]
            self.given_back.add(unit.name)
            function.type, function.stars = kind
        new = f"{start}({inner or 'void'})"
        function.params = params
        if new != old:
            unit.set_head(old + "\n", new + "\n")
            if not any(old + ";" in one for one in self.prototypes):
                raise SystemExit(f"RESULTS: {unit.name}: no prototype")
            self.prototypes = [one.replace(old + ";", new + ";") for one in self.prototypes]
        unit.changed = True
        self.changed.add(unit.name)

    def inside(self, unit, place, kept):
        """What a pointer points at, as a variable of the function's own ('kept': a parameter, by value); its name"""
        kind, stars, pointer, *rest = unit.function.params[place]
        new, taken = re.sub(r"^p_", "", pointer), set(All.variables_now(unit))
        while new in taken:
            new += "_2"

        def change(node):
            if pointed(node) == pointer:
                return name(new)
            return None
        self.new.setdefault(unit.name, set()).add(new)
        everywhere(unit, change)
        everywhere(unit, lambda node: unary("&", name(new)) if node.kind == "name" and node.value == pointer else None)
        params = list(unit.function.params)
        if kept:
            params[place] = kind, stars - 1, new, *rest
        else:
            del params[place]
            declare(unit, kind, stars - 1, new)
            self.shifted(unit.name, place)
        self.head(unit, params)
        self.program.functions[unit.name] = demand.Function(unit)
        return new

    def named(self, unit):
        """The variables that were a place of the caller's, by its own name where nothing else has it now"""
        for one in sorted(self.new.get(unit.name, ())):
            plain = re.sub(r"_\d+$", "", one)
            taken = set(All.variables_now(unit))
            if one == plain or plain in taken or one not in taken:
                continue
            everywhere(unit, lambda node: name(plain) if node.kind == "name" and node.value == one else None)
            for statement in unit.statements():
                if statement.kind == "declare":
                    statement.names = [(plain if each == one else each, stars, value) for each, stars, value in statement.names]
            self.head(unit, [(*each[:2], plain, *each[3:]) if each[2] == one else each for each in unit.function.params],
                      renamed={plain})

    def shifted(self, one, gone):
        """What is known of a function's places, with one of them gone"""
        def now(place):
            return place - (place > gone) if isinstance(place, int) and not isinstance(place, bool) else place
        for caller in self.program.callers[one]:
            for node in calls(self.units[caller]):
                if called(node) == one:
                    self.notes[node.start] = {
                        now(place): {None if when is None or when[0] == gone else (now(when[0]), when[1]) for when in reads}
                        for place, reads in self.notes[node.start].items() if place != gone}
        mine = {what for name_, what in self.program.read if name_ == one and what != "result"}
        self.program.read -= {(one, what) for what in mine}
        self.program.read |= {(one, (what[0], *(now(part) for part in what[1:]))) for what in mine if gone not in what[1:3]}

    # ---- a comparison's flags ----

    def compared(self):
        """The functions that leave the three flags of a comparison: who calls them compares"""
        done = 0
        for one in sorted(self.units):
            places = self.outs(one) if one in self.program.functions else []
            flags = [place for place in places if self.units[one].function.params[place][0] == FLAG]
            if len(flags) != 3 or len(places) - len(flags) > 1:
                continue
            found = self.comparison(one, flags)
            sites = self.sites(one) if found else None
            if not sites:
                continue
            zero, negative, overflow, left, right = found
            tests = [self.tests(site, zero, negative, overflow) for site in sites]
            if None in tests:
                self.left[f"{one}: its flags are not only tested"] += 1
                continue
            unit = self.units[one]
            look = Look(unit, self.facts, self.effects)
            other = next((place for place in places if place not in flags), None)
            pointer = unit.function.params[other][2] if other is not None else None
            sides = None
            if pointer is not None:            # (one of the two is a result of its own, and the other the caller knows)
                try:
                    look.pointer, look.gone = "", {unit.function.params[place][2] for place in flags}
                    sides = [bare(look.resolve(side, atom, 0)) for side, atom in (left, right)]
                except Refused:
                    sides = None
                if sides is None or pointed(sides[0]) != pointer:
                    continue
            for place in sorted(flags, reverse=True):
                self.inside(unit, place, False)
            if sides is None:
                new = "difference"
                self.give_back(unit, binary("-", copy.deepcopy(left[0]), copy.deepcopy(right[0])), ("int32_t", 0))
            for site, some in zip(sites, tests):
                given = {param[2]: part for param, part in zip(self.old_params[one], site.call.parts[1:])}
                site.call.parts = [part for place, part in enumerate(site.call.parts) if place - 1 not in flags]
                if sides is None:
                    sign = [name(new), Expression("number", "0", [], 0, 0)]
                    own = set(All.variables_now(site.unit))
                    if new not in own:
                        declare(site.unit, "int32_t", 0, new)
                    site.statement.expressions = [Expression("assign", "=", [name(new), site.call], 0, 0)]
                else:
                    sign = [self.given_there(side, given) for side in sides]
                for node, mark in some:
                    node.kind, node.value = "binary", mark
                    node.parts = [copy.deepcopy(side) for side in sign]
                self.touched(site.unit)
            self.names.setdefault("compared", []).append(one)
            done += 1
        return done

    def comparison(self, one, flags):
        """(the places of the flags zero, negative and overflow, (one side, its step), (the other, its step)) of a comparison
        of two signed words"""
        unit = self.units[one]
        look = Look(unit, self.facts, self.effects)
        self.old_params = getattr(self, "old_params", {})
        self.old_params[one] = list(unit.function.params)
        found = {}
        for place in flags:
            finals = look.finals[unit.function.params[place][2]]
            if len(finals) != 1 or None in finals:
                return None
            atom = look.atoms[next(iter(finals))]
            node = bare(look.writes(atom, unit.function.params[place][2]))
            text = written(node)
            sides = re.fullmatch(r"\(uint32_t\)(\w+) - (\w+) != \(uint32_t\)\(int16_t\)\((\w+) - (\w+)\)", text)
            if sides and sides[1] == sides[3] and sides[2] == sides[4]:
                parts = bare(node.parts[1]).parts[0].parts[0]
                parts = bare(parts)
                if any(look.types.type(part) != ("int16_t", 0) for part in parts.parts):
                    return None
                found["overflow"] = place, (parts.parts[0], atom), (parts.parts[1], atom)
                continue
            sides = re.fullmatch(r"(\w+) (== 0u|>> 15)", text)
            if sides is None or look.types.type(node.parts[0]) != ("uint16_t", 0):
                return None
            found["zero" if sides[2] == "== 0u" else "negative"] = place, node.parts[0], atom
        if len(found) != 3:
            return None
        _, left, right = found["overflow"]
        for which in ("zero", "negative"):
            _, node, atom = found[which]
            sets = [step for step in look.sets.get(node.value, ())]
            pair = look.look.assignment(sets[0]) if len(sets) == 1 else None
            if pair is None or written(bare(pair[1])) != f"{written(left[0])} - {written(right[0])}" \
                    or any(look.changes(sets[0], side[0].value) for side in (left, right)):
                return None
        return found["zero"][0], found["negative"][0], found["overflow"][0], left, right

    def tests(self, site, zero, negative, overflow):
        """[(the node of a caller's test, the comparison it is)]; None if a flag is read in any other way"""
        look = All(site.unit.function)
        look.look()
        names = [bare(bare(site.call.parts[1 + place]).parts[0]).value for place in (zero, negative, overflow)]
        reached = {}
        for one, (atom, place) in enumerate(look.reached.definitions):
            if atom.statement is site.statement and atom.events[place][1] in names:
                for use, at in look.reached.uses.get(one, ()):
                    event = use.events[at]
                    if event[0] != "use":
                        # (handed to the next call that sets it, which does not read it)
                        if called(event[3]) not in self.program.functions \
                                or (called(event[3]), ("in", event[4])) in self.program.read:
                            return None
                        continue
                    if look.reached.reaching[use.index, at] != 1:
                        return None
                    reached[id(event[2].node)] = event[2]
        found, taken = [], set()
        for statement in site.unit.statements():
            for top in statement.expressions if statement.kind != "declare" else ():
                for node in top.walk():
                    inside = {id(part) for part in node.walk() if part.kind == "name" and id(part) in reached}
                    if not inside or inside & taken or node.kind == "paren":
                        continue
                    text = re.sub(r"[()]", "", written(node))
                    mark = {f"{names[1]} ^ {names[2]} | {names[0]}": "<=", f"{names[1]} ^ {names[2]}": "<",
                            names[0]: "=="}.get(text)
                    if mark is not None:
                        found.append((node, mark))
                        taken |= inside
        return found if taken == set(reached) else None

    @staticmethod
    def given_there(node, given):
        """What a function's expression is where it is called: its parameters are what the call gives"""
        def there(one):
            pointer = pointed(one)
            if pointer in given:
                return Handing.target(given[pointer])
            if one.kind == "name" and one.value in given:
                return tight(copy.deepcopy(given[one.value]))
            new = copy.copy(one)
            new.parts = [there(part) for part in one.parts]
            return new.parts[0] if new.kind == "paren" and new.parts[0].kind in ("name", "number", "paren", "call", "member") else new
        return there(node)

    # ---- results the caller works out ----

    def derived(self):
        done = 0
        for one in sorted(self.units):
            while True:
                places = self.outs(one) if one in self.program.functions else []
                if not places or not self.derive(one, places):
                    break
                done += 1
        return done

    def derive(self, one, places):
        unit, sites = self.units[one], self.sites(one)
        if not sites:
            return False
        params = unit.function.params
        said = self.said.get("SAID", {})
        read = {place: sum(bool(self.reads(site, place)) for site in sites) for place in places}
        found = []
        look = Look(unit, self.facts, self.effects)
        for place in places:
            pointer = params[place][2]
            if not read[place]:
                self.say(one, sites, place, None, None, None)
                self.names.setdefault("unread", []).append(f"{one}.{pointer}")
                return True
            if (one, pointer) in said:
                text, when, guard, *_ = said[one, pointer]
                found.append((0, read[place], place, expression_of(text), when, guard and expression_of(guard)))
                self.used.add((one, pointer))
                continue
            try:
                value = look.value(pointer, set())
            except Refused as problem:
                self.left[f"{one}.{pointer}: {problem}"] += 1
                continue
            fixed = not any(node.kind == "name" and node.value in look.variables for node in value.walk()) \
                and not self.effects.read(value, look.types)[0]
            if operations(value) > MOST or len(written(value)) > LONG:
                continue
            # (the last result is what the function gives: who calls says it only where few read it, or it is a constant)
            if len(places) == 1 and not fixed and read[place] * 2 >= len(sites):
                continue
            found.append((1 if fixed else 2 if params[place][0] == FLAG else 3, read[place], place, value, None, None))
        for _, _, place, value, when, guard in sorted(found, key=lambda some: some[:3]):
            if self.say(one, sites, place, value, when, guard):
                self.names.setdefault("said", []).append(f"{one}.{params[place][2]}")
                return True
        return False

    def say(self, one, sites, place, value, when, guard):
        """The result in a place out of the function, and worked out after each call that has it read ('value' None: none
        has); False if one cannot"""
        unit = self.units[one]
        params = unit.function.params
        pointer = params[place][2]
        flag = next((at for at, param in enumerate(params) if when and param[2] == when[0]), None)
        if when and flag is None:
            raise SystemExit(f"RESULTS: {one} has no {when[0]}")
        new = []
        for site in sites:
            reads = self.reads(site, place)
            if not reads:
                new.append(None)
                continue
            given = {param[2]: part for param, part in zip(params, site.call.parts[1:])}
            target = self.target(site.call.parts[1 + place])
            for at, param in enumerate(params):
                if any(pointed(node) == param[2] for node in value.walk()):
                    self.notes[site.call.start].setdefault(at, set()).add(None if when is None else (flag, when[1]))
                    self.program.read.add((one, ("out", at)))
            types = Types(self.facts, site.unit.function)
            others = {written(self.target(part)) for at, part in enumerate(site.call.parts[1:])
                      if at != place and demand.is_out(*params[at][:2])}
            writes = self.effects.writes[one] - {OUT}
            for node in value.walk():
                if node.kind != "name" or node.value not in given or demand.is_out(*next(
                        param[:2] for param in params if param[2] == node.value)):
                    continue
                part = given[node.value]
                spots, variables = self.effects.read(part, types)
                if self.effects.does(part) or variables & others or any(meet(a, b) for a in spots for b in writes):
                    self.left[f"{one}.{pointer}: what it is given is another after it"] += 1
                    return False
                given[node.value] = held(part, next(param[:2] for param in params if param[2] == node.value), types)
            statement = assign(target, bare(self.given_there(value, given)))
            sure = when is None or reads <= {(flag, when[1])}
            if not sure:
                if guard is None:
                    raise SystemExit(f"RESULTS: {site.unit.name} reads the {pointer} of {one} whatever {when[0]} says")
                statement = test(self.given_there(guard, given), [statement])
            new.append(statement)
        before = value is not None and any(pointed(node) == pointer for node in value.walk())
        kept = before or self.starts(one, place) and not self.zero_before(sites, place)
        self.inside(unit, place, kept)
        for site, statement in zip(sites, new):
            if kept:
                site.call.parts[1 + place] = self.target(site.call.parts[1 + place])
            else:
                del site.call.parts[1 + place]
            if statement is not None and when and statement.kind != "if":
                site.where(self.target(site.call.parts[1 + flag - (not kept and place < flag)]), when[1], statement)
            elif statement is not None:
                site.then(statement)
            self.touched(site.unit)
        self.swept(unit)
        return True

    def starts(self, one, place):
        """True if a function reads what a pointer points at before it writes there"""
        return (one, ("in", place)) in self.program.read

    def touched(self, unit):
        unit.changed = True
        self.changed.add(unit.name)

    def swept(self, unit):
        """What nothing reads, out of a function"""
        while True:
            look = All(unit.function)
            look.look()
            gone = []
            for one, (atom, place) in enumerate(look.reached.definitions):
                pair = look.assigned(atom, place)
                if pair is not None and not look.reached.uses.get(one):
                    if not self.effects.does(pair[1]):
                        gone.append(id(atom.statement))
                    elif bare(pair[1]).kind == "call":
                        atom.statement.expressions = [bare(pair[1])]
                        gone.append(None)
                elif atom.statement is not None and atom.statement.kind == "declare" and not look.reached.uses.get(one):
                    self.started(atom.statement, atom.events[place][1])
            if not gone:
                return
            gone = {one for one in gone if one is not None}
            for statement in reversed(list(unit.statements())):    # (an if with nothing left in it, if asking does nothing)
                if statement.kind in ("if", "block") and all(id(inner) in gone for inner in statement.body + statement.other) \
                        and not (statement.kind == "if" and self.effects.does(statement.expressions[0])):
                    gone.add(id(statement))
            look = unit.look()
            look.gone |= gone
            look.tidy()
            unit.function.body, unit.changed = look.function.body, True

    def started(self, statement, variable):
        """A declaration whose first value nothing reads: 0"""
        def value(one, stars, value):
            if one != variable or value is None or value.kind in ("number", "name") and written(value) in (NONE, "0") \
                    or self.effects.does(value):
                return value
            return name(NONE) if stars else Expression("number", "0", [], 0, 0)
        statement.names = [(one, stars, value(one, stars, first)) for one, stars, first in statement.names]
        statement.expressions = [first for _, _, first in statement.names if first is not None]

    # ---- a pointer or none ----

    def or_none(self):
        done = 0
        for one in sorted(self.units):
            places = self.outs(one) if one in self.program.functions else []
            unit = self.units[one]
            params = unit.function.params
            if len(places) != 2 or unit.function.type != "void" or unit.function.stars:
                continue
            flags = [place for place in places if params[place][0] == FLAG]
            if len(flags) != 1:
                continue
            flag, = flags
            place, = set(places) - set(flags)
            if params[place][1] != 2 or self.starts(one, flag):
                continue
            sites = self.sites(one)
            if not sites:
                continue
            blind = [site for site in sites if not self.reads(site, place) <= {(flag, True)}]
            nowhere = self.said.get("NOWHERE", {}).get(one)
            if blind and (nowhere is None or len(blind) * FEW > len(sites)):
                continue
            if any(self.reads(site, flag) for site in blind):
                continue
            kept = self.starts(one, place)
            for site in sites:
                target, sign = (self.target(site.call.parts[1 + at]) for at in (place, flag))
                read, asked = bool(self.reads(site, place)), bool(self.reads(site, flag))
                given = {param[2]: part for param, part in zip(params, site.call.parts[1:])}
                site.call.parts = [copy.deepcopy(target) if kept and at - 1 == place else part
                                   for at, part in enumerate(site.call.parts) if at - 1 != flag and (kept or at - 1 != place)]
                if read or asked:
                    site.statement.expressions = [Expression("assign", "=", [target, site.call], 0, 0)]
                if any(site is each for each in blind):
                    self.used.add(one)
                    place_there = self.given_there(expression_of(nowhere[0]), given)
                    site.then(test(binary("==", copy.deepcopy(target), name(NONE)), [assign(copy.deepcopy(target), place_there)]))
                elif asked:
                    site.then(assign(sign, binary("!=", copy.deepcopy(target), name(NONE))))
                self.touched(site.unit)
            kind = params[place][0], 1
            new = {at: self.inside(unit, at, kept and at == place) for at in sorted(places, reverse=True)}
            self.give_back(unit, Expression("ternary", None, [name(new[flag]), name(new[place]), name(NONE)], 0, 0), kind)
            self.settled(unit)
            self.names.setdefault("none", []).append(one)
            done += 1
        return done

    # ---- what is left ----

    def given(self):
        """The only result, or the only flag among them, is what the function returns"""
        done = 0
        for one in sorted(self.units):
            places = self.outs(one) if one in self.program.functions else []
            unit = self.units[one]
            if not places or unit.function.type != "void" or unit.function.stars or one in self.parts.handlers:
                continue
            params = unit.function.params
            flags = [place for place in places if params[place][0] == FLAG]
            if len(places) == 1:
                place, = places
            elif len(flags) == 1:
                place, = flags
            elif one in self.said.get("RETURNED", ()):
                place = next(at for at in places if params[at][2] == self.said["RETURNED"][one])
                self.used.add(one)
            else:
                continue
            sites = self.sites(one)
            if not sites:
                continue
            kept = (self.starts(one, place) or self.as_it_was(one, place)) and not self.zero_before(sites, place)
            reads = [bool(self.reads(site, place)) for site in sites]
            contrary = self.said.get("CONTRARY", {}).get(one)
            for site, read in zip(sites, reads):
                target = self.target(site.call.parts[1 + place])
                if contrary:
                    self.used.add(one)
                    if read:
                        site.then(assign(copy.deepcopy(target), binary("==", copy.deepcopy(target), number(0))))
                if kept:
                    site.call.parts[1 + place] = target
                else:
                    del site.call.parts[1 + place]
                if read:
                    site.statement.expressions = [Expression("assign", "=", [copy.deepcopy(target), site.call], 0, 0)]
                self.touched(site.unit)
            kind = params[place][0], params[place][1] - 1
            if any(reads):
                new = self.inside(unit, place, kept)
                self.give_back(unit, binary("==", name(new), number(0)) if contrary else name(new), kind)
            else:
                self.inside(unit, place, kept)
            self.settled(unit)
            self.names.setdefault("given", []).append(one)
            done += 1
        return done

    def as_it_was(self, one, place):
        """True if there is a way through a function that leaves what the caller had there, and some caller reads it"""
        return any(what[0] == "left" and what[1] == place for name_, what in self.program.read if name_ == one)

    def zero_before(self, sites, place):
        """True if what every caller has there before the call is 0"""
        for site in sites:
            target = self.target(site.call.parts[1 + place])
            if target.kind != "name":
                return False
            look = All(site.unit.function)
            look.look()
            if any(atom.statement is site.statement and zeros.get(target.value) != 0
                   for atom, zeros in zip(look.way.atoms, constants(look)) if zeros is not None):
                return False
        return True

    def give_back(self, unit, value, kind):
        """The function returns 'value' wherever it ends"""
        look = All(unit.function)
        look.look()
        falls = any(atom.statement is None or atom.statement.kind != "return" for atom in look.way.ends)
        for statement in unit.statements():
            if statement.kind == "return":
                statement.expressions = [copy.deepcopy(value)]
        if falls:
            unit.function.body.append(give(copy.deepcopy(value)))
        self.head(unit, unit.function.params, kind)

    def settled(self, unit):
        joined(unit, self.new.get(unit.name, ()))
        sunk(unit)
        self.swept(unit)
        returned(unit)
        unit.tidy()

    # ---- the pass ----

    def rules(self):
        for one, some in self.said.get("FUNCTIONS", {}).items():
            if one not in self.units:
                raise SystemExit(f"RESULTS: no function named {one}")
            unit, problems = self.units[one], []
            before, rewriting = unit.look(), Rewriting(unit.function)
            unset = rewriting.unset(before)
            for rule in (Rule(*rule) for rule in some):
                times = rewriting.apply(rule)
                if times != (rule.times or 1):
                    problems.append(f"{one}: {times} times, not {rule.times or 1}, what its rule says: {rule.old!r}")
            try:
                rewriting.check(before, unset)
            except BoardCallError as problem:
                problems.append(str(problem))
            if problems:
                raise SystemExit("RESULTS:\n  " + "\n  ".join(problems))
            rewriting.tidy()
            self.touched(unit)

    def run(self, report):
        self.rules()
        while True:
            self.survey()
            if not self.compared() + self.derived():
                break
        while True:
            done = self.or_none()
            if not done:
                break
            self.survey()
        self.given()
        self.twins()
        self.demanded(report)
        self.twins()
        self.finish()
        problems = [f"a rule nothing uses: {one}" for one in 
                    {one for some in ("SAID", "NOWHERE", "CONTRARY", "RETURNED") for one in self.said.get(some, ())} - self.used]
        if problems:
            raise SystemExit("RESULTS:\n  " + "\n  ".join(problems))
        return self.texts, self.prototypes

    def write(self):
        for one, key in self.keys.items():
            if one in self.changed:
                self.texts[key] = self.units[one].text()

    def demanded(self, report):
        self.write()
        texts, self.prototypes = demand.demanded_texts(self.texts, self.prototypes, self.parts.handlers, lambda line: None)
        self.changed |= {one for one, key in self.keys.items() if texts[key] != self.texts[key]}
        self.read(texts)

    def twins(self):
        """What is given by its value and by its place too ("look(x, &x)") goes by its place"""
        self.program = demand.Program(self.units, self.parts.handlers)
        for one in sorted(self.changed):
            unit = self.units[one]
            for place in reversed([at for at, param in enumerate(unit.function.params) if demand.is_out(*param[:2])]):
                kind, stars, pointer, *_ = unit.function.params[place]
                sites = self.sites(one) if self.readable(one) else None
                twin = next((at for at, param in enumerate(unit.function.params) if param[:2] == (kind, stars - 1) and sites
                             and all(written(self.target(site.call.parts[1 + place])) == written(bare(site.call.parts[1 + at]))
                                     for site in sites)), None)
                if twin is None:
                    continue
                param = unit.function.params[twin]
                for site in sites:
                    del site.call.parts[1 + twin]
                    self.touched(site.unit)
                self.head(unit, [each for each in unit.function.params if each is not param])
                declare(unit, kind, stars - 1, param[2], unary("*", name(pointer)))
                self.program = demand.Program(self.units, self.parts.handlers)

    def mine(self, unit):
        """The variables this pass has to do with: what went by its place, what is made for it, what a call it changed gives"""
        return self.placed.get(unit.name, set()) | self.new.get(unit.name, set()) | {
            node.parts[0].value for statement in unit.statements() for top in statement.expressions for node in top.walk()
            if node.kind == "assign" and node.parts[0].kind == "name" and bare(node.parts[1]).kind == "call"
            and called(bare(node.parts[1])) in self.given_back}

    def finish(self):
        """What the changes leave in variables read once"""
        self.facts = Facts(self.prototypes, self.parts, self.opened)
        self.effects = Effects(self.units, self.facts, self.said)
        self.effects.pure = set(self.said.get("PURE", ()))
        whole = [unit.text() for unit in self.units.values()]
        results, known = copies.result_types(whole), copies.Program(whole)
        for one in sorted(self.changed):
            unit = self.units[one]
            joined(unit, self.new.get(one, ()))
            self.named(unit)
            self.swept(unit)
            clean(unit, results, known)
            returned(unit)
            try:
                Own(unit, self.facts, self.effects, self.mine(unit)).run()
            except copies.Unreadable as problem:
                self.left[str(problem)] += 1
            plainer(unit, Types(self.facts, unit.function))
            unit.function.body = shared(unit.function.body)
            chained(unit)
            stepped(unit, Types(self.facts, unit.function))
            halved(unit, Types(self.facts, unit.function))
            passed(unit)
            direct(unit, Types(self.facts, unit.function))
            flagged(unit)
            returned(unit)
            unit.tidy()
        self.write()


def variables_now(unit):
    return [one for *_, one, _, _ in unit.function.params] + [one for statement in unit.function.body
                                                             if statement.kind == "declare" for one, _, _ in statement.names]


All.variables_now = staticmethod(variables_now)


def declare(unit, kind, stars, one, value=None):
    value = value or (name(NONE) if stars else Expression("number", "0", [], 0, 0))
    first = next((statement for statement in unit.function.body if statement.kind == "declare" and statement.type == kind), None)
    if first is None:
        first = Statement("declare", 0)
        first.type = kind
        unit.function.body.insert(0, first)
    first.names = first.names + [(one, stars, value)]
    first.expressions = [value for _, _, value in first.names if value is not None]


def constants(look):
    """What each step of a function finds its variables at, where it can only be one number: {name: number}, or None for a
    step nothing gets to"""
    states = [None] * len(look.way.atoms)
    states[0], pending = {}, [look.way.atoms[0]]
    while pending:
        atom = pending.pop()
        state = dict(states[atom.index])
        for event in atom.events:
            if event[0] != "use":
                state.pop(event[1], None)
        pairs = [look.assignment(atom)]
        if atom.statement is not None and atom.statement.kind == "declare":
            pairs = [(one, value) for one, _, value in atom.statement.names if value is not None]
        for pair in pairs:
            if pair is not None and number_of(pair[1]) is not None:
                state[pair[0]] = number_of(pair[1])
        ways = [(None, atom.after)] if atom.when is None else [(True, atom.when.get(True, ())), (False, atom.when.get(False, ()))]
        for truth, after in ways:
            there = dict(state)
            if truth is not None and atom.number == 0 and all(event[0] == "use" for event in atom.events):
                look.told(atom.statement.expressions[0], truth, there)
                asked = bare(atom.statement.expressions[0])
                if asked.kind == "binary" and number_of(asked.parts[1]) == 0 and asked.value == ("!=" if truth else "=="):
                    asked = bare(asked.parts[0])
                elif not truth:
                    asked = None
                if asked is not None and asked.kind == "name" and asked.value in look.variables:
                    there.setdefault(asked.value, NOT_0)
            for one in after:
                before = states[one.index]
                new = there if before is None else {each: value for each, value in before.items() if there.get(each) == value}
                if before is None or new != before:
                    states[one.index] = dict(new)
                    pending.append(one)
    return states


# ---- a variable and its copy ----

def joined(unit, new):
    """A variable that was a place of the caller's ('new') and one of the function's own that is only its copy are one"""
    again = True
    while again:
        again = False
        look = All(unit.function)
        look.look()
        live = look.liveness()
        for atom in look.way.atoms:
            pairs = [look.assignment(atom)] if atom.statement is not None and atom.statement.kind == "expression" else [
                (one, value) for one, _, value in atom.statement.names if value is not None] \
                if atom.statement is not None and atom.statement.kind == "declare" else []
            for pair in pairs:
                if pair is None or bare(pair[1]).kind != "name":
                    continue
                one, other = pair[0], bare(pair[1]).value
                if one == other or not {one, other} & set(new) or other not in look.variables or look.variables[one].type != look.variables[other].type \
                        or look.variables[one].param and look.variables[other].param or meets(look, one, other, live):
                    continue
                param = next((each for each in (one, other) if look.variables[each].param), None)
                kept = param or min((one, other), key=lambda each: (copies.plainness(each), len(each)))
                lost = other if kept == one else one
                firsts = {each: value for statement in unit.function.body if statement.kind == "declare"
                          for each, _, value in statement.names}
                if kept == one and lost in firsts and atom.statement.kind == "declare":
                    atom.statement.names = [(each, stars, firsts[lost] if each == kept else value)
                                            for each, stars, value in atom.statement.names]
                for statement in unit.statements():
                    for node in statement.expressions:
                        for part in node.walk():
                            if part.kind == "name" and part.value == lost:
                                part.value = kept
                    if statement.kind == "declare":
                        statement.names = [each for each in statement.names if each[0] != lost]
                        statement.expressions = [value for _, _, value in statement.names if value is not None]
                same = [id(statement) for statement in unit.statements() if statement.kind == "expression"
                        and statement.expressions[0].kind == "assign" and statement.expressions[0].value == "="
                        and written(statement.expressions[0].parts[0]) == written(bare(statement.expressions[0].parts[1])) == kept]
                unit.function.body = [statement for statement in unit.function.body
                                      if statement.kind != "declare" or statement.names]
                unit.tidy(same)
                again = True
                break
            if again:
                break


def meets(look, one, other, before):
    """True if one of two variables is written, with something else, while the other is still to be read"""
    for atom in look.way.atoms:
        live = set().union(*(before[after.index] for after in atom.after)) if atom.after else set()
        statement = atom.statement
        pair = look.assignment(atom)
        copied = pair is not None and bare(pair[1]).kind == "name" and {pair[0], bare(pair[1]).value} == {one, other}
        starts = {each: value for each, _, value in statement.names} if statement is not None and statement.kind == "declare" else {}
        for event in reversed(atom.events):
            if event[0] != "use" and event[1] in (one, other):
                rest = other if event[1] == one else one
                value = starts.get(event[1])
                own = copied or value is not None and bare(value).kind == "name" and bare(value).value == rest
                if not own and rest in live and not (event[1] in starts and event[1] not in live):
                    return True
            if event[0] == "def":
                live.discard(event[1])
            else:
                live.add(event[1])
    return False


# ---- where a result is known, returned ----

NOT_0 = -1                          # what constants() says of a variable known not to be 0


def negated(node):
    """"(a <= b) == 0u" is "a > b" """
    inner = bare(node.parts[0])
    if node.kind == "binary" and node.value in ("==", "!=") and number_of(node.parts[1]) == 0 \
            and inner.kind == "binary" and inner.value in COMPARES:
        return inner if node.value == "!=" else opposite(inner)
    return None


def simpler(value, state):
    """What a function returns, where the variables of 'state' are known"""
    value = bare(copy.deepcopy(value))
    if value.kind == "ternary":
        test = simpler(value.parts[0], state)
        known = state.get(test.value) if test.kind == "name" else number_of(test)
        return value if known is None else simpler(value.parts[1 if known else 2], state)
    if value.kind == "name" and state.get(value.value, NOT_0) != NOT_0:
        return number(state[value.value])
    if value.kind == "binary" and value.value == "==" and number_of(value.parts[1]) == 0:
        test = simpler(value.parts[0], state)
        known = state.get(test.value) if test.kind == "name" else number_of(test)
        return value if known is None else number(int(not known))
    return value


def inner_of(statements):
    return statements[0].body if len(statements) == 1 and statements[0].kind == "block" else statements


def size(statements):
    return len(copies.lines_of(statements, 0))


def types_of(unit):
    """{name: (type, stars)} of a function's variables"""
    found = {one: (kind.strip(), stars) for kind, stars, one, *_ in unit.function.params}
    found.update({one: (statement.type.strip(), stars) for statement in unit.function.body if statement.kind == "declare"
                  for one, stars, _ in statement.names})
    return found


def returned(unit):
    """straight(), where what is returned has the function's own type: "return look();" is not cut to a variable's"""
    types, own = types_of(unit), (unit.function.type.strip(), unit.function.stars)
    if all(types.get(name_in(statement.expressions[0]), own) == own for statement in unit.statements()
           if statement.kind == "return" and statement.expressions):
        straight(unit)


def chained(unit):
    """"else { if (far) ... }" is "else if (far) ..." """
    for statement in unit.statements():
        if statement.kind == "if" and len(statement.other) == 1 and statement.other[0].kind == "block" \
                and len(statement.other[0].body) == 1 and statement.other[0].body[0].kind == "if":
            statement.other = statement.other[0].body


def ended(statements, value, own):
    """The statements, each way out of them at their end giving 'value' ('own': a variable of the function's type)"""
    last = statements[-1] if statements else None
    if last is not None and last.kind in ("return", "jump"):
        return statements
    if last is not None and last.kind == "block":
        return statements[:-1] + ended(last.body, value, own)
    if last is not None and last.kind == "if":
        body = ended(inner_of(last.body), value, own)
        other = ended(inner_of(last.other), value, own) if last.other else [give(copy.deepcopy(value))]
        if size(other) < size(body):
            last.expressions, body, other = [opposite(last.expressions[0])], other, body
        last.body, last.other = demand.branch(body), []
        return statements + other
    if last is not None and last.kind == "for" and not last.expressions and not last.other:
        for some, at in breaks(last.body):
            some[at] = give(copy.deepcopy(value))
        return statements
    node = last.expressions[0] if last is not None and last.kind == "expression" else None
    if own and node is not None and node.kind == "assign" and node.value == "=" and written(node.parts[0]) == written(value):
        return statements[:-1] + [give(node.parts[1])]
    return statements + [give(copy.deepcopy(value))]


def breaks(statements):
    """[(the list, the place)] of every break of the loop whose body this is"""
    found = []
    for at, statement in enumerate(statements):
        if statement.kind == "jump" and statement.value == "break":
            found.append((statements, at))
        elif statement.kind in ("if", "block"):
            found += breaks(statement.body) + breaks(statement.other)
    return found


def fallen(statements, value):
    """The statements without the "return value;" at their ends, which comes after them anyway"""
    if statements and statements[-1].kind == "return" and [written(one) for one in statements[-1].expressions] == [value]:
        statements = statements[:-1]
    last = statements[-1] if statements else None
    if last is not None and last.kind == "if":
        for part in ("body", "other"):
            some = getattr(last, part)
            if some:
                left = fallen(inner_of(some), value)
                if left:
                    setattr(last, part, demand.branch(left))
    return statements


def shared(statements):
    """"if (far) { move(); stop(); } else { turn(); stop(); }": what both ways end with comes after them, once"""
    done = []
    for statement in statements:
        statement.body = shared(statement.body)
        statement.other = shared(statement.other) if statement.kind != "for" else statement.other
        done.append(statement)
        if statement.kind != "if" or not statement.other:
            continue
        one, other, after = list(inner_of(statement.body)), list(inner_of(statement.other)), []
        while len(one) > 1 and len(other) > 1 or len(one) + len(other) > 2 and one and other:
            if one[-1].kind != "expression" or copies.lines_of(one[-1:], 0) != copies.lines_of(other[-1:], 0):
                break
            after.insert(0, one.pop())
            other.pop()
        if after:
            if not one:
                statement.expressions, one, other = [opposite(statement.expressions[0])], other, []
            statement.body, statement.other = demand.branch(one), demand.branch(other) if other else []
            done += after
    return done


def sunk(unit):
    """"found = 0u; break; ... return found;" is "return 0u;": what the function gives, where each way says it"""
    body = unit.function.body
    if not body or body[-1].kind != "return" or not body[-1].expressions:
        return
    value, kept, lines = bare(body[-1].expressions[0]), copy.deepcopy(body), size(body)
    if value.kind not in ("name", "ternary", "binary"):
        return
    whole = written(value)
    unit.function.body = body = shared(body)
    own = value.kind == "name" and types_of(unit).get(value.value) == (unit.function.type.strip(), unit.function.stars)
    first = [statement for statement in body if statement.kind == "declare"]
    unit.function.body = first + ended(body[len(first):-1], value, own)
    look = All(unit.function)
    look.look()
    for atom, state in zip(look.way.atoms, constants(look)):
        if state is not None and atom.statement is not None and atom.statement.kind == "return" and atom.statement.expressions \
                and written(atom.statement.expressions[0]) == whole:
            atom.statement.expressions = [simpler(value, state)]
    returned(unit)
    flagged(unit)
    ends = [statement for statement in unit.statements() if statement.kind == "return"]
    left = [statement for statement in ends if written(statement.expressions[0]) == whole]
    if len(left) > 1 or len(ends) > 1 and len(left) == len(ends):
        unit.function.body = shared(kept)
        flagged(unit)
        return
    last = unit.function.body[-1]
    if last.kind == "return":
        unit.function.body = fallen(unit.function.body[:-1], written(last.expressions[0])) + [last]
    if size(unit.function.body) > lines + 3:
        unit.function.body = shared(kept)
        flagged(unit)


def flagged(unit):
    """"found = slot != NULL; return found ? slot : NULL;" is "return slot;", and with any other flag it asks first"""
    for owner, part, some in list(lists(unit)):
        if not some:
            continue
        asked = some[-2] if len(some) > 1 and some[-2].kind == "if" and some[-1].kind == "return" and some[-1].expressions else None
        if asked is not None and copies.lines_of([asked], 0) == [
                f"if ({written(some[-1].expressions[0])} == {NONE})", f"\treturn {NONE};"]:
            del some[-2]
            continue
        value = bare(some[-1].expressions[0]) if some[-1].kind == "return" and some[-1].expressions else None
        if value is None or value.kind != "ternary" or written(value.parts[2]) != NONE or bare(value.parts[0]).kind != "name":
            continue
        flag, found = bare(value.parts[0]).value, value.parts[1]
        node = some[-2].expressions[0] if len(some) > 1 and some[-2].kind == "expression" else None
        if node is not None and node.kind == "assign" and node.value == "=" and written(node.parts[0]) == flag \
                and written(bare(node.parts[1])) == f"{written(found)} != {NONE}":
            some[-1].expressions = [found]
            continue
        some[-1:] = [test(binary("==", name(flag), number(0)), [give(name(NONE))]), give(found)]
        if owner is not None and owner.kind == "if":
            setattr(owner, part, demand.branch(some))


# ---- a variable that only passes something on ----

def stepped(unit, types):
    """"step -= 4u; job->step = step;", 'step' read by nothing after, is "job->step = step - 4u;" """
    look = All(unit.function)
    look.look()
    gone = []
    for number_, (atom, place) in enumerate(look.reached.definitions):
        uses, node = look.reached.uses.get(number_, ()), atom.statement.expressions[0] if atom.statement is not None \
            and atom.statement.kind == "expression" else None
        if node is None or node.kind != "assign" or node.value == "=" or node.parts[0].kind != "name" or len(uses) != 1 \
                or atom.events[place][1] != node.parts[0].value:
            continue
        (use, spot), = uses
        then = use.statement.expressions[0] if use.statement is not None and use.statement.kind == "expression" else None
        variable = node.parts[0].value
        if atom.after != [use] or look.reached.reaching[use.index, spot] != 1 or then is None or then.kind != "assign" \
                or then.value != "=" or then.parts[1].kind != "name" or then.parts[1].value != variable \
                or variable in {each.value for each in then.parts[0].walk() if each.kind == "name"} \
                or not 0 < width(types.type(then.parts[0])) <= width(types.type(node.parts[0])):
            continue
        then.parts[1] = binary(node.value[:-1], tight(node.parts[0]), tight(node.parts[1]))
        gone.append(id(atom.statement))
    if gone:
        unit.tidy(gone)


def halved(unit, types):
    """"pair = (place << 8) | value; rank = pair >> 8;", 'pair' read by nothing else, is "rank = place;" """
    look = All(unit.function)
    look.look()
    gone = []
    for number_, (atom, place) in enumerate(look.reached.definitions):
        pair, uses = look.assigned(atom, place), look.reached.uses.get(number_, ())
        value = bare(pair[1]) if pair is not None else None
        if value is None or value.kind != "binary" or value.value != "|" or len(uses) != 1 \
                or width(types.type(name(pair[0]))) != 16 or signed(types.type(name(pair[0]))):
            continue
        (use, spot), = uses
        high, low = bare(value.parts[0]), types.most(value.parts[1])
        if atom.after != [use] or use.statement is None or look.reached.reaching[use.index, spot] != 1 \
                or high.kind != "binary" or high.value != "<<" or number_of(high.parts[1]) != 8 \
                or (types.most(high.parts[0]) or 256) > 255 or low is None or low > 255:
            continue
        for top in use.statement.expressions:
            for node in top.walk():
                if node.kind == "binary" and node.value == ">>" and number_of(node.parts[1]) == 8 \
                        and bare(node.parts[0]).kind == "name" and bare(node.parts[0]).value == pair[0]:
                    inner = bare(high.parts[0])
                    node.kind, node.value, node.parts = inner.kind, inner.value, inner.parts
                    gone.append(id(atom.statement))
                    break
    if gone:
        unit.tidy(gone)


def direct(unit, types):
    """"text = words; print(place, text);", 'text' that table read once, is "print(place, words);"; and "at = find(object);
    return CELL(at)->value;" is "return CELL(find(object))->value;" """
    look = All(unit.function)
    look.look()
    gone = []
    for number_, (atom, place) in enumerate(look.reached.definitions):
        pair, uses = look.assigned(atom, place), look.reached.uses.get(number_, ())
        value = bare(pair[1]) if pair is not None else None
        if value is None or len(uses) != 1:
            continue
        (use, spot), = uses
        if use.statement is None or use.events[spot][0] != "use" or look.reached.reaching[use.index, spot] != 1:
            continue
        slot = use.events[spot][2]
        path = [node for node in slot.path if isinstance(node, Expression) and node.kind != "paren"]
        kind = types.type(name(pair[0]))
        if not path or path[-1].kind != "call" or path[-1].parts[0] is slot.node:
            continue
        # (what a pointer to constant data is set to and is no variable is a table's name)
        table = value.kind == "name" and value.value not in look.variables and value.value != NONE \
            and kind is not None and kind[1] == 1 and kind[0].startswith("const")
        found = value.kind == "call" and called(path[-1]) in types.facts.macros and use.statement.kind == "return" \
            and atom.after == [use] and sum(node.kind == "name" for top in use.statement.expressions for node in top.walk()) == 2
        if table or found and types.type(value) == kind:
            path[-1].parts = [value if bare(part) is slot.node else part for part in path[-1].parts]
            gone.append(id(atom.statement))
    if gone:
        unit.tidy(gone)


def passed(unit):
    """"range = first; range = find(object, range);" is "range = find(object, first);", and "found = slot != NULL;" read once,
    right after, by what asks for it, is asked there"""
    for _, _, some in list(lists(unit)):
        at = 0
        while at + 1 < len(some):
            one, other = (each.expressions[0] if each.kind == "expression" else None for each in some[at:at + 2])
            if one is not None and other is not None and one.kind == other.kind == "assign" and one.value == other.value == "=" \
                    and one.parts[0].kind == "name" and written(one.parts[0]) == written(other.parts[0]):
                variable, value, types = one.parts[0].value, bare(one.parts[1]), types_of(unit)
                read = [node for node in other.parts[1].walk() if node.kind == "name" and node.value == variable]
                if read and value.kind == "name" and types.get(variable) == types.get(value.value, ()):
                    for node in read:
                        node.value = value.value
                    del some[at]
                    continue
                if len(read) == 1 and called(value) in ("OBJECT", "OBJECT_NUMBER", "AFTER") and bare(other.parts[1]).kind == "call" \
                        and any(bare(part) is read[0] for part in bare(other.parts[1]).parts[1:]) \
                        and not any(node.kind == "call" for part in bare(other.parts[1]).parts[1:] for node in part.walk()):
                    call = bare(other.parts[1])
                    call.parts = [value if bare(part) is read[0] else part for part in call.parts]
                    del some[at]
                    continue
            at += 1
    again = True
    while again:
        again = False
        look = All(unit.function)
        look.look()
        for number_, (atom, place) in enumerate(look.reached.definitions):
            pair, uses = look.assigned(atom, place), look.reached.uses.get(number_, ())
            if pair is None or len(uses) != 1:
                continue
            pointer = "*" in look.variables[pair[0]].type and bare(pair[1]).kind == "call"
            if not pointer and (look.variables[pair[0]].type.strip() != FLAG or bare(pair[1]).kind != "call" and (
                    bare(pair[1]).kind != "binary" or bare(pair[1]).value not in COMPARES + ("&&", "||"))):
                continue
            (use, spot), = uses
            if atom.after != [use] or use.events[spot][0] != "use" or look.reached.reaching[use.index, spot] != 1:
                continue
            slot, value = use.events[spot][2], bare(pair[1])
            path = [node for node in slot.path if isinstance(node, Expression) and node.kind != "paren"]
            turned = bool(path) and path[-1].kind == "binary" and path[-1].value in ("==", "!=") \
                and (written(path[-1].parts[1]) == NONE if pointer else number_of(path[-1].parts[1]) == 0)
            if pointer:
                if not turned:
                    continue
                value = binary(path[-1].value, value, path[-1].parts[1])
            elif turned:
                value = value if path[-1].value == "!=" else opposite(value)
            spot_ = path[-1] if turned else slot.node
            outer = path[-1 - turned] if len(path) > turned else None
            if outer is None and use.statement is not None and use.statement.kind in ("if", "do") and use.number == 0:
                if len(written(value)) > 90:
                    continue
                use.statement.expressions = [value]
            elif outer is not None and outer.kind == "ternary" and value.kind != "call" and any(node is spot_ for node in bare(outer.parts[0]).walk()) \
                    and bare(outer.parts[0]) is spot_ and len(path) == turned + 1 + (path[0].kind == "assign") \
                    and (path[0].kind != "assign" or path[0].parts[0].kind == "name"):
                outer.parts[0] = value
            else:
                continue
            unit.tidy([id(atom.statement)])
            again = True
            break


# ---- the way it is written ----

def plainer(unit, types):
    """"if (cell >> 7)" is "if ((cell & 0x80u) != 0u)", ADDRESS(OBJECT(at)) is at, "picture = picture + 1;" is "picture++;" """
    def truth(node):
        inner = bare(node)
        if inner.kind == "binary" and inner.value in ("&&", "||"):
            inner.parts = [truth(part) for part in inner.parts]
            return node
        mark, value = "!=", inner
        if inner.kind == "binary" and inner.value in ("==", "!=") and number_of(inner.parts[1]) == 0:
            mark, value = inner.value, bare(inner.parts[0])
        bits = width(types.type(value.parts[0])) if value.kind == "binary" and value.value == ">>" else 0
        if bits in (8, 16) and types.type(value.parts[0])[0].startswith("u") and number_of(value.parts[1]) == bits - 1:
            top = Expression("paren", None, [binary("&", value.parts[0], number(1 << bits - 1))], 0, 0)
            new = binary(mark, top, number(0))
            return new if node.kind != "paren" else Expression("paren", None, [new], 0, 0)
        return node

    def change(node):
        if called(node) == "ADDRESS" and called(bare(node.parts[1])) == "OBJECT" and len(node.parts) == 2:
            inner = bare(node.parts[1]).parts[1]
            if width(types.type(inner)) == 16:
                return inner
        if node.kind == "binary" and node.value in ("==", "!=") and None not in (number_of(part) for part in node.parts):
            return number(int((number_of(node.parts[0]) == number_of(node.parts[1])) == (node.value == "==")))
        return negated(node) if node.kind == "binary" else None
    everywhere(unit, change)
    for statement in unit.statements():
        if statement.kind in ("if", "while", "do") and statement.expressions:
            statement.expressions[0] = truth(statement.expressions[0])
        node = statement.expressions[0] if statement.kind == "expression" else None
        if node is not None and node.kind == "assign" and node.value == "=" and node.parts[0].kind == "name":
            value = bare(node.parts[1])
            if value.kind == "binary" and value.value in ("+", "-") and written(value.parts[0]) == node.parts[0].value \
                    and number_of(value.parts[1]) == 1:
                statement.expressions = [Expression("postfix", value.value * 2, [node.parts[0]], 0, 0)]


def tidy(texts, prototypes, parts, opened, said, report=print):
    """The program's C and prototypes ({entry: text}), changed; see plainer.py"""
    handing = Handing(texts, prototypes, parts, opened, said)
    texts, prototypes = handing.run(report)
    names = handing.names
    report(f"results:    {len(names.get('said', ()))} results are worked out by who calls, {len(names.get('none', ()))} functions give a "
           f"pointer or NULL, {len(names.get('given', ()))} return the one they had a pointer for, "
           f"{len(names.get('compared', ()))} leave a comparison to be made")
    left = {one: [param[2] for param in unit.function.params if demand.is_out(*param[:2]) and any(
        node.kind == "assign" and pointed(node.parts[0]) == param[2] for statement in unit.statements()
        for top in statement.expressions for node in top.walk())] for one, unit in handing.units.items()}
    report("            by pointer still: " + ", ".join(f"{one} ({', '.join(some)})" for one, some in sorted(left.items()) if some))
    return texts, prototypes
