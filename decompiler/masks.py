# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        masks.py
Description: a state is switched on as it is, not cut to the seven bits the processor's table of jumps had room for
Version:     0.1.0
Created:     30-12-2026
Modified:    30-12-2026
Author:      Sebastian Toyos

The processor jumps by a table of places of two bytes: it doubles the state in a register of 8 bits, and the top bit falls
out. The C keeps that as "switch (object->state & 0x7F)". The mask says nothing where no state has that bit but those whose
case has it too, and then a person writes "switch (object->state)". This step takes it out where the program shows so:

  sites      every "switch (x & 0x7F)" and every "table[x & 0x7F]". The values that would go another way without the mask
             are those with the top bit unlike the case they are taken for (0x83 where there is a case 3; 0x7F where
             there is a case 0xFF); of an index, all with the top bit.
  Program    who puts what in the place that is switched on, in the whole program: a variable of the memory, a field of a
             record, or a variable or a parameter, followed to the places it is a copy of. A number is itself; one place put in
             another has what that one has; of the rest, what casts.py knows of its range, or a rule.
  steps      "x++" and "x--" are followed by where they are: inside a case of a switch on that same place of that same object,
             or in what only such a case calls (and in no loop there), the value is a case's and one more, which is far
             from the top bit.
  kinds      an object is of one kind from when it is made, cleared, to when it goes: who has it is the call that hands
             it over first, in the function that runs that list of objects (RUNS). What one kind of object counts in a field
             is not seen by the switches only others get to. What is put in an object by another (its maker's "child->state")
             may be any kind's, and has to be right for all.

A mask stays where any of that is not shown, and the pass says which and why. tools/check_masks.py measures it: it writes the C
as it was before with a question in each of those places, for the plays and for check_same_c.py.

The rules (plain_rules/masks.py):
  ENTRIES  the functions the board starts: what these do not reach nothing calls, and what it puts anywhere is not counted
  RUNS   {function: why}: runs each of the objects it goes over by the handler of its own kind, or only the scene's own
  FRESH  {function: how}: gives out a cleared object of a list, for any of the list's kinds; apart only from the scenes' own
  MARKED {"structure.field": which}: the top bit of the field is a mark of its own: the mask stays
  DATA   {"structure.field": (values, why)}: a field nothing of the C puts, by what the data has there
  OWN_NAME {"structure.field": why}: what other names put in those bytes is gone when this one is switched on
  PUTS   {"function: object->state = table[n].step": (values, why)}: what a value holds that only the data can tell
  UNSEEN {"function: x = value": why}: what is put is put again before anything is switched on it
  STEPS  {"function: x++": why}: a step the program does not show to be of a state just switched on
  SEEN   {"function: x": why}: a mask of what the function has just seen to be without the top bit
  KEPT   {"function: x": why}: a mask that says something, and stays
A rule nothing asks for stops the pass.
"""
import re
from collections import Counter, defaultdict

from .c_text import Expression
from .casts import Body, headers_of
from .copies import bare, number_of, said
from .fields import Shapes
from .leftovers import Unit
from .literals import Declared
from .units import names_in

MASK, TOP = 0x7F, 0x80
HALVES = {"LOW_BYTE": 0, "HIGH_BYTE": 1}
FAR = 0x30                  # a state's number and what one turn may add to it stay this far from the top bit
LOOPS = {"for", "while", "do"}
BY = "; by "                # (between what is put and what put that)


def masked(node):
    """What "x & 0x7F" cuts, or None"""
    node = bare(node)
    if node.kind == "binary" and node.value == "&" and number_of(node.parts[1]) == MASK:
        return bare(node.parts[0])
    return None


def number_node(value):
    return Expression("number", str(value), [], 0, 0)


def pointer_of(node):
    """The pointer or the record a member is of, however deep; None for no member"""
    node = bare(node)
    if node.kind != "member":
        return None
    while node.kind == "member":
        node = bare(node.parts[0])
    return node


AFTER = re.compile(r"AFTER\((\w+), (-?\d+)\)")


class Program:
    """Who puts what where, and who hands which object to whom"""

    def __init__(self, bodies, rules, declarations):
        self.bodies, self.rules, self.asked, self.shapes = bodies, rules, set(), Shapes(declarations).fields
        many = defaultdict(int)             # (a list's name -> how many it has, the most of any)
        for one, count in re.findall(r"^\t+\w+ (\w+)\[(\w+)\];", declarations, re.M):
            many[one] = max(many[one], int(count, 0))
        self.lengths = {(root, place): size * many[path.rpartition(".")[2]] for root, fields in self.shapes.items()
                        for path, (place, size, _, listed) in fields.items() if listed and not path.rpartition(".")[2].startswith("pad_")}
        # (a field by where it is: the kinds of object have names of their own for the same bytes)
        self.view_of = {}                   # {how a put or a step is said: the names of the family it is put by, "" for every object's}
        self.views = defaultdict(set)       # {(function, pointer): the families whose names it is used by}
        self.used_by = defaultdict(set)     # {a kind of object: the families whose names it is used by}
        self.named = {kind: {self.spot(*text.rsplit(".", 1)): text for text in rules.get(kind, {})} for kind in ("MARKED", "DATA")}
        self.params = {name: [param[2] for param in body.function.params] for name, body in bodies.items()}
        self.puts = defaultdict(list)       # place -> [(function, the object's pointer, the whole as it is said, value)]
        self.steps = defaultdict(list)      # place -> [(function, how it is said, the object's pointer, what is switched on there)]
        self.calls = defaultdict(list)      # function -> [(who calls it, {parameter: what it is given}, what is switched on there)]
        self.sites = []                     # (function, statement or index, its place in it, x, the cases or None)
        self.seen_kinds, self.seen_apart, self.seen_values, self.found = {}, {}, {}, None
        for name in bodies:
            self.read(name)
        # (what is only reached from a function nothing calls puts nothing anywhere)
        reached, waiting, calls = set(), list(rules["ENTRIES"]), defaultdict(set)
        if set(waiting) - set(bodies):
            raise SystemExit("masks: no such entries: " + ", ".join(sorted(set(waiting) - set(bodies))))
        for called, places in self.calls.items():
            for who, *_ in places:
                calls[who].add(called)
        while waiting:
            name = waiting.pop()
            if name not in reached:
                reached.add(name)
                waiting += calls[name]
        self.unreached = set(bodies) - reached
        if len(self.unreached) * 10 > len(bodies):
            raise SystemExit(f"masks: {len(self.unreached)} of {len(bodies)} functions not reached: the entries are not all")

    # ---- what a function has ----

    def place(self, name, node):
        """(the place, the pointer to its object's record or "") of an expression, or None"""
        body, node = self.bodies[name], bare(node)
        if node.kind == "name":
            return (("local", name, node.value), "") if node.value in body.names else None
        if node.kind == "call" and node.parts[0].kind == "name" and node.parts[0].value in self.bodies:
            return ("local", node.parts[0].value, "return"), ""
        if node.kind != "member":
            return None
        kind = body.kind(node.parts[0])
        kind = kind[1] if kind and kind[0] == "pointer" else kind
        if not kind or kind[0] != "struct":
            return None
        base = said(pointer_of(node))
        if base != "ram":
            self.views[name, base].add(kind[1].partition(".")[2])
        return self.spot(kind[1], node.value.lstrip("->.")), "" if base == "ram" else base

    def family(self, name, text, node):
        """Notes by which name a put is"""
        node = bare(node)
        for part in node.walk():
            if part.kind == "member":
                kind = self.bodies[name].kind(part.parts[0])
                kind = kind[1] if kind and kind[0] == "pointer" else kind
                if kind and kind[0] == "struct":
                    root, _, view = kind[1].partition(".")
                    self.view_of[text] = part.value.lstrip("->.") if root == "work_ram" else view
                return

    def spot(self, struct, field):
        """A field by its structure and its bytes there: ("field", structure, the first, how many)"""
        root, _, view = struct.partition(".")
        path = f"{view}.{field}" if view else field
        if path not in self.shapes.get(root, {}):
            return "field", struct, field, 0
        place, size, _, many = self.shapes[root][path]
        return "field", root, place, size if not many else 0

    def wide(self, place, name, base, text, value, mark="="):
        """What is put in more than one byte, in each of them; a list's in the ones another name says too"""
        kind, root, first, size = place
        if size == 1 or not isinstance(first, int):
            return
        for byte in range(size or self.lengths.get((root, first), 0)):
            node = None if value is None else Expression("byte", byte, [value], 0, 0)
            if mark != "=":
                # ("x &= 0xFF00u" is 0 in the one byte and what it was in the other)
                bits = self.number(name, value) if mark in ("&=", "|=", "^=") and size else None
                bits = None if bits is None else bits >> 8 * byte & 0xFF
                if bits == (0xFF if mark == "&=" else 0):
                    continue
                node = number_node(0) if mark == "&=" and bits == 0 else None
            self.puts["field", root, first + byte, 1].append((name, base, text, node if size else value))

    def read(self, name):
        body = self.bodies[name]

        def expressions(top, inside):
            for node in top.walk():
                if node.kind == "assign":
                    self.put(name, node.parts[0], node, node.parts[1])
                elif node.kind in ("postfix", "unary") and node.value in ("++", "--"):
                    place = self.place(name, node.parts[0])
                    if place:
                        self.family(name, f"{name}: {said(node.parts[0])}{node.value}", node.parts[0])
                        self.steps[place[0]].append((name, f"{name}: {said(node.parts[0])}{node.value}", place[1], inside))
                        if place[0][0] == "field":
                            self.wide(place[0], name, place[1], f"{name}: {said(node.parts[0])}{node.value}", None)
                elif node.kind == "unary" and node.value == "&":
                    place = self.place(name, node.parts[0])
                    if place:
                        self.family(name, f"{name}: {said(node)}", node.parts[0])
                        self.puts[place[0]].append((name, place[1], f"{name}: {said(node)}", None))
                        if place[0][0] == "field":
                            self.wide(place[0], name, place[1], f"{name}: {said(node)}", None)
                elif node.kind == "call" and node.parts[0].kind == "name" and node.parts[0].value in self.params:
                    called = node.parts[0].value
                    self.calls[called].append((name, dict(zip(self.params[called], map(bare, node.parts[1:]))), inside))
                    for param, given in zip(self.params[called], node.parts[1:]):
                        self.puts["local", called, param].append((name, "", f"{name}: {called}({said(given)})", given))
                elif node.kind == "index" and masked(node.parts[1]) is not None:
                    self.sites.append((name, node, masked(node.parts[1]), None))

        def visit(statements, inside):
            for statement in statements:
                if statement.kind == "declare":
                    for variable, _, value in statement.names:
                        if value is not None:
                            self.puts["local", name, variable].append((name, "", f"{name}: {variable} = {said(value)}", value))
                            expressions(value, inside)
                else:
                    for top in statement.expressions:
                        expressions(top, inside)
                        if statement.kind == "return":
                            self.puts["local", name, "return"].append((name, "", f"{name}: return {said(top)}", top))
                now = frozenset() if statement.kind in LOOPS else inside
                if statement.kind == "switch":
                    top = statement.expressions[0]
                    what = masked(top) or bare(top)
                    place = self.place(name, what)
                    if place:
                        now |= {place}
                    if masked(top) is not None:
                        self.sites.append((name, statement, what, self.cases(body, statement)))
                visit(statement.body, now)
                visit(statement.other, now)
        visit(body.function.body, frozenset())

    def put(self, name, target, whole, value):
        place = self.place(name, target)
        text = f"{name}: {said(whole)}"
        self.family(name, text, target)
        if place:
            self.puts[place[0]].append((name, place[1], text, value if whole.value == "=" else None))
            if place[0][0] == "field":
                self.wide(place[0], name, place[1], text, value, whole.value)
        elif self.half(name, target, text, value if whole.value == "=" else None):
            return
        else:
            # (a part of a place, by a macro or a pointer: whatever it is of may have anything)
            for node in target.walk():
                inner = self.place(name, node) if node.kind == "member" else None
                if inner:
                    self.puts[inner[0]].append((name, inner[1], text, None))
                    self.wide(inner[0], name, inner[1], text, None)

    def half(self, name, target, text, value):
        """Notes what "LOW_BYTE(x) = y" and "HIGH_BYTE(x) = y" put in the byte of x; whether it was one"""
        target = bare(target)
        if target.kind != "call" or target.parts[0].kind != "name" or target.parts[0].value not in HALVES:
            return False
        place = self.place(name, target.parts[1])
        if not place or place[0][0] != "field" or place[0][3] != 2:
            return False
        _, root, first, _ = place[0]
        self.puts[place[0]].append((name, place[1], text, None))
        self.puts["field", root, first + HALVES[target.parts[0].value], 1].append((name, place[1], text, value))
        return True

    @staticmethod
    def cases(body, statement):
        """[(the case's node, its value)] of a switch, those of the switches in it not"""
        found = []

        def visit(statements):
            for inner in statements:
                if inner.kind == "case" and inner.expressions:
                    node = inner.expressions[0]
                    value = body.value(masked(node) or node)
                    found.append((inner, None if value is None or value.low != value.high else value.low))
                elif inner.kind != "switch":
                    visit(inner.body + inner.other)
        visit(statement.body)
        return found

    def number(self, name, node):
        """What an expression of numbers alone is, or None"""
        node = bare(node)
        if node.kind == "unary" and node.value == "~":
            inner = self.number(name, node.parts[0])
            return None if inner is None else ~inner
        if node.kind == "binary" and node.value in ("|", "&"):
            one, other = (self.number(name, part) for part in node.parts)
            return None if one is None or other is None else one | other if node.value == "|" else one & other
        value = self.bodies[name].value(node)
        return value.low if value is not None and value.low == value.high else None

    # ---- the steps ----

    def is_place(self, name, variable, place, base, seen=()):
        """True if a variable only ever is what 'place' of the object 'base' holds (or a number it starts with)"""
        if (name, variable) in seen:
            return False
        seen += (name, variable),
        puts, found = self.puts["local", name, variable], False
        for who, _, _, value in puts:
            if value is None:
                return False
            if who == name and variable not in self.params[name] and self.number(who, value) is not None:
                continue
            other, wanted = base, self.place(who, value)
            if variable in self.params[name]:
                given = [each for caller, each, _ in self.calls[name] if caller == who and each.get(variable) is bare(value)]
                if len(given) != 1 or base and (base not in given[0] or given[0][base].kind != "name"):
                    return False
                other = given[0][base].value if base else ""
            if wanted == (place, other):
                found = True
            elif wanted and wanted[0][0] == "local" and self.is_place(who, wanted[0][2], place, other, seen):
                found = True
            else:
                return False
        return found

    def switched(self, place, name, base, inside, seen=frozenset()):
        """True if every way to a spot of 'name' is in a case of a switch on 'place' of what 'base' points at there"""
        if any(one == (place, base) or one[0][0] == "local" and self.is_place(name, one[0][2], place, base) for one in inside):
            return True
        if name in seen:
            return True
        if base and base not in self.params[name] or not self.calls[name]:
            return False
        for who, given, there in self.calls[name]:
            other = ""
            if base:
                if base not in given or given[base].kind != "name":
                    return False
                other = given[base].value
            if not self.switched(place, who, other, there, seen | {name}):
                return False
        return True

    # ---- the kinds of object ----

    def kinds(self, name, base, seen=frozenset()):
        """Where what 'base' points at in 'name' comes from: {(function, the call that hands it over)}"""
        if (name, base) in self.seen_kinds:
            return self.seen_kinds[name, base]
        if name in seen:
            return frozenset()
        found = set()
        after = AFTER.fullmatch(base)
        if after and after[1] in self.params[name]:
            return frozenset((who, f"{call} {after[2]} after") for who, call in self.kinds(name, after[1], seen))
        if base in self.params[name]:
            for who, given, _ in self.calls[name]:
                if who in self.unreached:
                    continue
                node = given.get(base)
                if node is not None and node.kind == "name" and node.value in self.params[who]:
                    found |= self.kinds(who, node.value, seen | {name})
                else:
                    found.add((who, name))
        if base not in self.params[name] or not self.calls[name]:
            found.add((name, base))
        found = frozenset(found)
        if not seen:
            self.seen_kinds[name, base] = found
        return found

    def families(self, mine):
        """The families whose names the objects 'mine' are used by, anywhere"""
        if not self.used_by:
            for (name, base), views in list(self.views.items()):
                for one in self.kinds(name, base):
                    self.used_by[one] |= views
        return set().union(*(self.used_by[one] for one in mine))

    def own(self, name, node):
        """The rule's text of a field of the memory with other names, or None"""
        body, node = self.bodies[name], bare(node)
        kind = body.kind(node.parts[0]) if node.kind == "member" else None
        kind = kind[1] if kind and kind[0] == "pointer" else kind
        text = f"{kind[1]}.{node.value.lstrip('->.')}" if kind and kind[0] == "struct" else ""
        return text if text in self.rules.get("OWN_NAME", {}) else None

    def other(self, own, how):
        """True if what is put is put by another name than the rule's"""
        if own is None:
            return False
        self.asked.add(own)
        return self.view_of.get(how.partition(BY)[0], "") not in ("", *own.split(".")[1:])

    def apart(self, who, base, mine, how=""):
        """True if what 'base' points at in 'who' is never one of the objects 'mine' are"""
        if not base or not mine:
            return False
        view = self.view_of.get(how, "")
        asked = who, base, mine, view
        if asked not in self.seen_apart:
            self.seen_apart[asked] = self.parted(who, base, mine, view)
        return self.seen_apart[asked]

    def parted(self, who, base, mine, view):
        families = self.families(mine) if view else ()
        if families and view not in families:
            return True                     # (a field of a family is of its own objects; of one nothing calls by a family's name, it is not known)
        kinds, runs, fresh = self.kinds(who, base), self.rules.get("RUNS", {}), self.rules.get("FRESH", {})
        for one, _ in kinds | mine:
            if one not in runs and one not in fresh:
                return False
            self.asked.add(one)
        for some, others in ((kinds, mine), (mine, kinds)):
            # (what is given out may be of any kind a list has, and is none of a scene's own)
            if any(one in fresh for one, _ in some) and not all(runs.get(one) in self.rules["UNLISTED"] for one, _ in others):
                return False
        return not kinds & mine

    # ---- the values ----

    def value(self, name, text, node):
        """({a value: who puts it}, [(who may put anything, its object's pointer, how it is said)]) of what is assigned"""
        if text in self.rules.get("UNSEEN", {}):
            self.asked.add(text)
            return {}, []
        rule = self.rules.get("PUTS", {}).get(text)
        if rule:
            self.asked.add(text)
            return {value & 0xFF: text for value in rule[0]}, []
        if node is not None and node.kind == "byte":
            return self.byte(name, text, node.parts[0], node.value)
        if node is not None:
            node = bare(node)
            while node.kind == "cast" and node.value in ("uint8_t", "int8_t"):
                node = bare(node.parts[0])
            if node.kind == "ternary":
                (one, some), (other, more) = (self.value(name, text, part) for part in node.parts[1:])
                return {**one, **other}, some + more
            number = self.bodies[name].value(node)
            place = self.place(name, node)
            if number is not None and number.low == number.high:
                return {number.low & 0xFF: text}, []
            if place and not self.puts[place[0]] and not self.steps[place[0]]:
                # (nothing of the program puts it: it is of the data, or nothing at all is known of it)
                return {}, [(name, "", f"{text}, which is of the data")]
            if place:
                return self.held(name, node, place, place[0])
            if number is not None and number.high - number.low < TOP:
                return {value & 0xFF: text for value in range(number.low, number.high + 1)}, []
            if node.kind == "binary" and node.value == "&":
                bits = self.number(name, node.parts[1])
                if bits is not None:
                    return {value: text for value in range(0x100) if not value & ~bits}, []
        return {}, [(name, "", text)]

    def held(self, name, node, place, spot):
        """The same of what 'node', which is 'place', has in 'spot' of it"""
        values, loose = self.values(spot)
        if place[0][0] != "field":
            return values, loose
        # (a field of this object: what is put in it, not what other kinds have there)
        mine, own = self.kinds(name, place[1]) if place[1] else (), self.own(name, node)
        near = lambda one: not self.other(own, one[2]) and not self.apart(one[0], one[1], mine, one[2].partition(BY)[0])
        return ({value: some for value, who in values.items() if (some := list(filter(near, who)))}, list(filter(near, loose)))

    def byte(self, name, text, node, byte):
        """The same of one byte of a number of two, the low one being the first"""
        node, body, shift = bare(node), self.bodies[name], 8 * byte
        while node.kind == "cast" and node.value in ("uint16_t", "int16_t", "uint32_t", "int32_t"):
            node = bare(node.parts[0])
        if node.kind == "ternary":
            (one, some), (other, more) = (self.byte(name, text, part, byte) for part in node.parts[1:])
            return {**one, **other}, some + more
        number, place, kind = body.value(node), self.place(name, node), body.kind(node)
        if number is not None and number.high >> shift == number.low >> shift:
            return {number.low >> shift & 0xFF: text}, []
        if node.kind == "binary" and node.value == "&":
            bits = self.number(name, node.parts[1])
            if bits is not None and not bits >> shift & 0xFF:
                return {0: text}, []
        if place and kind and kind[:2] == ("int", 16):
            spot = ("field", place[0][1], place[0][2] + byte, 1) if place[0][0] == "field" and place[0][3] == 2 \
                else (*place[0], byte) if place[0][0] == "local" else None
            if spot and (place[0][0] == "local" or self.puts[spot]):
                return self.held(name, node, place, spot)
        if number is not None and (number.high >> shift) - (number.low >> shift) < TOP:
            return {value & 0xFF: text for value in range(number.low >> shift, (number.high >> shift) + 1)}, []
        return {}, [(name, "", text)]

    def values(self, place):
        """The same of a place: every value anything puts there; a step only where it is not of a state just switched on"""
        if place in self.seen_values:
            return self.seen_values[place]
        if self.found is not None:
            # (one that another is a copy of: what is known of it so far, and whoever read it is told when that grows)
            if place not in self.found:
                self.found[place] = {}, {}
                self.waiting.append(place)
            self.readers[place].add(self.reader)
            return self.found[place][0], list(self.found[place][1].values())
        self.found, self.waiting, self.readers = {place: ({}, {})}, [place], defaultdict(set)
        while self.waiting:
            self.reader = one = self.waiting.pop()
            new, old = self.gathered(one), self.found[one]
            if [len(who) for who in new[0].values()] != [len(who) for who in old[0].values()] or len(new[1]) != len(old[1]):
                self.found[one] = new
                self.waiting += sorted(self.readers[one] - set(self.waiting), key=str)
        self.seen_values.update({one: (values, list(loose.values())) for one, (values, loose) in self.found.items()})
        self.found = None
        return self.seen_values[place]

    def gathered(self, place):
        """What the puts and the steps of a place give, by what is known of the others"""
        found, loose = defaultdict(dict), {}
        # (a byte of a variable of two: what is put in the variable, that byte of it)
        whole, part = (place[:3], place[3:]) if place[0] == "local" else (place, ())
        for name, base, text, node in self.puts[whole]:
            if name in self.unreached:
                continue
            if part:
                node = node and Expression("byte", part[0], [node], 0, 0)
            some, more = self.value(name, text, node)
            # (what a field gets is its own object's from there on, wherever it comes from)
            for value, who in some.items():
                found[value].update(dict.fromkeys(who if isinstance(who, list) and place[0] == "local" else [(name, base, text)]))
            for one in more:
                how = one[2].rpartition(BY)[2]
                if place[0] == "local":
                    loose.setdefault(one[:2] + (one[2].partition(BY)[0],), one)
                else:
                    loose.setdefault((name, base, text), (name, base, f"{text}{BY}{how}" if how != text else how))
        for name, text, base, inside in self.steps[whole]:
            if name in self.unreached:
                continue
            if part:
                loose[name, base, text] = name, base, text
            elif text in self.rules.get("STEPS", {}):
                self.asked.add(text)
            elif not self.switched(place, name, base, inside):
                loose[name, base, text] = name, base, text
        return {value: list(who) for value, who in sorted(found.items())}, loose


class Masks:
    def __init__(self, program, rules):
        self.program, self.rules = program, rules
        self.gone, self.left = Counter(), []

    def why(self, name, node, cases):
        """Why the mask of a place has to stay, or None"""
        program, body = self.program, self.program.bodies[name]
        text = f"{name}: {said(node)}"
        if text in self.rules.get("KEPT", {}):
            program.asked.add(text)
            return "a rule: " + self.rules["KEPT"][text]
        if text in self.rules.get("SEEN", {}):
            program.asked.add(text)
            return None
        spot = program.place(name, node)
        if spot and spot[0] in program.named["MARKED"] and not AFTER.fullmatch(spot[1]):
            program.asked.add(program.named["MARKED"][spot[0]])
            return "a rule: " + self.rules["MARKED"][program.named["MARKED"][spot[0]]]
        kind = body.kind(node)
        if not kind or kind[:2] != ("int", 8):
            return f"it is not a byte: {kind}"
        if cases is None:
            wrong = set(range(TOP, 0x100))
        else:
            if any(value is None for _, value in cases):
                return "a case with no number"
            own = {value & 0xFF for _, value in cases}
            if kind[2] and any(value >= TOP for value in own):
                return "a byte with a sign and a case with the top bit"
            low = {value & MASK for value in own}
            if len(low) < len(own):
                return "two cases only the mask makes one"
            if any(value + FAR >= TOP for value in own if value < TOP and value not in (0x7D, 0x7E, 0x7F)) and cases:
                far = max(value for value in own if value < TOP)
            else:
                far = None
            wrong = {value for value in range(0x100) if value & MASK in low and value not in own}
        place = program.place(name, node)
        if place is None:
            return "it is not a place"
        if name in program.unreached:
            return None
        if not program.puts[place[0]] and not program.steps[place[0]]:
            read = self.rules.get("DATA", {}).get(program.named["DATA"].get(place[0]))
            if read is None:
                return "anything, by the data"
            program.asked.add(program.named["DATA"][place[0]])
            return "a value of the data" if wrong & set(read[0]) else None
        values, loose = program.values(place[0])
        mine = program.kinds(name, place[1]) if place[1] else self.origins(name, node)
        own = program.own(name, node)
        for value in sorted(wrong & values.keys()):
            for who, base, how in values[value]:
                if not program.other(own, how) and not program.apart(who, base, mine, how.partition(BY)[0]):
                    return f"{value:#x}, by {how}"
        for who, base, how in loose:
            if not program.other(own, how) and not program.apart(who, base, mine, how.partition(BY)[0]):
                return f"anything, by {how}"
        if cases is not None and far is not None and self.stepped(place[0]):
            return f"a step from {far:#x}"
        return None

    def stepped(self, place, seen=frozenset()):
        """True if anything counts in the place, or in one it is a copy of"""
        program = self.program
        if place in seen:
            return False
        if program.steps[place]:
            return True
        return any(other and self.stepped(other[0], seen | {place}) for name, _, _, node in program.puts[place] if node is not None
                   for other in (program.place(name, node.parts[0] if node.kind == "byte" else node),))

    def origins(self, name, node):
        """The kinds of the object a variable is a copy of a field of: by the function's own object"""
        found = set()
        waiting, seen = [(name, bare(node))], set()
        while waiting:
            who, what = waiting.pop()
            place = self.program.place(who, what)
            if not place or (who, said(what)) in seen:
                continue
            seen.add((who, said(what)))
            if place[0][0] == "field":
                if place[1]:
                    found |= self.program.kinds(who, place[1])
                continue
            for other, _, _, value in self.program.puts[place[0]]:
                if value is not None:
                    waiting.append((other, bare(value)))
        # (a parameter is a copy in each of its callers; what 'name' itself is called with is what counts)
        for param in self.program.params[name]:
            kind = self.program.bodies[name].names.get(param)
            if kind == ("pointer", ("struct", "object")):
                return frozenset(self.program.kinds(name, param))
        return frozenset(found)

    def run(self):
        for name, spot, node, cases in self.program.sites:
            why = self.why(name, node, cases)
            what = "tables" if cases is None else "switches"
            if why is not None:
                self.left.append((name, said(node), what, why))
                continue
            if cases is None:
                spot.parts[1] = node
            else:
                spot.expressions[0] = node
                for inner, _ in cases:
                    inner.expressions[0] = masked(inner.expressions[0]) or inner.expressions[0]
            self.program.bodies[name].unit.changed = True
            self.gone[what] += 1


def tidy(texts, prototypes, parts, opened, rules, report=print):
    """The program's C and prototypes ({entry: text}), changed; see plainer.py"""
    headers = headers_of(parts, opened, prototypes, rules)
    types = Declared(headers, rules)
    for one, value in names_in(headers).items():
        types.macros.setdefault(one, (None, str(value)))
    units = {key: Unit(text) for key, text in texts.items()}
    for unit in units.values():
        types.add(unit.function)
    program = Program({unit.name: Body(unit, types) for unit in units.values()}, rules,
                      "\n".join([*parts.layouts(), *opened.structure.declarations()]))
    masks = Masks(program, rules)
    masks.run()
    report(f"masks:      {len(program.unreached)} functions nothing reaches; {masks.gone['switches']} switches and {masks.gone['tables']} tables by a state as it is; "
           f"{len(masks.left)} keep their mask")
    for name, text, what, why in masks.left:
        report(f"masks:        {name}: {text} ({what}): {why}")
    unasked = [text for kind in ("RUNS", "FRESH", "MARKED", "DATA", "OWN_NAME", "PUTS", "UNSEEN", "STEPS", "SEEN", "KEPT") for text in rules.get(kind, {}) if text not in program.asked]
    if unasked:
        raise SystemExit("masks: rules nothing asks for: " + "; ".join(unasked))
    return {key: units[key].text() if units[key].changed else text for key, text in texts.items()}, prototypes
