# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        wholes.py
Description: a number is put, added and compared whole, not by the halves a processor of 8 bits had it in
Version:     0.1.0
Created:     31-12-2026
Modified:    31-12-2026
Author:      Sebastian Toyos

The processor keeps a height, a speed or a place in two or three bytes and works on them one at a time. What is left of that:

  - bytes   "LOW_BYTE(object->floor_z) = height;" is "object->floor_z = height;" where the other byte is 0 whoever put it
            (masks.py's Program follows every byte of the memory), and "HIGH_BYTE(object->z_speed) = 4;" is
            "object->z_speed = PIXELS(4);". "LOW_BYTE(x) ^= one" of what fits in the byte is "x ^= one", always.
  - sums    a place and the fraction of a pixel beside it, "((uint16_t)object->y << 8) | object->y_fraction", are
            "PIXELS(object->y) + object->y_fraction", and "(uint8_t)(a - b) << 8" in a speed is "PIXELS(a - b)": the same
            in every bit that is kept. Which are kept is followed as casts.py does, and through the variables it is put in.
  - lets    a cast where a value is compared is the type of the variable a person would have it in: "if ((uint8_t)(mark -
            object->vitality) > 16)" is "uint8_t health_lost = mark - object->vitality; if (health_lost > 16)": the same for
            every value, for nothing between the two lines writes anywhere.
  - sides   "(int16_t)a->x < (int16_t)b->x", which of two is farther left, asked in so many places, is "is_left_of(a, b)".
  - written a sum the processor did in two halves, or a comparison it did without a sign, as one: "((uint16_t)z_speed >> 8) < 240"
            of a speed downwards is "z_speed < -PIXELS(16)". Each rule is worked out here both ways, for every value of what is in
            it where that is no more than 18 bits, for the ends of each and 20,000 more where it is.
  - questions of a high part  "(x >> 8) >= 1" is "x >= 256", and "(z_speed >> 8) >= -4" is "z_speed >= -PIXELS(4)": tried with each
            of the numbers x can be. A number compared with what it is for, "2 != x", is after it: "x != 2".
  - a mark in a byte       "object->animation = seconds - 0x50" goes round 0 to say "ANIMATION_RESTART + 48 + seconds".
  - a field put in itself  "object->flags = object->flags;" does nothing, and goes; "x = x + x;" is "x *= 2;".
  - comparisons that go round 0  "z > 128u" of a z with a sign is so for what is under 0 too: "z < 0 || z > 128" says it.
  - casts   what casts.py takes out, once more with what is known by then: the most of a byte that is switched on (masks.py's
            Program has every value put in it), that the high byte of a number is 0 whoever put it. A variable whose readings are
            all cut to a type is of that type, and so is one that is only given what is cut to it.

What only the game shows is a rule, with why, and is asked in the C this pass writes when the environment has CLAIMS=never
("if (!(it holds)) unreachable();", for check_same_c.py) or CLAIMS=watch ("WATCH_CLAIM(number, it holds);", for the plays).

The rules (plain_rules/wholes.py):
  ENTRIES, RUNS, FRESH, UNLISTED  masks.py's: who runs which objects
  HOLDS  {"function: LOW_BYTE(x) = y": why}: the other byte of x is 0 there
  KEPT   {"function: HIGH_BYTE(x) = y": why}: half is put, and stays
  SPEEDS the ends of the names of what counts 256ths of a pixel
  WRITTEN [(the function, as a pattern; what is written; what it is; {a variable in it: what was put in it})], and then
         what holds there and why, where it is the same only so
  LINES  {function: (its lines, what they are, why; what holds before them)}: check_same_c.py is what shows these the same
  HALVED {function: (a variable that is twice a number, only for a switch; the number; what holds there; why)}
  DROPS  {"function: (type)x": why}: a cast that says nothing, of what is no plain number (two pointers' distance)
  LETS   [("function: (type)what the cast is of", as a pattern; the variable's name)], the first that fits
A rule nothing asks for stops the pass.
"""
import copy
import itertools
import os
import random
import re
from collections import Counter

from . import c_text
from .c_text import Expression, Statement
from .casts import COMPARES, TURNED, Body, Relation, Value, casts_in, cut, dropped, headers_of, of_type, places_of, whole, without_parens
from .copies import bare, lines_of, number_of, said
from .leftovers import Unit
from .links import Declarations
from .literals import Declared
from .masks import FAR, HALVES, TOP, Masks, Program
from .units import names_in


def name(text):
    return Expression("name", text, [], 0, 0)


def number(value):
    return Expression("number", f"{value}u" if 0 <= value <= 9 else f"0x{value:X}u", [], 0, 0)


def call(title, *given):
    return Expression("call", None, [name(title), *given], 0, 0)


def binary(mark, one, other):
    return Expression("binary", mark, [one, other], 0, 0)


def expression(node):
    made = Statement("expression", 0)
    made.expressions = [node]
    return made


def half_of(node):
    """(the whole, which byte of it) of "LOW_BYTE(x)" and "HIGH_BYTE(x)", or None"""
    node = bare(node)
    if node.kind == "call" and node.parts[0].kind == "name" and node.parts[0].value in HALVES:
        return bare(node.parts[1]), HALVES[node.parts[0].value]
    return None


STILL = re.compile(r"[A-Z][A-Z0-9_]*|\w+_of|chain_\w+_link|is_\w+")


def still(node):
    """True if working out an expression writes nothing, and calls nothing but the runtime's names of places and links"""
    return all(part.kind != "assign" and not (part.kind in ("unary", "postfix") and part.value in ("++", "--"))
               and (part.kind != "call" or part.parts[0].kind == "name" and STILL.fullmatch(part.parts[0].value))
               for part in node.walk())


def read(text):
    """An expression, by its text"""
    function, = c_text.parse("void read(void)\n{\n\tread = " + text + ";\n}\n")
    return bare(function.body[0].expressions[0].parts[1])


def read_lines(text):
    """Statements, by their text"""
    function, = c_text.parse("void read(void)\n{\n" + text + "\n}\n")
    return function.body


CHANGES = {"+", "-", "*", "/", "<<", ">>", "&", "|", "^"}
ANSWERS = {"<": int.__lt__, ">": int.__gt__, "<=": int.__le__, ">=": int.__ge__, "==": int.__eq__, "!=": int.__ne__}


def number_or_less(value):
    """A number, or one under 0"""
    return Expression("number", str(value), [], 0, 0) if value >= 0 else Expression("unary", "-", [Expression("number", str(-value), [], 0, 0)], 0, 0)


def signed_number(node):
    """The value of a number, or of one with a "-" before it"""
    node = bare(node)
    if node.kind == "unary" and node.value == "-":
        inner = signed_number(node.parts[0])
        return None if inner is None else -inner
    return number_of(node)


def part_tests(mark, limit, by, known):
    """What "(x >> by) mark limit" asks of x: [(mark, number)], one or two; or None"""
    step = 1 << by
    if mark in (">=", "<"):
        return [(mark, limit * step)]
    if mark in (">", "<="):
        return [(">=" if mark == ">" else "<", (limit + 1) * step)]
    if known.low >= 0 and limit == 0:
        return [("<" if mark == "==" else ">=", step)]
    if known.low >= 0 and limit == known.high >> by:
        return [(">=" if mark == "==" else "<", limit * step)]
    if limit == 0:
        return [(">=", 0), ("<", step)] if mark == "==" else [("<", 0), (">=", step)]
    return None


def limit_of(value, of):
    """The number something is compared with: of a speed, as pixels"""
    if value and value % 256 == 0 and re.search(r"speed$", of):
        pixels = call("PIXELS", Expression("number", str(abs(value) // 256), [], 0, 0))
        return pixels if value > 0 else Expression("unary", "-", [pixels], 0, 0)
    return Expression("number", str(value) if value < 0x8000 else f"0x{value:X}", [], 0, 0)


class Worked:
    """An expression worked out as C does, for any value of the places in it"""
    TOP = 1 << 32

    def __init__(self, body):
        self.body, self.places, self.texts, self.nodes, self.numbers = body, {}, {}, [], {}

    def look(self, node):
        """Notes the places of an expression and their types"""
        self.run(node, None)

    def cut(self, value, kind):
        if kind is None or kind[0] != "int":
            raise NotSo(f"{self.body.unit.name}: a place of no type")
        _, bits, signed = kind
        value &= (1 << bits) - 1
        value -= (1 << bits) if signed and value >> bits - 1 else 0
        return value, signed or bits < 32

    def run(self, node, given):
        """(its value, whether it has a sign); 'given' None: only what there is in it"""
        while node.kind == "paren":
            node = node.parts[0]
        if node.kind == "number":
            value = int(node.value.rstrip("uUlL"), 0)
            return value, "u" not in node.value.lower() and value < self.TOP // 2
        if id(node) in self.numbers:
            return self.numbers[id(node)]
        if node.kind == "cast":
            value, _ = self.run(node.parts[0], given)
            return self.cut(value, self.body.types.kind(node.value))
        if node.kind == "call" and node.parts[0].value == "konami_divx":
            (one, _), (other, _) = (self.run(part, given) for part in node.parts[1:])
            return (one % self.TOP // (other % self.TOP) & 0xFFFF if other else 0), False
        if node.kind in ("name", "call"):
            title = node.value if node.kind == "name" else node.parts[0].value
            if title in self.body.types.macros and title not in self.body.names:
                found = self.body.expand(node)
                known = self.body.value(node)
                if known is not None and known.low == known.high:
                    self.nodes.append(node)
                    self.numbers[id(node)] = known.low, known.signed
                    return known.low, known.signed
                if found and node.kind == "call" and title in ("PIXELS",):
                    return self.run(found[0], given)
        if node.kind in ("name", "member", "index", "call"):
            text = self.texts.get(id(node))
            if text is None:
                text = said(node)
                self.nodes.append(node)
                self.texts[id(node)], self.places[text] = text, self.body.kind(node)
            return self.cut(0 if given is None else given[text], self.places[text])
        if node.kind == "unary" and node.value in ("++", "--"):
            value, _ = self.run(node.parts[0], given)
            return self.cut(value + (1 if node.value == "++" else -1), self.body.kind(node.parts[0]))
        if node.kind == "unary":
            value, signed = self.run(node.parts[0], given)
            if node.value == "!":
                return int(not value), True
            return self.wrapped({"-": -value, "~": ~value, "+": value}[node.value], signed)
        if node.kind == "ternary":
            asks, one, other = (self.run(part, given) for part in node.parts)
            signed = one[1] and other[1]
            return self.wrapped(one[0] if asks[0] else other[0], signed)
        if node.kind == "binary":
            (one, first), (other, second) = (self.run(part, given) for part in node.parts)
            mark = node.value
            if mark in ("&&", "||"):
                return int(bool(one) and bool(other) if mark == "&&" else bool(one) or bool(other)), True
            if mark in ("<<", ">>"):
                return self.wrapped(one << other if mark == "<<" else one >> other, first)
            signed = first and second
            if not signed:
                one, other = one % self.TOP, other % self.TOP
            if mark in ("<", ">", "<=", ">=", "==", "!="):
                return int({"<": one < other, ">": one > other, "<=": one <= other, ">=": one >= other, "==": one == other, "!=": one != other}[mark]), True
            if mark in ("/", "%"):
                quotient = abs(one) // (abs(other) or 1) * (1 if (one < 0) == (other < 0) else -1)
                return self.wrapped(quotient if mark == "/" else one - quotient * other, signed)
            return self.wrapped({"+": one + other, "-": one - other, "*": one * other, "&": one & other, "|": one | other, "^": one ^ other}[mark], signed)
        raise NotSo(f"{self.body.unit.name}: not worked out: {said(node)}")

    def wrapped(self, value, signed):
        value %= self.TOP
        return value - self.TOP if signed and value >= self.TOP // 2 else value, signed

    def values(self):
        """What to try: every value of all the places, or the ends and many more"""
        places = sorted(self.places.items())
        bits = [kind[1] for _, kind in places]
        if sum(bits) <= 18:
            for each in itertools.product(*(range(1 << one) for one in bits)):
                yield {text: value for (text, _), value in zip(places, each)}
            return
        ends = [sorted({value % (1 << one) for edge in (0, 1 << one - 1, 0x80, 0x100, 0xFF00) for value in (edge - 2, edge - 1, edge, edge + 1, edge + 2)}) for one in bits]
        some = random.Random(31)
        for each in itertools.islice(itertools.product(*ends), 20000):
            yield {text: value for (text, _), value in zip(places, each)}
        for _ in range(20000):
            yield {text: some.getrandbits(one) for (text, _), one in zip(places, bits)}


class Whole(Body):
    """casts.py's Body, which follows a value through the variables it is put in too"""

    def __init__(self, unit, types, ranges):
        self.told, self.took, self.following = ranges, set(), set()
        super().__init__(unit, types)

    def worked(self, node):
        if node.kind in ("name", "member") and self.told:
            found = self.told.get(said(node))
            if found:
                self.took.add(said(node))
                return Value(True, *found[:2])
        return super().worked(node)

    def step(self, node, place, relation, way, read):
        done = super().step(node, place, relation, way, read)
        if done is False and node.kind == "assign" and place == 1 and node.value == "=" and not way:
            target = bare(node.parts[0])
            return target.kind == "name" and self.through(target.value, relation)
        return done

    def ended(self, statement, relation):
        if super().ended(statement, relation):
            return True
        if statement[0].kind != "declare":
            return False
        return self.through([one for one in statement[0].names if one[2] is not None][statement[1]][0], relation)

    def through(self, variable, relation):
        """True if whatever reads a variable does the same with the one value in it as with the other"""
        kind = self.names.get(variable)
        if variable in self.following or not kind or kind[0] != "int" or kind[1] > 32:
            return False
        self.following.add(variable)
        inner = Relation(min(relation.bits, kind[1]), False, cut(relation.old, kind)[0], cut(relation.new, kind)[0])
        try:
            return all(self.reads(statement, at, way, inner) for statement, top, at in self.tops()
                       for node, way in places_of(top) if node.kind == "name" and node.value == variable)
        finally:
            self.following.discard(variable)

    def reads(self, statement, at, way, relation):
        outer = without_parens(way)
        parent, part = outer[-1] if outer else (None, 0)
        if parent is not None and part == 0 and (parent.kind == "assign" or parent.kind in ("unary", "postfix") and parent.value in ("++", "--", "&")):
            if parent.value == "&" or len(outer) > 1 or statement.kind != "expression":
                return False
            if parent.kind != "assign" or parent.value == "=":
                return True
            into = self.binary(parent.value[:-1], 0, relation, parent.parts[1], None)
            return into is True or into is not False and into.bits >= relation.bits
        return self.same((statement, at), way, relation)


class NotSo(Exception):
    """What a rule says is not what the program has"""


class Wholes:
    def __init__(self, program, rules, asks):
        self.program, self.rules, self.asks = program, rules, asks
        self.asked, self.count, self.left, self.claims, self.tried, self.wrong = set(), Counter(), [], [], 0, []

    # ---- the bytes ----

    def other_byte(self, who, whole, byte):
        """Why the other byte of a number may be anything but 0, or None"""
        program = self.program
        place = program.place(who, whole)
        if not place or place[0][0] != "field" or place[0][3] != 2:
            return "it is no field of two bytes"
        spot = ("field", place[0][1], place[0][2] + 1 - byte, 1)
        values, loose = program.values(spot)
        mine = program.kinds(who, place[1]) if place[1] else frozenset()
        for value in sorted(values.keys() - {0}):
            for by, base, how in values[value]:
                if not program.apart(by, base, mine, how.partition("; by ")[0]):
                    return f"{value:#x}, by {how}"
        for by, base, how in loose:
            if not program.apart(by, base, mine, how.partition("; by ")[0]):
                return f"anything, by {how}"
        return None

    def put(self, unit, body, statement):
        """The lines for "LOW_BYTE(x) = y;", or None"""
        top = statement.expressions[0]
        half = half_of(top.parts[0]) if top.kind == "assign" or top.kind in ("unary", "postfix") and top.value in ("++", "--") else None
        if half is None:
            return None
        (whole, byte), text = half, f"{unit.name}: {said(top)}"
        if text in self.rules.get("KEPT", {}):
            self.asked.add(text)
            self.left.append((text, "a rule: " + self.rules["KEPT"][text]))
            return None
        if top.kind != "assign":
            if byte or top.value != "++" or text not in self.rules.get("HOLDS", {}):
                self.left.append((text, "it goes round in its byte"))
                return None
            self.asked.add(text)
            lines = [*self.claim(unit.name, text, binary("!=", call("LOW_BYTE", copy.deepcopy(whole)), number(0xFF))), statement]
            if not self.asks:
                top.parts[0] = whole
                self.count["halves put whole"] += 1
            return lines
        known = body.value(top.parts[1])
        if byte == 0 and top.value in ("^=", "|=") and known is not None and 0 <= known.low and known.high <= 0xFF:
            top.parts[0] = whole
            self.count["bytes put in the whole"] += 1
            return [statement]
        if top.value != "=":
            self.left.append((text, "half is changed"))
            return None
        why = self.other_byte(unit.name, whole, byte)
        lines = [statement]
        if why is not None:
            if text not in self.rules.get("HOLDS", {}):
                self.left.append((text, why))
                return None
            self.asked.add(text)
        elif text in self.rules.get("HOLDS", {}):
            raise NotSo(f"a rule for what the program shows: {text}")
        lines[:0] = self.claim(unit.name, text, binary("==", call("LOW_BYTE" if byte else "HIGH_BYTE", copy.deepcopy(whole)), number(0)))
        if self.asks:
            return lines
        value = bare(top.parts[1])
        while value.kind == "cast" and value.value in ("uint8_t", "int8_t"):
            value = bare(value.parts[0])
        known = body.value(value)
        if byte:
            value = self.high(body, whole, value)
        elif known is None or known.low < 0 or known.high > 0xFF:
            value = Expression("cast", "uint8_t", [value], 0, 0)
        top.parts = [whole, value]
        self.count["halves put whole"] += 1
        return lines

    def speed(self, node):
        return bool(re.search(self.rules["SPEEDS"], said(node)))

    def high(self, body, whole, value):
        """A number's high byte as the number"""
        plain, kind = number_of(value), body.kind(whole)
        if not self.speed(whole):
            return number(plain << 8) if plain is not None else binary("<<", value, number(8))
        if plain is None:
            return call("PIXELS", value)
        if kind[2] and plain >= 0x80:
            return Expression("unary", "-", [call("PIXELS", number(0x100 - plain))], 0, 0)
        return call("PIXELS", number(plain))

    def claim(self, who, text, condition):
        """The question whether something holds, where the C is written to ask"""
        self.claims.append((who, text))
        if self.asks == "watch":
            return [expression(call("WATCH_CLAIM", number(len(self.claims) - 1), condition))]
        if self.asks != "never":
            return []
        made = Statement("if", 0)
        made.expressions = [Expression("unary", "!", [Expression("paren", None, [condition], 0, 0)], 0, 0)]
        made.body = [expression(call("unreachable"))]
        return [made]

    # ---- the sums ----

    def summed(self, body, node):
        """What "(x << 8) | x_fraction" and "(uint8_t)(a - b) << 8" are as sums, and how many of their bits are the same; or None"""
        if node.kind == "binary" and node.value == "|":
            high, low = map(bare, node.parts)
            if high.kind != "binary" or high.value != "<<" or number_of(high.parts[1]) != 8 or low.kind != "member":
                return None
            place, bits = bare(high.parts[0]), 32
            if place.kind == "binary" and place.value == "&" and number_of(place.parts[1]) == 0xFF:
                place, bits = bare(place.parts[0]), 16
            while place.kind == "cast" and place.value in ("uint16_t", "int16_t"):
                place, bits = bare(place.parts[0]), min(bits, 24)
            if place.kind != "member" or said(low) not in (said(place) + "_fraction", re.sub("->position$", "->fraction", said(place))):
                return None
            return binary("+", call("PIXELS", place), low), bits
        if node.kind == "binary" and node.value == "<<" and number_of(node.parts[1]) == 8:
            inner = bare(node.parts[0])
            return call("PIXELS", bare(inner.parts[0]) if inner.kind == "cast" and inner.value == "uint8_t" else inner), 16
        return None

    def sums(self, body):
        """The places and the speeds of a function, whole"""
        again = True
        while again:
            again = False
            for statement, top, at in list(body.tops()):
                for node, way in places_of(top):
                    found = self.summed(body, node)
                    if found is None:
                        continue
                    new, bits = found
                    if bits == 16 and node.value == "<<":
                        # (only of a speed is it a number of pixels, or beside others)
                        outer = without_parens(way)
                        beside = False
                        while outer and outer[-1][0].kind == "binary" and outer[-1][0].value in ("+", "-"):
                            beside |= "PIXELS(" in said(outer[-1][0])
                            outer = without_parens(outer[:-1])
                        if not beside and not (outer and outer[-1][0].kind == "assign" and outer[-1][1] == 1 and self.speed(outer[-1][0].parts[0])):
                            continue
                    old = body.value(node)
                    into = body.value(new)
                    if old is None or into is None or not (bits == 32 and old.low == into.low and old.high == into.high and old.signed == into.signed) \
                            and not body.same((statement, at), way, Relation(bits, False, old, into)):
                        self.left.append((f"{body.unit.name}: {said(node)}", "the bits past it are used"))
                        continue
                    body.put((statement, at), way, new)
                    body.settle()
                    self.count["sums of a place and its fraction" if node.value == "|" else "speeds of whole pixels"] += 1
                    again = True
                    break
                if again:
                    break

    def parts_compared(self, body):
        """A question of a number's high part, "(x >> 8) >= 1", asked of the number: "x >= 256"; and what is compared with a
        number before it: "2 != x" is "x != 2" """
        for statement, top, at in list(body.tops()):
            for node, way in list(places_of(top)):
                if node.kind != "binary" or node.value not in COMPARES:
                    continue
                if bare(node.parts[0]).kind == "number" and bare(node.parts[1]).kind != "number":
                    node.value, node.parts = TURNED[node.value], [node.parts[1], node.parts[0]]
                    body.unit.changed = True
                    body.settle()
                    self.count["numbers compared with what they are for"] += 1
                left, right = bare(node.parts[0]), signed_number(node.parts[1])
                if left.kind != "binary" or left.value != ">>" or right is None or not number_of(left.parts[1]) or not still(left.parts[0]):
                    continue
                asked, by, kind, known = bare(left.parts[0]), number_of(left.parts[1]), body.kind(bare(left.parts[0])), body.value(left.parts[0])
                if asked.kind not in ("name", "member") or not kind or kind[:2] != ("int", 16) or known is None \
                        or known.low < 0 and "u" in said(node.parts[1]) and node.value not in ("==", "!="):
                    continue
                tests = part_tests(node.value, right, by, known)
                if tests is None:
                    continue
                every = range(known.low, known.high + 1)
                if any(ANSWERS[node.value](one >> by, right) != (any if len(tests) == 2 and node.value == "!=" else all)(
                        ANSWERS[mark](one, limit) for mark, limit in tests) for one in every):
                    raise SystemExit(f"wholes: {body.unit.name}: {said(node)} is not what is asked of the whole")
                made = [binary(mark, copy.deepcopy(asked), limit_of(limit, said(asked))) for mark, limit in tests]
                node.value, node.parts = made[0].value, made[0].parts
                if len(made) == 2:
                    node.value, node.parts = "||" if ">=" in (made[1].value,) and made[0].value == "<" else "&&", made
                    if way and way[-1][0].kind == "binary" and way[-1][0].value != node.value:
                        node.kind, node.value, node.parts = "paren", None, [binary(node.value, *node.parts)]
                body.unit.changed = True
                body.settle()
                self.count["questions of a high part asked of the whole"] += 1

    def added_to_itself(self, body):
        """"x + x" as "x * 2", and "x = x >> 1" as "x >>= 1" """
        def terms(node):
            return [*terms(node.parts[0]), node.parts[1]] if node.kind == "binary" and node.value == "+" else [node]
        for statement, top, at in list(body.tops()):
            for node, way in list(places_of(top)):
                if node.kind != "binary" or node.value != "+" or way and way[-1][0].kind == "binary" and way[-1][0].value == "+" and way[-1][1] == 0:
                    continue
                each = terms(node)
                many = Counter(said(one) for one in each if one.kind in ("name", "member") and still(one))
                if not many or max(many.values()) < 2:
                    continue
                made, seen = None, set()
                for one in each:
                    text = said(one)
                    if text in seen:
                        continue
                    if many[text] > 1:
                        seen.add(text)
                        one = binary("*", one, Expression("number", str(many[text]), [], 0, 0))
                    made = one if made is None else binary("+", made, one)
                node.value, node.parts = made.value, made.parts
                body.unit.changed = True
                body.settle()
                self.count["numbers added to themselves"] += 1
            if top.kind != "assign" or top.value != "=" or top.parts[0].kind not in ("name", "member") or not still(top.parts[0]):
                continue
            value = bare(top.parts[1])
            if value.kind == "binary" and value.value in CHANGES and said(value.parts[0]) == said(top.parts[0]):
                top.value, top.parts = value.value + "=", [top.parts[0], value.parts[1]]
                body.unit.changed = True
                body.settle()
                self.count["changed in place"] += 1

    def marked(self, body):
        """"animation = seconds - 0x50" goes round 0 to say a number with its mark: "ANIMATION_RESTART + 48 + seconds" (the rules'
        TOP_MARKS: a field's or a parameter's name, the mark, and its value)"""
        for field, (mark, value) in self.rules.get("TOP_MARKS", {}).items():
            for statement, top, at in list(body.tops()):
                for node, way in list(places_of(top)):
                    if node.kind != "binary" or node.value != "-" or bare(node.parts[1]).kind != "number" or not way:
                        continue
                    into, place = way[-1]
                    if into.kind == "assign" and into.value == "=" and place == 1:
                        given = into.parts[0].value if into.parts[0].kind == "member" else None
                    elif into.kind == "call" and place and into.parts[0].kind == "name":
                        given = (body.types.params.get(into.parts[0].value, []) + [None] * place)[place - 1]
                    else:
                        continue
                    more = 0x100 - number_of(node.parts[1])
                    if given != field or not value < more < 0x100:
                        continue
                    made = binary("+", binary("+", name(mark), number(more - value)), node.parts[0])
                    if not body.same((statement, at), way, Relation(8, False, body.worked(node), body.worked(made))):
                        self.count[f"{field} with its mark that somebody asks whole, left"] += 1
                        continue
                    node.value, node.parts = made.value, made.parts
                    body.unit.changed = True
                    body.settle()
                    self.count[f"{field}s with their mark"] += 1

    def stored_back(self, unit, body):
        """A variable or a field put in itself, "object->flags = object->flags;", gone: nothing changes"""
        for statement in list(unit.statements()):
            if statement.kind != "expression" or statement.expressions[0].kind != "assign" or statement.expressions[0].value != "=":
                continue
            into, value = map(bare, statement.expressions[0].parts)
            if into.kind in ("name", "member") and still(into) and said(into) == said(value):
                put_for(unit.function.body, statement, [])
                self.unlooked(unit, {node.value for node in into.walk() if node.kind == "name"})
                unit.changed = True
                body.settle()
                self.count["put in themselves"] += 1

    @staticmethod
    def unlooked(unit, variables):
        """Of the variables, those nothing reads now: what is called for them is a line of its own, and they go"""
        for variable in variables:
            lines = [one for one in unit.statements() if one.kind == "expression" and one.expressions[0].kind == "assign"
                     and one.expressions[0].value == "=" and said(one.expressions[0].parts[0]) == variable]
            uses = sum(node.kind == "name" and node.value == variable for one in unit.statements() if one.kind != "declare"
                       for top in one.expressions for node in top.walk())
            home = next((one for one in unit.statements() if one.kind == "declare" and any(title == variable for title, _, _ in one.names)), None)
            if home is None or uses != len(lines) or not all(bare(one.expressions[0].parts[1]).kind == "call" for one in lines):
                continue
            for one in lines:
                one.expressions = [one.expressions[0].parts[1]]
            home.names = [each for each in home.names if each[0] != variable]
            home.expressions = [value for *_, value in home.names if value is not None]
            if not home.names:
                put_for(unit.function.body, home, [])

    def rounds(self, body):
        """A number with a sign compared as if it had none, "z > 128u", where one under 0 is over all of them: "z < 0 || z > 128",
        and "z < 64u" is "z >= 0 && z < 64" """
        for statement, top, at in list(body.tops()):
            for node, way in list(places_of(top)):
                if node.kind != "binary" or node.value not in ("<", "<=", ">", ">="):
                    continue
                left, right = bare(node.parts[0]), bare(node.parts[1])
                kind, limit = body.kind(left), number_of(right)
                if not limit or right.kind != "number" or "u" not in right.value.lower() or not kind or kind[0] != "int" or not kind[2] \
                        or left.kind not in ("name", "member") or limit > 0x7FFF:
                    continue
                known = body.value(left)
                if known is not None and known.low >= 0:
                    continue
                over = node.value in (">", ">=")
                sign = binary("<" if over else ">=", copy.deepcopy(left), Expression("number", "0", [], 0, 0))
                test = binary(node.value, copy.deepcopy(left), Expression("number", right.value.rstrip("uU"), [], 0, 0))
                node.value, node.parts = "||" if over else "&&", [sign, test]
                if way and way[-1][0].kind == "binary" and way[-1][0].value != node.value:
                    node.kind, node.value, node.parts = "paren", None, [binary(node.value, *node.parts)]
                body.unit.changed = True
                body.settle()
                self.count["comparisons that went round 0"] += 1

    def scaled(self, body):
        """A number so many times itself, or a part of it, that the processor has by a shift: "x * 8", "x / 2"; not a bit moved
        along (the rules' BITS), nor the digits or the fields a number has apart"""
        again = True
        while again:
            again = False
            for statement, top, at in list(body.tops()):
                for node, way in places_of(top):
                    new = self.times(body, node, without_parens(way))
                    if new is None:
                        continue
                    old, into = body.value(node), body.value(new)
                    if old is None or into is None or not body.same((statement, at), way, Relation(32, True, old, into)):
                        self.left.append((f"{body.unit.name}: {said(node)}", "a shift that is no product of the same type"))
                        continue
                    body.put((statement, at), way, new)
                    body.settle()
                    self.count["heights of a floor's cell" if new.kind == "call" else "shifts that are a product or a part"] += 1
                    again = True
                    break
                if again:
                    break

    def times(self, body, node, way):
        """What a shift is as a product or a part, or None"""
        if node.kind != "binary" or node.value not in ("<<", ">>") or not number_of(node.parts[1]) or number_of(node.parts[1]) > 7:
            return None
        left, by = bare(node.parts[0]), 1 << number_of(node.parts[1])
        outer, part = way[-1] if way else (None, 0)
        if outer is not None and (outer.kind == "binary" and outer.value in ("&", "|", "^", "<<", ">>") or outer.kind == "assign" and (
                part == 0 or outer.value in ("|=", "&=", "^=") or re.search(self.rules["BITS"], said(outer.parts[0])))):
            return None
        mask = number_of(left.parts[1]) if left.kind == "binary" and left.value == "&" else None
        if mask == 0xF and by == 8 and node.value == "<<":
            return call("FLOOR_HEIGHT", bare(left.parts[0]))
        if re.search(self.rules["BITS"], said(left)) or mask is not None and (node.value == ">>" or not mask & mask - 1):
            return None
        if node.value == "<<":
            return binary("*", copy.deepcopy(node.parts[0]), Expression("number", str(by), [], 0, 0))
        known = body.value(left)
        if by > 8 or known is None or known.low < 0:
            return None
        return binary("/", copy.deepcopy(node.parts[0]), Expression("number", str(by), [], 0, 0))

    # ---- what is written another way ----

    def written(self, unit, body):
        """The rules of WRITTEN, each shown to say the same"""
        for at, (where, old, new, known, *holds) in enumerate(self.rules.get("WRITTEN", ())):
            if not re.fullmatch(where, unit.name):
                continue
            again, old = True, said(read(old))
            while again:
                again = False
                for statement, top, place in list(body.tops()):
                    for node, way in places_of(top):
                        if said(node) != old:
                            continue
                        made = read(new)
                        self.asked.add(("WRITTEN", at))
                        try:
                            self.known(unit, known, statement)
                            self.shown(body, node, made, known, holds and read(holds[0]), statement, place, way)
                        except NotSo as error:
                            self.wrong.append(str(error))
                            continue
                        body.put((statement, place), way, made)
                        self.unread(unit, set(known) & set(body.names))
                        body.settle()
                        self.asked.add(("WRITTEN", at))
                        self.count["written another way"] += 1
                        again = True
                        break
                    if again:
                        break

    def questions(self, unit, body):
        """What the rules of WRITTEN have asked, each before the line it is of"""
        waiting = []
        if unit.name in self.rules.get("HALVED", {}):
            variable, _, asked, _ = self.rules["HALVED"][unit.name]
            waiting += [(one, self.claim(unit.name, f"{unit.name}: twice in {variable}: {asked}", read(asked))) for one in unit.statements()
                        if one.kind == "expression" and one.expressions[0].kind == "assign" and said(one.expressions[0].parts[0]) == variable]
        for old, _, _, *holds in self.rules.get("LINES", {}).get(unit.name, ()):
            if holds:
                statements, at, _ = self.stretch(unit, read_lines(old))
                waiting.append((statements[at], self.claim(unit.name, f"{unit.name}: {' '.join(old.split())}: {holds[0]}", read(holds[0]))))
        for at, (where, old, _, _, *holds) in enumerate(self.rules.get("WRITTEN", ())):
            if not holds or not re.fullmatch(where, unit.name):
                continue
            old = said(read(old))
            for statement in unit.statements():
                if any(said(node) == old for top in statement.expressions for node in top.walk()):
                    if statement.kind in ("while", "do", "for"):
                        raise NotSo(f"{unit.name}: a question in a loop's own line: {old}")
                    waiting.append((statement, self.claim(unit.name, f"{unit.name}: {old}: {holds[0]}", read(holds[0]))))
                    self.asked.add(("WRITTEN", at))
        # (and what the program shows of the places a cast is of: the casts that go for it go by no rule)
        self.ranges(unit, body)
        for statement in list(unit.statements()):
            tops = statement.expressions + [value for _, _, value in statement.names if value is not None and value not in statement.expressions]
            places = {said(one): one for top in tops for node in top.walk() if node.kind == "cast"
                      for one in node.parts[0].walk() if one.kind in ("name", "member") and said(one) in body.told}
            if places and (statement.kind in ("while", "do", "for", "declare") or any(node.kind in ("assign", "postfix") and said(node.parts[0]) in places
                                                                                     for top in tops for node in top.walk() if top.kind != "assign" or node is not top)):
                self.count["ranges in a loop's own line, not asked"] += len(places)
                continue
            for text, one in places.items():
                low, high = body.told[text][:2]
                asked = binary("&&", binary(">=", copy.deepcopy(one), number_or_less(low)), binary("<=", copy.deepcopy(one), number_or_less(high)))
                waiting.append((statement, self.claim(unit.name, f"{unit.name}: {text} is {low} to {high}, as the program shows", asked)))
        for statement, lines in waiting:
            put_for(unit.function.body, statement, [*lines, statement])
            unit.changed = True

    def stretch(self, unit, old):
        """Where the lines of a rule are: (the statements they are among, the first's place, the statement those are in)"""
        lines = lines_of(old, 0)

        def visit(statements, outer):
            for at, one in enumerate(statements):
                if lines_of(statements[at:at + len(old)], 0) == lines:
                    yield statements, at, outer
                yield from visit(one.body, one)
                yield from visit(one.other, one)
        found = list(visit(unit.function.body, None))
        if len(found) != 1:
            raise SystemExit(f"wholes: {unit.name}: {len(found)} times the lines of a rule: {' '.join(lines)[:200]}")
        return found[0]

    def lines(self, unit, body):
        """The rules of LINES: some lines of a function as others"""
        for old, new, *_ in self.rules["LINES"][unit.name]:
            old, new = read_lines(old), read_lines(new)
            statements, at, outer = self.stretch(unit, old)
            before = {node.value for one in old for inner in one.walk() for top in inner.expressions for node in top.walk() if node.kind == "name"}
            statements[at:at + len(old)] = new
            if outer is not None and outer.kind != "block":
                braced(outer, statements)
            self.unread(unit, sorted(before & set(body.names) - {param[2] for param in unit.function.params}))
            self.count["lines written another way"] += len(lines_of(old, 0))
            unit.changed = True
            body.settle()
        self.asked.add(("LINES", unit.name))

    def unread(self, unit, variables):
        """The variables of a rule that nothing reads now, gone"""
        for variable in variables:
            puts = [statement for statement in unit.statements() if statement.kind == "expression" and statement.expressions[0].kind == "assign"
                    and said(statement.expressions[0].parts[0]) == variable]
            reads = sum(node.kind == "name" and node.value == variable for statement in unit.statements()
                        for top in statement.expressions for node in top.walk())
            if reads == len(puts):
                for one in puts:
                    put_for(unit.function.body, one, [])
                for one in list(unit.statements()):
                    if one.kind == "declare" and any(title == variable for title, _, _ in one.names):
                        one.names = [each for each in one.names if each[0] != variable]
                        one.expressions = [value for _, _, value in one.names if value is not None]
                        if not one.names:
                            put_for(unit.function.body, one, [])

    def known(self, unit, known, statement):
        """Stops if a variable of a rule is not put as the rule has it: nowhere else, or in the line before"""
        def before(statements):
            for at, one in enumerate(statements):
                if one is statement:
                    return statements[at - 1] if at else None
                for inner in (one.body, one.other):
                    found = before(inner)
                    if found is not None:
                        return found
            return None
        last = before(unit.function.body)
        for variable, value in known.items():
            puts = [said(node.parts[1]) for statement in unit.statements() for top in statement.expressions for node in top.walk()
                    if node.kind == "assign" and said(node.parts[0]) == variable]
            if puts != [value] and not (last is not None and last.kind == "expression" and said(last.expressions[0]) == f"{variable} = {value}"):
                raise NotSo(f"{unit.name}: {variable} is not only {value}: {puts}")

    def shown(self, body, old, new, known, asked, statement, at, way):
        """Stops if the two do not say the same where they are"""
        def filled(node):
            if said(node) in known:
                _, bits, signed = body.kind(node)
                return Expression("cast", f"{'' if signed else 'u'}int{bits}_t", [read(known[said(node)])], 0, 0)
            made = Expression(node.kind, node.value, [filled(part) for part in node.parts], 0, 0)
            return made
        worked, before, after = Worked(body), filled(old), filled(new)
        for one in (before, after, asked):
            if one:
                worked.look(one)
        outer = without_parens(way)
        truth = all(one.kind == "binary" and one.value in ("&&", "||") or one.kind == "unary" and one.value == "!" or one.kind == "ternary" and part == 0
                    for one, part in outer[-1:]) and (outer or statement.kind in ("if", "while", "do"))
        bits, tried = 32, 0
        for given in worked.values():
            if asked and not worked.run(asked, given)[0]:
                continue
            tried += 1
            (one, *signs), (other, sign) = worked.run(before, given), worked.run(after, given)
            if truth and bool(one) == bool(other):
                continue
            while bits and (one ^ other) & ((1 << bits) - 1):
                bits -= 1
            if not bits or truth:
                raise NotSo(f"{body.unit.name}: {said(old)} is not {said(new)}: {given}")
        self.tried += tried
        if not tried:
            raise NotSo(f"{body.unit.name}: {said(old)}: nothing was tried")
        was, now = body.value(old) or whole(signs[0]), body.value(new) or whole(sign)
        if not truth and (bits < 32 or was.signed != now.signed) and not body.same((statement, at), way, Relation(bits, bits == 32, was, now)):
            raise NotSo(f"{body.unit.name}: {said(old)} is {said(new)} only in its low {bits} bits, and more are used")

    def drops(self, unit, body):
        """The casts of DROPS, which are of no number the types tell of"""
        for text in self.rules.get("DROPS", {}):
            if text.partition(": ")[0] != unit.name:
                continue
            for statement, top, at in list(body.tops()):
                for node, way in places_of(top):
                    if node.kind == "cast" and f"{unit.name}: {said(node)}" == text:
                        body.put((statement, at), way, node.parts[0])
                        self.asked.add(text)
                        self.count[node.value] += 1

    # ---- what a place can be ----

    def ranges(self, unit, body):
        """What the program shows of the places a cast is of"""
        for statement, top, _ in list(body.tops()):
            for node in top.walk():
                if node.kind != "cast" or node.value not in ("int8_t", "uint8_t", "uint16_t", "int16_t"):
                    continue
                for inner in node.parts[0].walk():
                    if inner.kind in ("name", "member") and said(inner) not in body.told:
                        found = self.most(unit.name, body, inner)
                        if found is not None:
                            body.told[said(inner)] = *found, "shown"
        body.values = {}

    def most(self, who, body, node):
        """The least and the most a place can be, as every put of the program has it, or None"""
        program, kind = self.program, body.kind(node)
        place = program.place(who, node)
        if not place or not kind or kind[0] != "int":
            return None
        if kind[1] == 16:
            return (0, 0xFF) if place[0][0] == "field" and place[0][3] == 2 and self.other_byte(who, node, 0) is None else None
        if kind[1] != 8 or not program.puts[place[0]]:
            return None
        values, loose = program.held(who, node, place, place[0])
        if loose or not values:
            return None
        # (a count of a state just switched on goes one further than a case has)
        stepped = Masks(program, {}).stepped(place[0])
        most = max(values) + (FAR if stepped else 0)
        return (0 if stepped else min(values), most) if most < TOP else None

    # ---- the types ----

    def types(self, unit, body):
        """A variable that is only ever given what a cast to a narrower type gives is of that type"""
        params = {param[2] for param in unit.function.params}
        for variable, kind in list(body.names.items()):
            if variable in params or not kind or kind[0] != "int":
                continue
            puts, casts, plain = [], set(), True
            for statement, top, at in body.tops():
                for node, way in places_of(top):
                    if node.kind == "assign" and said(node.parts[0]) == variable:
                        inner = bare(node.parts[1])
                        plain &= node.value == "=" and not way and statement.kind == "expression"
                        if inner.kind == "cast":
                            casts.add(inner.value)
                            puts.append(((statement, at), [(node, 1)], inner))
                        elif number_of(inner) != 0:
                            plain = False
                    elif node.kind in ("unary", "postfix") and node.value in ("++", "--", "&") and said(node.parts[0]) == variable:
                        plain = False
            if not plain or len(casts) != 1 or not puts or body.types.kind(*casts)[1] >= kind[1]:
                continue
            title, = casts
            old, new = cut(of_type(body.types.kind(title)), kind)[0], of_type(body.types.kind(title))
            relation = Relation(kind[1], False, old, new)
            if not all(body.reads(statement, at, way, relation) for statement, top, at in list(body.tops())
                       for node, way in places_of(top) if node.kind == "name" and node.value == variable):
                continue
            for statement, way, inner in puts:
                body.put(statement, way, inner.parts[0])
            self.type(unit, variable, title)
            body.settle()
            self.count["variables of the type they are cut to"] += 1

    def cut_reads(self, unit, body):
        """A variable with no sign that is read with one, wherever that says anything, has it"""
        params = {param[2] for param in unit.function.params}
        for variable, kind in list(body.names.items()):
            if variable in params or not kind or kind[0] != "int" or kind[1] > 16 or kind[2]:
                continue
            title, casts, plain = f"int{kind[1]}_t", [], True
            relation = Relation(kind[1], False, of_type(kind), of_type(("int", kind[1], True)))
            for statement, top, at in list(body.tops()):
                for node, way in places_of(top):
                    if node.kind in ("assign", "unary", "postfix") and said(node.parts[0]) == variable and (node.kind == "assign" or node.value in ("++", "--", "&")):
                        plain &= node.kind == "assign" and node.value == "=" and not way
                    if node.kind != "name" or node.value != variable or way and way[-1][0].kind == "assign" and way[-1][1] == 0:
                        continue
                    outer = [one for one in way if one[0].kind != "paren"]
                    if outer and outer[-1][0].kind == "cast" and outer[-1][0].value == title:
                        casts.append(((statement, at), way[:next(place for place, one in enumerate(way) if one[0] is outer[-1][0])], node))
                    else:
                        plain = plain and body.reads(statement, at, way, relation)
            if not plain or not casts:
                continue
            for place, way, node in casts:
                body.put(place, way, node)
            self.type(unit, variable, title)
            body.settle()
            self.count["variables with the sign they are read with"] += 1

    @staticmethod
    def type(unit, variable, title):
        for one in list(unit.statements()):
            if one.kind == "declare" and any(each[0] == variable for each in one.names):
                if len(one.names) > 1:
                    apart = copy.copy(one)
                    apart.names = [each for each in one.names if each[0] == variable]
                    one.names = [each for each in one.names if each[0] != variable]
                    one.expressions = [value for _, _, value in one.names if value is not None]
                    apart.expressions = [value for _, _, value in apart.names if value is not None]
                    put_for(unit.function.body, one, [apart, one])
                    one = apart
                one.type = title

    # ---- a number doubled ----

    def halved(self, unit, body):
        """A switch on twice a number is on the number"""
        rule = self.rules.get("HALVED", {}).get(unit.name)
        if not rule:
            return
        variable, what, asked, _ = rule
        puts = [statement for statement in unit.statements() if statement.kind == "expression" and statement.expressions[0].kind == "assign"
                and said(statement.expressions[0].parts[0]) == variable]
        reads = [(statement, node) for statement in unit.statements() for top in statement.expressions for node in top.walk()
                 if node.kind == "name" and node.value == variable and statement not in puts]
        doubled, kind = bare(puts[0].expressions[0].parts[1]) if len(puts) == 1 else None, body.names[variable]
        if doubled is None or len(reads) != 1 or reads[0][0].kind != "switch" or said(bare(reads[0][0].expressions[0])) != variable:
            raise NotSo(f"{unit.name}: {variable} is not only what a switch is on")
        switch, worked = reads[0][0], Worked(body)
        worked.look(doubled)
        if list(worked.places) != [what]:
            raise NotSo(f"{unit.name}: {variable} is not twice {what}")
        labels = [one for one in switch.body[0].body if one.kind == "case"]
        numbers = {id(one): body.value(one.expressions[0]).low for one in labels}
        for value in range(1 << worked.places[what][1]):
            own = worked.cut(value, worked.places[what])[0]
            twice = worked.cut(worked.run(doubled, {what: value})[0], kind)[0]
            if not worked.run(read(asked), {what: value})[0]:
                continue
            self.tried += 1
            for one in labels:
                if (numbers[id(one)] == twice) != (numbers[id(one)] == own * 2):
                    raise NotSo(f"{unit.name}: {what} {own} is another case")
        for one in labels:
            label = bare(one.expressions[0])
            if label.kind == "binary" and label.value == "*" and number_of(label.parts[1]) == 2:
                one.expressions = [label.parts[0]]
            elif numbers[id(one)] % 2 == 0:
                half = numbers[id(one)] // 2
                one.expressions = [number(half) if half >= 0 else Expression("unary", "-", [number(-half)], 0, 0)]
            else:
                raise NotSo(f"{unit.name}: an odd case")
        switch.expressions = [name(what)]
        self.unread(unit, {variable})
        body.settle()
        self.asked.add(("HALVED", unit.name))
        self.count["numbers doubled for a switch"] += 1

    # ---- the lets ----

    def sides(self, body, node):
        """"(int16_t)a->x < (int16_t)b->x" as is_left_of(a, b), or None"""
        if node.kind != "binary" or node.value not in ("<", ">", "<=", ">="):
            return None
        found = []
        for part in map(bare, node.parts):
            inner = bare(part.parts[0]) if part.kind == "cast" and part.value == "int16_t" else None
            if inner is None or inner.kind != "member" or inner.value != "->x" or body.kind(inner.parts[0]) != ("pointer", ("struct", "object")):
                return None
            found.append(bare(inner.parts[0]))
        one, other = found if node.value in ("<", ">=") else reversed(found)
        asked = call("is_left_of", one, other)
        return asked if node.value in ("<", ">") else Expression("unary", "!", [asked], 0, 0)

    def lets(self, unit, body):
        """The casts of what is compared, as variables"""
        taken = set(body.names) | set(self.program.params) | set(body.types.macros)
        made = {}

        def replace(statement, at, way, node, new):
            body.put((statement, at), way, new)
            self.count[node.value if node.kind == "cast" else "sides"] += 1

        def visit(statements):
            place = 0
            while place < len(statements):
                one = statements[place]
                chain, before = one, []
                while chain is not None and chain.kind in ("if", "return", "expression", "switch"):
                    for at in range(len(chain.expressions)):
                        before += self.one_let(unit, body, chain, at, taken, made, replace)
                    if not all(map(still, chain.expressions)) or chain.kind != "if" or len(chain.other) != 1 or chain.other[0].kind != "if":
                        break
                    chain = chain.other[0]
                statements[place:place] = before
                place += len(before) + 1
                for inner in (one.body, one.other):
                    visit(inner)
                    braced(one, inner)
        visit(unit.function.body)
        for variable, kind in reversed(made.items()):
            line = Statement("declare", 0)
            line.type, line.names = kind, [(variable, 0, number(0))]
            line.expressions = [line.names[0][2]]
            unit.function.body.insert(0, line)

    def one_let(self, unit, body, statement, at, taken, made, replace):
        lines, again = [], True
        while again:
            again = False
            for node, way in places_of(statement.expressions[at]):
                side = self.sides(body, node)
                if side is not None:
                    replace(statement, at, way, node, side)
                    again = True
                    break
                if node.kind != "cast" or node.value not in ("int8_t", "uint8_t", "int16_t", "uint16_t"):
                    continue
                inner, whole = bare(node.parts[0]), f"{unit.name}: ({node.value}){said(node.parts[0])}"
                rule = next((one for one in self.rules["LETS"] if re.fullmatch(one[0], whole)), None)
                if rule is None or not still(inner):
                    continue
                # (everything worked out before it in its statement writes nothing)
                top = statement.expressions[at]
                if not all(map(still, top.parts if top.kind == "assign" and statement.kind == "expression" else [top])):
                    continue
                title = rule[1]
                if title in made and made[title] != node.value or title in taken:
                    raise NotSo(f"{unit.name}: the name {title} is taken")
                self.asked.add(rule[0])
                made[title] = node.value
                if not any(said(line.expressions[0].parts[0]) == title and said(line.expressions[0].parts[1]) == said(inner) for line in lines):
                    if any(said(line.expressions[0].parts[0]) == title for line in lines):
                        raise NotSo(f"{unit.name}: two of the name {title} in one statement")
                    lines.append(expression(Expression("assign", "=", [name(title), inner], 0, 0)))
                replace(statement, at, way, node, name(title))
                again = True
                break
        return lines


FLOOR = """
/* the height of a cell of the floor map: its low four bits count steps of eight pixels */
#define FLOOR_HEIGHT(cell) (((cell) & 0xF) * 8)
""".rstrip("\n").split("\n")
LEFT_OF = """
/* Whether an object is farther left than another; one past the screen's left edge is left of all on it */
static inline bool is_left_of(const struct object *object, const struct object *other)
{
	return (int16_t)object->x < (int16_t)other->x;
}
""".rstrip("\n").split("\n")
LEFT_OF_HEAD = "bool is_left_of(const struct object *object, const struct object *other);"


def tidy(texts, prototypes, parts, opened, rules, report=print):
    """The program's C and prototypes ({entry: text}), changed; see plainer.py"""
    asks = os.environ.get("CLAIMS", "")
    opened.structure.declarations = Declarations(opened.structure.declarations, FLOOR)
    headers = headers_of(parts, opened, prototypes, rules)
    types = Declared(headers, rules)
    for one, value in names_in(headers).items():
        types.macros.setdefault(one, (None, str(value)))
    units = {key: Unit(text) for key, text in texts.items()}
    for unit in units.values():
        types.add(unit.function)
    bodies = {unit.name: Whole(unit, types, {}) for unit in units.values()}
    program = Program(bodies, rules, "\n".join([*parts.layouts(), *opened.structure.declarations()]))
    wholes = Wholes(program, rules, asks)
    before = sum(map(casts_in, bodies.values()))
    puts = []
    for unit in units.values():
        if unit.name in rules.get("LINES", {}) and not asks:
            wholes.lines(unit, bodies[unit.name])
        for statement in unit.statements():
            if statement.kind == "expression":
                lines = wholes.put(unit, bodies[unit.name], statement)
                if lines:
                    puts.append((unit, statement, lines))
    for unit, statement, lines in puts:
        put_for(unit.function.body, statement, lines)
        unit.changed = True
        bodies[unit.name].settle()
    lets = Counter()
    for unit in units.values():
        body = bodies[unit.name]
        was = said_all(unit)
        if asks:
            wholes.questions(unit, body)
            continue
        wholes.written(unit, body)
        wholes.halved(unit, body)
        wholes.sums(body)
        wholes.scaled(body)
        wholes.rounds(body)
        wholes.parts_compared(body)
        wholes.stored_back(unit, body)
        wholes.added_to_itself(body)
        wholes.marked(body)
        wholes.ranges(unit, body)
        wholes.drops(unit, body)
        lets.update(dropped(body))
        wholes.types(unit, body)
        wholes.cut_reads(unit, body)
        try:
            wholes.lets(unit, body)
        except NotSo as error:
            wholes.wrong.append(str(error))
        unit.changed |= was != said_all(unit)
    wholes.count.update(lets)
    report("wholes:     " + ", ".join(f"{many} {what}" for what, many in wholes.count.most_common()))
    after = sum(casts_in(Whole(unit, types, {})) for unit in units.values())
    report(f"wholes:     {before} casts before, {after} now; {len(wholes.left)} halves stay" + (f"; {len(wholes.claims)} claims asked ({asks})" if asks else ""))
    report(f"wholes:     {wholes.tried} values tried of {len(rules.get('WRITTEN', ()))} rules")
    for text, why in wholes.left:
        report(f"wholes:       {text}: {why}")
    if asks == "watch":
        for at, (_, text) in enumerate(wholes.claims):
            report(f"wholes:       claim {at}: {text}")
    if asks:
        prototypes = [*prototypes]
    else:
        unasked = [text for kind in ("HOLDS", "KEPT", "DROPS") for text in rules.get(kind, {}) if text not in wholes.asked]
        unasked += [one[0] for one in rules["LETS"] if one[0] not in wholes.asked]
        unasked += [f"{one[0]}: {one[1]}" for at, one in enumerate(rules.get("WRITTEN", ())) if ("WRITTEN", at) not in wholes.asked]
        unasked += [f"LINES: {one}" for one in rules.get("LINES", {}) if ("LINES", one) not in wholes.asked]
        unasked += [f"HALVED: {one}" for one in rules.get("HALVED", {}) if ("HALVED", one) not in wholes.asked]
        if unasked or wholes.wrong:
            raise SystemExit("\n".join(["wholes: rules nothing asks for: " + "; ".join(unasked)] * bool(unasked) + ["wholes: " + one for one in wholes.wrong]))
        if wholes.count["sides"]:
            helper(opened, parts)
    return {key: units[key].text() if units[key].changed else text for key, text in texts.items()}, prototypes


def helper(opened, parts):
    """is_left_of(), at the end of ram.h with the functions of links.py"""
    opened.structure.declarations = Declarations(opened.structure.declarations, LEFT_OF)
    parts.links = [*getattr(parts, "links", ()), LEFT_OF_HEAD]


def said_all(unit):
    return "\n".join(said(top) for statement in unit.statements() for top in statement.expressions)


def put_for(statements, old, new):
    """'new' where the statement 'old' is"""
    for at, one in enumerate(statements):
        if one is old:
            statements[at:at + 1] = new
            return True
        for inner in (one.body, one.other):
            if put_for(inner, old, new):
                braced(one, inner)
                return True
    return False


def braced(one, inner):
    """In braces what a branch or a loop does, where it has become two lines"""
    if one.kind in ("if", "for", "while", "do") and len(inner) > 1:
        block = Statement("block", 0)
        block.body = list(inner)
        inner[:] = [block]
