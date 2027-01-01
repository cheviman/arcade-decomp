# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        pairs.py
Description: two values handed over in one 16-bit variable, as the two of them
Version:     0.1.0
Created:     30-12-2026
Modified:    30-12-2026
Author:      Sebastian Toyos

halves.py takes a 16-bit variable apart where the C is shorter for it. It leaves whole what ends in a 16-bit field, and
what most of its callers give as one number, though it is two things all the same: "stage_boss_set_state(object,
(BEAR_ROAR << 8) | 60u, ...)" is a state and the frames it waits. The game's file of rules (tools/plain_rules/pairs.py)
says which those are and what each byte is:

  PAIRS   {(function, variable): (the high byte's name, the low one's)}: a parameter or a variable of a function
  FIELDS  {"structure.field": (the high byte's field, the low one's)}: a word with names for its two bytes; with a third,
          only in the functions it names (elsewhere the same bytes are one number)
  JOINED  {function: why}: one that hands its pair on as the word it was, "(damage << 8) | hit"

Each is written as two, by what C says of a word and of its bytes, for every value it can have:

  - what is put in it, or handed over as it, is taken apart (Apart.of): a number; "a << 8" (a and 0); "a | b", byte by
    byte; a value shown to be under 256 (0 and itself); another of the pairs; or, of any other word that is only read, its
    two bytes, "word >> 8" and "(uint8_t)word";
  - what compares it with a number, also cut by a mask, compares its two bytes;
  - what else reads it reads one byte: "x >> 8", "(uint8_t)x", or x where only eight bits are kept (a byte's field or variable,
    a byte's parameter). Anything else read of it stops the pass: the rule is wrong, and nothing is guessed.

A field is put in two lines, the high byte first; a value that reads what the first line writes stops the pass.
"""
import copy

from .c_text import Expression, Statement
from .casts import Body, headers_of
from .copies import bare, number_of, said
from .fields import binary, cast, number
from .leftovers import Unit
from .literals import Declared
from .units import names_in

BYTE = 0xFF


class NoPair(Exception):
    """A read or a value the rule does not cover"""


def name(value):
    return Expression("name", value, [], 0, 0)


def is_zero(node):
    return number_of(node) == 0


class Apart:
    """The two bytes of the words of a function"""

    def __init__(self, body, pairs, fields):
        self.body, self.pairs, self.fields = body, pairs, fields

    def of(self, node):
        """(the high byte, the low byte) of a word, as expressions"""
        node = bare(node)
        value = number_of(node)
        if value is not None:
            return number(value >> 8 & BYTE), node if value <= BYTE else number(value & BYTE)
        if node.kind == "cast" and node.value in ("uint16_t", "int16_t"):
            return self.of(node.parts[0])
        if node.kind == "name" and node.value in self.pairs:
            return tuple(map(name, self.pairs[node.value]))
        field = self.field(node)
        if field:
            return field
        if node.kind == "binary" and node.value == "<<" and number_of(node.parts[1]) == 8:
            return self.byte(node.parts[0]), number(0)
        if node.kind == "binary" and node.value == "&" and self.mask(node.parts[1]) is not None:
            high, low = self.of(node.parts[0])
            mask, whole = self.mask(node.parts[1]), node.parts[1]
            return tuple(number(0) if not some else half if some == BYTE else binary("&", half, whole if whole.kind == "unary" else number(some))
                         for half, some in ((high, mask >> 8 & BYTE), (low, mask & BYTE)))
        if node.kind == "binary" and node.value == "|":
            (high, low), (more_high, more_low) = map(self.of, node.parts)
            return self.joined(high, more_high), self.joined(low, more_low)
        known = self.body.value(node)
        if known is not None and 0 <= known.low and known.high <= BYTE:
            return number(0), node
        kind = self.body.kind(node)
        if node.kind == "call" and node.parts[0].value == "ADDRESS" and all(part.kind == "name" for part in node.parts):
            # (a place of the work RAM, as the processor has it)
            return binary(">>", copy.deepcopy(node), number(8)), cast("uint8_t", copy.deepcopy(node))
        if kind and kind[:2] == ("int", 16) and not any(part.kind in ("call", "assign", "postfix") for part in node.walk()):
            return binary(">>", copy.deepcopy(node), number(8)), cast("uint8_t", copy.deepcopy(node))
        raise NoPair(f"no two bytes: {said(node)}")

    def mask(self, node):
        """The number of a mask, "~" of one too, or None"""
        node = bare(node)
        if node.kind == "unary" and node.value == "~":
            inner = self.mask(node.parts[0])
            return None if inner is None else ~inner
        if node.kind == "binary" and node.value == "|":
            one, other = map(self.mask, node.parts)
            return None if one is None or other is None else one | other
        known = self.body.value(node)
        return known.low if known is not None and known.low == known.high else None

    def field(self, node):
        """The two fields of a word of the rules, or None"""
        if node.kind != "member":
            return None
        kind = self.body.kind(node.parts[0])
        kind = kind[1] if kind and kind[0] == "pointer" else kind
        mark = "->" if node.value.startswith("->") else "."
        both = self.fields.get(f"{kind[1]}.{node.value[len(mark):]}") if kind and kind[0] == "struct" else None
        if both and len(both) > 2 and self.body.unit.name not in both[2]:
            return None
        return both and tuple(Expression("member", mark + one, [copy.deepcopy(node.parts[0])], 0, 0) for one in both[:2])

    def byte(self, node):
        """The low eight bits of a value"""
        known = self.body.value(node)
        if known is not None and 0 <= known.low and known.high <= BYTE:
            return bare(node)
        return cast("uint8_t", bare(node))

    @staticmethod
    def joined(one, other):
        return other if is_zero(one) else one if is_zero(other) else binary("|", one, other)


class Rewrite:
    """A function with its pairs as two each"""

    def __init__(self, unit, types, params, rules, took):
        self.unit, self.types, self.params, self.took = unit, types, params, took
        self.pairs = {variable: both for (function, variable), both in rules["PAIRS"].items() if function == unit.name}
        self.fields, self.joined = rules["FIELDS"], rules["JOINED"]
        self.body = Body(unit, types)
        self.apart = Apart(self.body, self.pairs, self.fields)

    def is_pair(self, node):
        node = bare(node)
        return node.kind == "name" and node.value in self.pairs or self.apart.field(node) is not None

    def mentions(self, node):
        return any(self.is_pair(part) for part in node.walk() if part.kind in ("name", "member"))

    def width(self, node):
        kind = self.body.kind(node)
        return kind[1] if kind and kind[0] == "int" else None

    def expression(self, node, narrow=False):
        """'node' with each read of a pair as the byte it reads; 'narrow': only eight bits of it are kept"""
        if node.kind == "binary" and node.value == ">>" and number_of(node.parts[1]) == 8 and self.is_pair(node.parts[0]):
            return self.apart.of(node.parts[0])[0]
        if node.kind == "cast" and node.value == "uint8_t" and self.is_pair(node.parts[0]):
            return self.apart.of(node.parts[0])[1]
        if node.kind == "binary" and node.value in ("==", "!=") and self.compared(node):
            return self.compared(node)
        if self.is_pair(node) and node.kind != "paren":
            if narrow:
                return self.apart.of(node)[1]
            if node.kind == "name" and self.unit.name in self.joined:
                self.took.add(("JOINED", self.unit.name))
                high, low = self.apart.of(node)
                return binary("|", binary("<<", high, number(8)), low)
            raise NoPair(f"read whole: {said(node)}")
        if node.kind == "call" and node.parts[0].kind == "name":
            called = node.parts[0].value
            given = []
            for place, part in enumerate(node.parts[1:]):
                both, kind = self.params.get(called, {}).get(place, (None, None))
                if both:
                    given += [self.plain(self.expression(half) if not self.mentions(half) else half) for half in self.apart.of(part)]
                    self.took.add((called, both))
                else:
                    given.append(self.expression(part, kind == 8))
            node.parts = [node.parts[0], *given]
            return node
        if node.kind == "assign" and node.value == "=":
            node.parts[1] = self.expression(node.parts[1], self.width(node.parts[0]) == 8)
            node.parts[0] = self.expression(node.parts[0]) if not self.is_pair(node.parts[0]) else node.parts[0]
            return node
        node.parts = [self.expression(part) for part in node.parts]
        return node

    def compared(self, node):
        """"pair == number" as its two bytes', or None"""
        one, other = node.parts
        inner = bare(one).parts[0] if bare(one).kind == "binary" and bare(one).value == "&" else one
        value = self.apart.mask(other)
        if not self.is_pair(inner) or value is None or not 0 <= value <= 0xFFFF:
            if self.is_pair(inner) and bare(other).kind == "binary" and bare(other).value == "|":
                pass                        # (a word made of two: its bytes are Apart's)
            else:
                return None
        halves = [Expression("binary", node.value, [half, want], 0, 0) for half, want in zip(self.apart.of(one), self.apart.of(other))]
        return Expression("binary", "&&" if node.value == "==" else "||", halves, 0, 0)

    @staticmethod
    def plain(node):
        """What is put where eight bits are kept, with no cast to them"""
        return bare(node.parts[0]) if node.kind == "cast" and node.value == "uint8_t" else node

    def put(self, target, value):
        """The two lines that put a value in a pair"""
        halves, values = self.apart.of(target), [self.expression(one) if not self.mentions(one) else one for one in self.apart.of(value)]
        if any(said(part) == said(halves[0]) for part in values[1].walk()):
            raise NoPair(f"{said(target)}: its low byte is worked out from what its high one was")
        lines = [Statement("expression", 0), Statement("expression", 0)]
        for line, half, one in zip(lines, halves, values):
            line.expressions = [Expression("assign", "=", [half, self.plain(one)], 0, 0)]
        return lines

    def branch(self, whole, some):
        """The statements of a branch or a loop, in braces where one has become two"""
        done = self.statements(some)
        if len(done) < 2 or whole.kind in ("block", "switch"):
            return done
        block = Statement("block", 0)
        block.body = done
        return [block]

    def statements(self, some):
        done = []
        for one in some:
            if one.kind == "declare" and any(variable in self.pairs for variable, _, _ in one.names):
                for variable, stars, value in one.names:
                    line = copy.copy(one)
                    if variable not in self.pairs:
                        line.names = [(variable, stars, value and self.expression(value, one.type in ("uint8_t", "int8_t") and not stars))]
                        done.append(line)
                        continue
                    values = (None, None) if value is None else self.apart.of(value)
                    line.type = "uint8_t"
                    line.names = [(half, stars, given if given is None or self.mentions(given) else self.expression(given))
                                  for half, given in zip(self.pairs[variable], values)]
                    done.append(line)
                    self.took.add((self.unit.name, variable))
                continue
            if one.kind == "declare":
                one.names = [(variable, stars, value and self.expression(value, one.type in ("uint8_t", "int8_t") and not stars))
                             for variable, stars, value in one.names]
            top = one.expressions[0] if one.expressions else None
            if one.kind == "expression" and top.kind == "assign" and top.value == "=" and self.is_pair(top.parts[0]):
                done += self.put(*top.parts)
                self.took.add((self.unit.name, said(top.parts[0])))
                continue
            one.expressions = [self.expression(part) for part in one.expressions]
            one.body, one.other = self.branch(one, one.body), self.branch(one, one.other)
            done.append(one)
        return done

    def concerned(self):
        """True if the function has a pair, or hands one over"""
        return bool(self.pairs) or any(
            node.kind == "call" and node.parts[0].kind == "name" and any(both for both, _ in self.params.get(node.parts[0].value, {}).values())
            or node.kind == "member" and self.apart.field(node)
            for statement in self.unit.statements()
            for top in statement.expressions + [value for _, _, value in statement.names if value is not None] for node in top.walk())


def new_head(unit, pairs, prototypes):
    """The function's first line and its prototype with two parameters for each pair"""
    old = unit.head.rstrip("\n").rsplit("\n", 1)[-1]
    new = old
    for variable, both in pairs.items():
        new = new.replace(f"uint16_t {variable}, ", "".join(f"uint8_t {one}, " for one in both))
        new = new.replace(f"uint16_t {variable})", f"uint8_t {both[0]}, uint8_t {both[1]})")
    if new == old:
        return prototypes
    if not old.startswith("static ") and not any(old + ";" in one for one in prototypes):
        raise SystemExit(f"pairs: {unit.name}: no prototype")
    unit.set_head(old + "\n", new + "\n")
    return [one.replace(old + ";", new + ";") for one in prototypes]


def tidy(texts, prototypes, parts, opened, rules, report=print):
    """The program's C and prototypes ({entry: text}), changed; see plainer.py"""
    headers = headers_of(parts, opened, prototypes, rules)
    types = Declared(headers, rules)
    for one, value in names_in(headers).items():
        types.macros.setdefault(one, (None, str(value)))
    units = {key: Unit(text) for key, text in texts.items()}
    params = {}
    for unit in units.values():
        types.add(unit.function)
        params[unit.name] = {place: (rules["PAIRS"].get((unit.name, one[2])), 8 if one[0] in ("uint8_t", "int8_t") and not one[1] else None)
                             for place, one in enumerate(unit.function.params)}
    missing = {one[0] for one in rules["PAIRS"]} - set(params)
    if missing:
        raise SystemExit("pairs: no such functions: " + ", ".join(sorted(missing)))
    taken = {one for both in rules["PAIRS"].values() for one in both if one in types.macros}
    if taken:
        raise SystemExit("pairs: names the headers have: " + ", ".join(sorted(taken)))
    took, changed = set(), 0
    for key, unit in units.items():
        rewrite = Rewrite(unit, types, params, rules, took)
        if not rewrite.concerned():
            continue
        try:
            unit.function.body = rewrite.statements(unit.function.body)
        except NoPair as error:
            raise SystemExit(f"pairs: {unit.name}: {error}") from None
        prototypes = new_head(unit, {one: both for one, both in rewrite.pairs.items() if any(param[2] == one for param in unit.function.params)}, prototypes)
        unit.changed, changed = True, changed + 1
    unasked = [f"{one[0]}.{one[1]}" for one in rules["PAIRS"] if one not in took and (one[0], rules["PAIRS"][one]) not in took]
    unasked += [f"JOINED {one}" for one in rules["JOINED"] if ("JOINED", one) not in took]
    if unasked:
        raise SystemExit("pairs: rules nothing asks for: " + "; ".join(unasked))
    report(f"pairs:      {len(rules['PAIRS'])} variables and {len(rules['FIELDS'])} fields that held two values are two each, in {changed} functions")
    return {key: units[key].text() if units[key].changed else text for key, text in texts.items()}, prototypes
