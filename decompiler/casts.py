# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        casts.py
Description: the casts that change nothing, and the types that make them needed
Version:     0.1.0
Created:     30-12-2026
Modified:    30-12-2026
Author:      Sebastian Toyos

A processor's registers have no type: what a value is, the original's instructions say each time it is used, and the C
with them: "(uint8_t)(count + 1u)" stored in a byte, "(int16_t)object->x < (int16_t)edge" of two words that are never
anything but signed. This step gives every expression its type, by C's own rules (int of 32 bits), and the range its value
can have, and takes out what makes no difference:

  - dropped()  a cast, or a mask of the low bits: the value with it and without it are followed from there up through the
               expression (Relation: the same number, or the same in so many low bits), each operator doing to both what C
               says, until they are the same for certain (a store in a byte takes the low 8 bits, a mask what it lets by, a
               comparison only the number). Where they may differ, or a signed sum could overflow that did not before,
               the cast stays.
  - Signing    a variable, a parameter, a result, a field or a table of the data that is converted to signed wherever it
               matters is of the signed type. Every place that reads it is followed in the same way, from the value it had to
               the one it has: the same bits, another number. Where that makes a difference the place converts it back,
               and with more of those than of the casts that go it stays as it was.
  - plainly()  what reads better then and is the same: "x >> 15 ? 0u - x : x" is "x < 0 ? -x : x", and
               "(uint8_t)(x + 0x40u) < 0x80u", which goes around the byte's end, is "x < 0x40u || x >= 0xC0u".

What the types do not say of a number the game may ('said', plain_rules/casts.py): RANGES, the least and the most it can be;
KEEP, what is never to be signed.

The bytes of the program's state are the same: a field keeps its place and its width, in both byte orders. The same step
says how the constants are written then: "x == 0xFFu" of a byte that is signed is "x == -1".
"""
import re
from collections import Counter, defaultdict

from . import c_text, pointers
from .c_text import BINARY, Expression, Statement
from .copies import bare, said
from .leftovers import Unit
from .open_ram import STRUCT, cut as best

TOP = 1 << 32
MOST = (1 << 31) - 1
LEAST = -(1 << 31)
INTS = {f"{sign}int{bits}_t": ("int", bits, not sign) for sign in ("", "u") for bits in (8, 16, 32, 64)}
INTS.update({"int": ("int", 32, True), "unsigned": ("int", 32, False), "bool": ("bool",), "void": ("void",),
             "size_t": ("int", 64, False)})
SIGNED = {"uint8_t": "int8_t", "uint16_t": "int16_t"}
COMPARES = {"<", ">", "<=", ">=", "==", "!="}
TURNED = {"<": ">", ">": "<", "<=": ">=", ">=": "<=", "==": "==", "!=": "!="}
# the runtime's macros that are no plain expression: what each takes its arguments as ("same": the number itself; None: no
# number) and what it gives ("0": what its first argument is, "0[]": an element of it)
MACROS = {"ELEMENT": ((None, "int16_t"), "0[]"), "AFTER": ((None, "uint16_t"), "0"), "ADDRESS": ((None,), "uint16_t"),
          "ACROSS16": ((None, "same"), "uint16_t"), "TABLE8": ((None, "uint32_t"), "uint32_t"),
          "TABLE16": ((None, "uint32_t"), "uint32_t"), "DATA_LIST": ((None, "uint32_t"), "type"),
          "DATA_AT": ((None, None), "type")}


# ---- values ----

class Value:
    """What an expression can be: an int (signed) or an unsigned int, from 'low' to 'high'"""
    __slots__ = ("signed", "low", "high")

    def __init__(self, signed, low, high):
        self.signed, self.low, self.high = signed, low, high


def whole(signed):
    return Value(True, LEAST, MOST) if signed else Value(False, 0, TOP - 1)


def of_type(kind):
    """The values of a type, as an expression has them (a type narrower than an int is an int)"""
    if kind == ("bool",):
        return Value(True, 0, 1)
    if kind is None or kind[0] != "int" or kind[1] > 32:
        return None
    _, bits, signed = kind
    low, high = (-(1 << bits - 1), (1 << bits - 1) - 1) if signed else (0, (1 << bits) - 1)
    return Value(signed or bits < 32, low, high)


def turned(value, signed):
    """(the value as the other type of 32 bits, whether it is the same number)"""
    if value.signed == signed:
        return value, True
    if signed:
        if value.high <= MOST:
            return Value(True, value.low, value.high), True
        if value.low > MOST:
            return Value(True, value.low - TOP, value.high - TOP), False
        return whole(True), False
    if value.low >= 0:
        return Value(False, value.low, value.high), True
    if value.high < 0:
        return Value(False, value.low + TOP, value.high + TOP), False
    return whole(False), False


def cut(value, kind):
    """(the value converted to a type, whether it is the same number)"""
    if kind == ("bool",):
        return Value(True, 0, 1), 0 <= value.low and value.high <= 1
    into = of_type(kind)
    if into is None:
        return None, False
    if into.low <= value.low and value.high <= into.high:
        return Value(into.signed, value.low, value.high), True
    size = 1 << kind[1]
    step = (value.low - into.low) // size * size
    if into.low <= value.low - step and value.high - step <= into.high:
        return Value(into.signed, value.low - step, value.high - step), False
    return into, False


def around(low, high):
    """The least 2 to the n over every bit of the values from 'low' to 'high'"""
    return 1 << max(high.bit_length() if high >= 0 else 0, (~low).bit_length() if low < 0 else 0)


def joined(mark, one, other):
    """(what "one mark other" gives, whether it is the number arithmetic says, whether C leaves it undefined)"""
    if mark in ("<<", ">>"):
        signed = one.signed
        if other.low < 0 or other.high > 31:
            return whole(signed), False, True
        if mark == ">>":
            ends = [end >> by for end in (one.low, one.high) for by in (other.low, other.high)]
            return Value(signed, min(ends), max(ends)), True, False
        ends = [end << by for end in (one.low, one.high) for by in (other.low, other.high)]
        low, high = min(ends), max(ends)
        if signed:
            return (Value(True, low, high), True, False) if 0 <= low and high <= MOST else (whole(True), False, True)
        return (Value(False, low, high), True, False) if high < TOP else (whole(False), False, False)
    signed = one.signed and other.signed
    if mark in COMPARES or mark in ("&&", "||"):
        return Value(True, 0, 1), True, False
    (one, first), (other, second) = turned(one, signed), turned(other, signed)
    exact = first and second
    if mark in ("+", "-", "*"):
        if mark == "+":
            low, high = one.low + other.low, one.high + other.high
        elif mark == "-":
            low, high = one.low - other.high, one.high - other.low
        else:
            ends = [a * b for a in (one.low, one.high) for b in (other.low, other.high)]
            low, high = min(ends), max(ends)
        if signed:
            return (Value(True, low, high), exact, False) if LEAST <= low and high <= MOST else (whole(True), False, True)
        if 0 <= low and high < TOP:
            return Value(False, low, high), exact, False
        if low >= -TOP and high < 0:
            return Value(False, low + TOP, high + TOP), False, False
        return whole(False), False, False
    if mark == "&":
        if one.low >= 0 or other.low >= 0:
            return Value(signed, 0, min(side.high for side in (one, other) if side.low >= 0)), exact, False
    if mark in ("&", "|", "^"):
        size = max(around(one.low, one.high), around(other.low, other.high))
        if one.low >= 0 and other.low >= 0:
            return Value(signed, max(one.low, other.low) if mark == "|" else 0, size - 1), exact, False
        return Value(signed, -size, size - 1), exact, False
    if mark in ("/", "%") and other.low > 0:
        if mark == "%":
            high = other.high - 1
            if one.low >= 0:
                return Value(signed, 0, min(one.high, high)), exact, False
            return Value(signed, -high, high), exact, False
        ends = [abs(end) // by * (1 if end >= 0 else -1) for end in (one.low, one.high) for by in (other.low, other.high)]
        return Value(signed, min(ends), max(ends)), exact, False
    if mark in ("/", "%") and other.low == 0 and other.high > 0:    # (by 0 there is none, whatever the types)
        return joined(mark, one, Value(other.signed, 1, other.high))[0], exact, False
    return whole(signed), False, True


def alone(mark, value):
    """(what "mark value" gives, whether it is the number arithmetic says, whether C leaves it undefined)"""
    if mark == "!":
        return Value(True, 0, 1), True, False
    if mark == "~":
        if value.signed:
            return Value(True, ~value.high, ~value.low), True, False
        return Value(False, TOP - 1 - value.high, TOP - 1 - value.low), True, False
    if mark == "-":
        if value.signed:
            return (Value(True, -value.high, -value.low), True, False) if value.low > LEAST else (whole(True), False, True)
        if value.low > 0:
            return Value(False, TOP - value.high, TOP - value.low), False, False
        return (value, True, False) if value.high == 0 else (whole(False), False, False)
    return value, True, False


def answer(mark, one, other):
    """What a comparison says of any two of their values, or None"""
    signed = one.signed and other.signed
    one, other = turned(one, signed)[0], turned(other, signed)[0]
    if mark in (">", ">="):
        one, other, mark = other, one, TURNED[mark]
    if mark == "<":
        return True if one.high < other.low else False if one.low >= other.high else None
    if mark == "<=":
        return True if one.high <= other.low else False if one.low > other.high else None
    apart = one.high < other.low or other.high < one.low
    equal = one.low == one.high == other.low == other.high
    if not apart and not equal:
        return None
    return equal == (mark == "==")


# ---- two ways to write a value ----

class Relation:
    """The value a place had ('old') and the one it has ('new'): the same number ('equal'), or the same in the low 'bits'"""
    __slots__ = ("bits", "equal", "old", "new")

    def __init__(self, bits, equal, old, new):
        if not equal and max(old.high, new.high) - min(old.low, new.low) < 1 << bits:
            equal = True
        if equal:
            low, high = max(old.low, new.low), min(old.high, new.high)
            if low <= high:
                old, new = Value(old.signed, low, high), Value(new.signed, low, high)
            bits = 32
        self.bits, self.equal, self.old, self.new = bits, equal, old, new

    @property
    def same(self):
        return self.equal and self.old.signed == self.new.signed

    def zero(self):
        """True if the one is 0 just where the other is"""
        return self.equal or all(value.low <= 0 <= value.high and value.high - value.low < 1 << self.bits
                                 for value in (self.old, self.new))

    def stored(self, kind):
        """True if a place of a type gets the same from both"""
        if kind == ("bool",):
            return self.zero()
        return kind is not None and kind[0] == "int" and (self.equal or self.bits >= kind[1])

    def compared(self, mark, other):
        """True if "it mark other" says the same of both"""
        def alike(old, new):
            if old.signed == new.signed:
                return True
            return all(turned(one, one.signed and other.signed)[1] and turned(other, one.signed and other.signed)[1]
                       for one in (old, new))
        if self.equal:
            return alike(self.old, self.new)
        if any(value.high - value.low >= 1 << self.bits for value in (self.old, self.new)):
            return False
        low, high = max(self.old.low, self.new.low), min(self.old.high, self.new.high)
        if low <= high and not alike(Value(self.old.signed, low, high), Value(self.new.signed, low, high)):
            return False
        said = set()
        for value in (self.old, self.new):
            parts = [(value.low, value.high)] if low > high else [(value.low, low - 1), (high + 1, value.high)]
            said |= {answer(mark, Value(value.signed, *part), other) for part in parts if part[0] <= part[1]}
        return None not in said and len(said) <= 1


# ---- what the program declares ----

class Types:
    """The types of what the C names: the records' fields, the variables, the tables, the functions, the macros"""

    def __init__(self, headers, said):
        self.records, self.functions, self.globals, self.macros, self.trees = {}, {}, {}, {}, {}
        self.params, self.constant = {}, defaultdict(set)    # (the names of a function's parameters; those that point at data)
        self.tables = set()
        # (what only the game says of a constant, by its name, or of a field, "structure.field")
        self.ranges = {name: Value(True, *ends) for name, ends in said.get("RANGES", {}).items()}
        text = re.sub(r"/\*.*?\*/", " ", "\n".join(headers), flags=re.S)
        text = re.sub(r"\\\r?\n", " ", text)
        for name, params, body in re.findall(r"^[ \t]*#define (\w+)(\([^()]*\))?[ \t]+(\S.*)$", text, re.M):
            self.macros.setdefault(name, ([one.strip() for one in params[1:-1].split(",")] if params else None, body.strip()))
        for name, body in re.findall(r"^struct (\w+)\n(\{\n.*?^\})", text, re.M | re.S):
            self.record(name, c_text.Reader(body))
        plain = re.sub(r"^[ \t]*#.*$", "", text, flags=re.M)
        for kind, stars, name, params in re.findall(
                r"^(?:static inline |extern |GAME_NORETURN )*((?:const )?(?:struct )?\w+) (\**)(\w+)\(([^()]*)\)\s*[;{]", plain, re.M):
            self.functions[name] = (self.kind(kind, len(stars)), [
                self.kind(" ".join(re.findall(r"\w+", one)[:-1]), one.count("*"))
                for one in params.split(",") if one.strip() not in ("", "void")])
            self.params[name] = [re.findall(r"\w+", one)[-1] for one in params.split(",") if one.strip()]
            self.constant[name] = {re.findall(r"\w+", one)[-1] for one in params.split(",") if "const" in one.split()}
        for kind, name in re.findall(r"^extern ((?:const )?(?:struct )?\w+) (\w+);", plain, re.M):
            self.globals[name] = self.kind(kind)

    def record(self, name, reader):
        """A structure's fields; one inside with a name is a record of its own, NAME.FIELD"""
        fields = self.records.setdefault(name, {})
        reader.take("{")
        while reader.peek() != "}":
            if reader.peek() in ("struct", "union") and reader.peek(1) == "{":
                reader.take()
                depth, at = 0, reader.at
                while True:
                    depth += {"{": 1, "}": -1}.get(reader.take()[1], 0)
                    if not depth:
                        break
                inner = reader.take()[1] if reader.peek() != ";" else None
                end, reader.at = reader.at, at
                self.record(f"{name}.{inner}" if inner else name, reader)
                if inner:
                    fields[inner] = ("struct", f"{name}.{inner}")
                reader.at = end
            else:
                words = reader.type_words()
                while reader.peek() == "*":
                    words += reader.take()[1]
                kind = self.kind(words)
                while True:
                    field, one = reader.take()[1], kind
                    if reader.peek() == "[":
                        while reader.take()[1] != "]":
                            pass
                        one = ("array", kind)
                    fields[field] = one
                    if reader.peek() != ",":
                        break
                    reader.take()
            reader.take(";")
        reader.take("}")

    @staticmethod
    def kind(words, stars=0):
        words = [word for word in words.replace("*", " * ").split() if word not in ("const", "static")]
        stars += words.count("*")
        words = [word for word in words if word != "*"]
        kind = ("struct", words[1]) if words[:1] == ["struct"] and len(words) > 1 else INTS.get(words[0]) if words else None
        for _ in range(stars):
            kind = ("pointer", kind)
        return kind

    def body(self, name):
        """A macro's body as an expression, or None"""
        if name not in self.trees:
            text = re.sub(r"\bsizeof\s*\((?:[^()]|\((?:[^()]|\([^()]*\))*\))*\)", "1u", self.macros[name][1])
            try:
                reader = c_text.Reader(text)
                self.trees[name] = reader.expression()
                if reader.at != len(reader.tokens):
                    self.trees[name] = None
            except (c_text.CTextError, IndexError):
                self.trees[name] = None
        return self.trees[name]


def copied(node, given, places):
    """A macro's body with its parameters' values in their place; 'places': {parameter: [the ways to it]}"""
    def visit(node, way):
        if node.kind == "name" and node.value in given:
            places[node.value].append(way)
            return given[node.value]
        made = Expression(node.kind, node.value, [None] * len(node.parts), node.start, node.end)
        for at, part in enumerate(node.parts):
            made.parts[at] = visit(part, way + [(made, at)])
        return made
    return visit(node, [])


# ---- a function ----

class Body:
    """A function's expressions: what each is, and where it is"""

    def __init__(self, unit, types):
        self.unit, self.types, self.function = unit, types, unit.function
        self.settle()

    def settle(self):
        """Its variables and what each can be: what is put in it, wherever that is"""
        self.values, self.kinds, self.expanded = {}, {}, {}
        self.names, self.ranges = {}, {}
        for kind, stars, name, *_ in self.function.params:
            self.names[name] = self.types.kind(kind, stars)
        given, loose = defaultdict(list), {name for name in self.names}
        for statement in self.statements():
            if statement.kind == "declare":
                for name, stars, value in statement.names:
                    kind = self.types.kind(statement.type, stars)
                    if self.names.setdefault(name, kind) != kind:
                        self.names[name] = None
                    if value is None:
                        loose.add(name)
                    else:
                        given[name].append(("=", value))
            for top in statement.expressions:
                for node in top.walk():
                    if node.kind == "assign" and bare(node.parts[0]).kind == "name":
                        given[bare(node.parts[0]).value].append((node.value, node.parts[1]))
                    elif node.kind in ("unary", "postfix") and node.value in ("++", "--", "&") \
                            and bare(node.parts[0]).kind == "name":
                        name = bare(node.parts[0]).value
                        if node.value == "&":
                            loose.add(name)
                        else:
                            given[name].append((node.value[0] + "=", Expression("number", "1", [], 0, 0)))
        for _ in range(3):
            found = {}
            for name, put in given.items():
                kind = self.names.get(name)
                value = of_type(kind)
                if name in loose or value is None:
                    continue
                ends = []
                for mark, node in put:
                    new = self.value(node)
                    if new is not None and mark != "=":
                        new = joined(mark[:-1], self.ranges.get(name, value), new)[0]
                    new = value if new is None else cut(new, kind)[0]
                    ends.append((new.low, new.high))
                found[name] = Value(value.signed, min(low for low, _ in ends), max(high for _, high in ends))
            self.ranges = found
            self.values = {}

    def statements(self):
        for statement in self.function.body:
            yield from statement.walk()

    def tops(self):
        """(a statement, one of its expressions, its number there)"""
        for statement in self.statements():
            for at, top in enumerate(statement.expressions):
                yield statement, top, at

    # ---- types ----

    def expand(self, node):
        """(the body of the macro a call or a name is, with what it is given; the ways to each parameter), or None"""
        if id(node) not in self.expanded:
            name = node.value if node.kind == "name" else node.parts[0].value
            macro = self.types.macros.get(name)
            found = None
            if macro is not None and (macro[0] is None) == (node.kind == "name") and name not in MACROS:
                tree = self.types.body(name)
                given = [] if macro[0] is None else node.parts[1:]
                if tree is not None and len(given) == len(macro[0] or ()):
                    places = {one: [] for one in macro[0] or ()}
                    found = copied(tree, dict(zip(macro[0] or (), given)), places), places
            # (the node is kept with it: another may come to have its number)
            self.expanded[id(node)] = node, found
        return self.expanded[id(node)][1]

    def kind(self, node):
        """The type of what an expression names, or of what it gives where that is one; None where it is not known"""
        kind = node.kind
        if kind == "paren":
            return self.kind(node.parts[0])
        if kind == "name":
            if node.value in self.names:
                return self.names[node.value]
            if node.value in self.types.globals:
                return self.types.globals[node.value]
            found = self.expand(node) if node.value in self.types.macros else None
            return self.kind(found[0]) if found else None
        if kind == "member":
            base = self.kind(node.parts[0])
            if node.value.startswith("->"):
                base = base[1] if base and base[0] == "pointer" else None
            if not base or base[0] != "struct":
                return None
            return self.types.records.get(base[1], {}).get(node.value.lstrip("->."))
        if kind == "index":
            base = self.kind(node.parts[0])
            return base[1] if base and base[0] in ("array", "pointer") else None
        if kind == "call":
            name = node.parts[0].value if node.parts[0].kind == "name" else None
            if name in MACROS:
                gives = MACROS[name][1]
                if gives == "type":
                    return "pointer", self.types.kind(node.parts[1].value)
                if gives in INTS:
                    return INTS[gives]
                base = self.kind(node.parts[1])
                return base if gives == "0" else base[1] if base and base[0] in ("array", "pointer") else None
            if name in self.types.functions:
                return self.types.functions[name][0]
            found = self.expand(node) if name in self.types.macros else None
            return self.kind(found[0]) if found else None
        if kind == "cast":
            return self.types.kind(node.value)
        if kind == "unary" and node.value == "&":
            base = self.kind(node.parts[0])
            return base and ("pointer", base)
        if kind == "unary" and node.value == "*":
            base = self.kind(node.parts[0])
            return base[1] if base and base[0] in ("array", "pointer") else None
        if kind == "assign" or kind in ("unary", "postfix") and node.value in ("++", "--"):
            return self.kind(node.parts[0])
        if kind == "binary" and node.value in ("+", "-"):
            sides = [self.kind(part) for part in node.parts]
            if sides[0] and sides[0][0] in ("pointer", "array") and not (sides[1] and sides[1][0] in ("pointer", "array")):
                return "pointer", sides[0][1]
        if kind == "ternary":
            one = self.kind(node.parts[1])
            if one and one[0] == "pointer":
                return one
        value = self.value(node)
        return value and ("int", 32, value.signed)

    def value(self, node):
        """The Value of an expression, or None (a pointer, or what is not known)"""
        # (the node is kept with it: another may come to have its number)
        if id(node) not in self.values:
            self.values[id(node)] = node, self.worked(node)
        return self.values[id(node)][1]

    def worked(self, node):
        kind = node.kind
        if kind == "paren":
            return self.value(node.parts[0])
        if kind == "number":
            number = int(node.value.rstrip("uUlL"), 0)
            signed = "u" not in node.value.lower() and number <= MOST
            return Value(signed, number, number) if number < TOP else None
        if kind == "text" and re.fullmatch(r"'[^\\\\]'", node.value):
            return Value(True, ord(node.value[1]), ord(node.value[1]))
        if kind == "name":
            if node.value in self.ranges:
                return self.ranges[node.value]
            if node.value in self.types.ranges and node.value not in self.names:
                return self.types.ranges[node.value]
            if node.value.endswith("_ADDRESS") and node.value not in self.types.macros:
                return Value(False, 0, 0xFFFF)    # (a place of the data, whose number ram.h has)
            if node.value in ("true", "false"):
                number = int(node.value == "true")
                return Value(True, number, number)
        if kind in ("name", "call"):
            name = node.value if kind == "name" else node.parts[0].value if node.parts[0].kind == "name" else None
            if name in self.types.macros and name not in self.names:
                found = self.expand(node)
                if found:
                    return self.value(found[0])
            return of_type(self.kind(node))
        if kind in ("member", "index"):
            if kind == "member" and self.types.ranges:
                base = self.kind(node.parts[0])
                base = base[1] if base and base[0] == "pointer" else base
                if base and base[0] == "struct" and f"{base[1]}.{node.value.lstrip('->.')}" in self.types.ranges:
                    return self.types.ranges[f"{base[1]}.{node.value.lstrip('->.')}"]
            return of_type(self.kind(node))
        if kind == "cast":
            into, value = self.types.kind(node.value), self.value(node.parts[0])
            return cut(value, into)[0] if value is not None else of_type(into)
        if kind == "unary" and node.value in ("-", "~", "!", "+"):
            value = self.value(node.parts[0])
            return alone(node.value, value)[0] if value is not None else Value(True, 0, 1) if node.value == "!" else None
        if kind == "binary":
            one, other = (self.value(part) for part in node.parts)
            if one is None or other is None:
                if node.value == "-" and self.types.ranges:    # (how far one place of a list is from another)
                    return self.types.ranges.get(f"{said(node.parts[0])} - {said(node.parts[1])}")
                return Value(True, 0, 1) if node.value in COMPARES or node.value in ("&&", "||") else None
            return joined(node.value, one, other)[0]
        if kind == "ternary":
            one, other = self.value(node.parts[1]), self.value(node.parts[2])
            if one is None or other is None:
                return None
            signed = one.signed and other.signed
            one, other = turned(one, signed)[0], turned(other, signed)[0]
            return Value(signed, min(one.low, other.low), max(one.high, other.high))
        if kind == "assign" and node.value == "=":
            value, into = self.value(node.parts[1]), self.kind(node.parts[0])
            return cut(value, into)[0] if value is not None else of_type(into)
        if kind in ("assign", "unary", "postfix"):
            return of_type(self.kind(node))
        return None

    # ---- from a place up ----

    def same(self, statement, way, relation, read=None):
        """True if the statement does the same with the new value as with the old one at the end of 'way' [(node, which of
        its parts)], from the expression of the statement on. 'read': called with what a place of the way is told of"""
        for at in range(len(way) - 1, -1, -1):
            if relation.same:
                return True
            node, place = way[at]
            relation = self.step(node, place, relation, way[:at], read)
            if isinstance(relation, bool):
                return relation
        return relation.same or self.ended(statement, relation)

    def ended(self, statement, relation):
        kind = statement[0].kind if isinstance(statement, tuple) else statement.kind
        if kind == "expression":
            return True
        if kind in ("if", "while", "do", "for"):
            return relation.zero()
        if kind == "return":
            return relation.stored(self.types.kind(self.function.type, self.function.stars))
        if kind == "declare":
            values = [name for name in statement[0].names if name[2] is not None]
            return relation.stored(self.types.kind(statement[0].type, values[statement[1]][1]))
        if kind == "switch":
            return relation.equal or all(value is not None and relation.compared("==", value)
                                         for value in self.cases(statement[0]))
        return False

    def cases(self, statement):
        def visit(statements):
            for inner in statements:
                if inner.kind == "case" and inner.expressions:
                    yield self.value(inner.expressions[0])
                elif inner.kind != "switch":
                    yield from visit(inner.body + inner.other)
        return visit(statement.body)

    def step(self, node, place, relation, way, read):
        """What the relation of a part of 'node' makes of the node's own: a Relation; True: nothing changes; False: it may"""
        kind, old, new = node.kind, relation.old, relation.new
        if kind == "paren":
            return relation
        if kind == "cast":
            into = self.types.kind(node.value)
            if relation.stored(into):
                return True
            if into is None or into[0] != "int" or into[1] > 32:
                return False
            return Relation(relation.bits, False, cut(old, into)[0], cut(new, into)[0])
        if kind == "unary":
            if node.value == "!":
                return relation.zero()
            if node.value not in ("-", "~", "+"):
                return False
            (one, exact, _), (other, also, wrong) = alone(node.value, old), alone(node.value, new)
            if wrong:
                return False
            return Relation(relation.bits, relation.equal and exact and also and node.value != "~", one, other)
        if kind == "binary":
            return self.binary(node.value, place, relation, node.parts[1 - place], read)
        if kind == "ternary":
            if place == 0:
                return relation.zero()
            other = self.value(node.parts[3 - place])
            if other is None:
                return False
            found = []
            for value in (old, new):
                signed = value.signed and other.signed
                (one, first), (two, second) = turned(value, signed), turned(other, signed)
                found.append((Value(signed, min(one.low, two.low), max(one.high, two.high)), first and second))
            return Relation(relation.bits, relation.equal and found[0][1] and found[1][1], found[0][0], found[1][0])
        if kind == "index":
            return place == 1 and relation.equal
        if kind == "assign":
            if place != 1:
                return False
            into = self.kind(node.parts[0])
            if node.value != "=":
                if into and into[0] == "pointer":
                    return relation.equal
                relation = self.binary(node.value[:-1], 1, relation, node.parts[0], read)
                if isinstance(relation, bool):
                    return relation
            return relation.stored(into)
        if kind == "call":
            return self.given(node, place, relation, way, read)
        return False

    def binary(self, mark, place, relation, beside, read):
        old, new = relation.old, relation.new
        if mark in ("&&", "||"):
            return relation.zero()
        other = self.value(beside)
        if other is None:
            kind = self.kind(beside)
            return bool(kind) and kind[0] in ("pointer", "array") and mark in ("+", "-") and relation.equal
        if mark in COMPARES:
            if relation.compared(mark if place == 0 else TURNED[mark], other):
                if read is not None and mark not in ("==", "!="):
                    read("order", new, other)
                return True
            return read is not None and mark in ("==", "!=") and read("number", beside, relation)
        pairs = [(value, other) if place == 0 else (other, value) for value in (old, new)]
        (one, exact, _), (two, also, wrong) = joined(mark, *pairs[0]), joined(mark, *pairs[1])
        if wrong:
            return False
        equal, bits = relation.equal and exact and also, relation.bits
        if mark in ("<<", ">>") and place == 1:
            return relation.equal
        if mark == "<<":
            bits = min(32, bits + other.low)
        elif mark == ">>":
            if not relation.equal:
                if other.low != other.high or bits <= other.low:
                    return False
                bits -= other.low
        elif mark in ("/", "%"):
            if not equal:
                return False
        return Relation(bits, equal, one, two)

    def given(self, node, place, relation, way, read):
        """The same for what a function or a macro is given"""
        name = node.parts[0].value if node.parts[0].kind == "name" else None
        if place == 0 or name is None:
            return False
        if name in MACROS:
            takes = MACROS[name][0]
            wanted = takes[place - 1] if place <= len(takes) else None
            return relation.equal if wanted == "same" else wanted is not None and relation.stored(INTS[wanted])
        if name in self.types.functions:
            params = self.types.functions[name][1]
            return place <= len(params) and relation.stored(params[place - 1])
        found = self.expand(node) if name in self.types.macros else None
        if not found:
            return False
        ways = found[1][self.types.macros[name][0][place - 1]]
        for inner in ways:
            one = relation
            for at in range(len(inner) - 1, -1, -1):
                if one.same:
                    break
                one = self.step(*inner[at], one, inner[:at], None)
                if isinstance(one, bool):
                    break
            if one is True or not isinstance(one, bool) and one.same:
                continue
            if one is False or len(ways) > 1:
                return False
            return one
        return True

    # ---- the changes ----

    def put(self, statement, way, node):
        """'node' in the place at the end of the way, with the parentheses it needs there and no others"""
        inner = bare(node)
        if way:
            outer, at = way[-1]
            if outer.kind == "paren" and inner.kind in ("name", "number", "member", "call", "index"):
                return self.put(statement, way[:-1], inner)
            outer.parts[at] = placed(outer, at, inner)
        else:
            top, at = statement
            old = top.expressions[at]
            top.expressions[at] = inner
            if top.kind == "declare":
                top.names = [(name, stars, inner if value is old else value) for name, stars, value in top.names]
        self.values = {}
        self.expanded = {}
        self.unit.changed = True
        return True


def placed(outer, at, inner):
    """An expression as a part of another: in parentheses where C, or who reads it, needs them"""
    needs = False
    if inner.kind in ("binary", "ternary", "assign"):
        if outer.kind == "binary":
            if inner.kind != "binary":
                needs = True
            else:
                mine, its = BINARY[inner.value], BINARY[outer.value]
                plain = its <= BINARY["=="] and mine > its and mine >= BINARY["+"] and outer.value not in ("|", "^") or outer.value in ("&&", "||") \
                    and mine >= BINARY["=="] or outer.value in ("+", "-") and mine == BINARY["*"]
                chain = mine == its and (at == 0 and outer.value in ("+", "-", "*", "&", "|", "^") or outer.value in ("&&", "||"))
                compared = outer.value in COMPARES and mine > BINARY["<<"]
                needs = not (plain or chain or compared)
        elif outer.kind in ("unary", "cast", "postfix", "member"):
            needs = True
        elif outer.kind == "index":
            needs = at == 0
        elif outer.kind == "ternary":
            needs = inner.kind != "binary"
        elif outer.kind == "call":
            needs = at == 0
    elif inner.kind in ("unary", "cast"):
        needs = outer.kind in ("member", "postfix") or outer.kind in ("index", "call") and at == 0
    return Expression("paren", None, [inner], 0, 0) if needs else inner


def places_of(top):
    """(a node of an expression, the way to it)"""
    waiting = [(top, [])]
    while waiting:
        node, way = waiting.pop()
        yield node, way
        waiting += [(part, way + [(node, at)]) for at, part in enumerate(node.parts)]


def low_mask(node):
    """How many low bits a mask keeps ("x & 0xFFu"), or None"""
    if node.kind == "binary" and node.value == "&" and bare(node.parts[1]).kind == "number":
        number = int(bare(node.parts[1]).value.rstrip("uUlL"), 0)
        if number and not number & number + 1:
            return number.bit_length()
    return None


def alike(body, node):
    """"(uint16_t)a == (uint16_t)b" of two that differ in no more than their low 16 bits is "a == b"; whether it was"""
    sides = [bare(part) for part in node.parts]
    if any(side.kind != "cast" for side in sides) or sides[0].value != sides[1].value:
        return False
    kind, values = body.types.kind(sides[0].value), [body.value(side.parts[0]) for side in sides]
    if kind is None or kind[0] != "int" or kind[1] >= 32 or None in values or values[0].signed != values[1].signed \
            or max(value.high for value in values) - min(value.low for value in values) >= 1 << kind[1]:
        return False
    node.parts = [placed(node, at, bare(side.parts[0])) for at, side in enumerate(sides)]
    body.values, body.expanded, body.unit.changed = {}, {}, True
    return True


def counted(node):
    """A sum of its unsigned constants as signed ones, or None where it has none"""
    done = []

    def visit(node):
        if node.kind == "number" and "u" in node.value:
            done.append(node)
            return Expression("number", node.value.rstrip("uU"), [], 0, 0)
        if node.kind == "paren" or node.kind == "binary" and node.value in ("+", "-"):
            return Expression(node.kind, node.value, [visit(part) for part in node.parts], 0, 0)
        return node
    made = visit(node)
    return made if done else None


def dropped(body):
    """The casts and the masks of a function that change nothing, gone; how many"""
    count = Counter()
    again = True
    while again:
        again = False
        for statement, top, at in list(body.tops()):
            if statement.kind == "case":
                continue
            found = True
            while found:
                found = False
                for node, way in places_of(statement.expressions[at]):
                    if node.kind == "binary" and node.value in ("==", "!="):
                        found = again = alike(body, node)
                        if found:
                            count["pairs"] += 2
                            break
                    if node.kind == "cast":
                        kind, inner = body.types.kind(node.value), body.value(node.parts[0])
                        if inner is None or kind is None or kind[0] != "int" or kind[1] > 32:
                            continue
                        old, exact = cut(inner, kind)
                        relation = Relation(kind[1], exact, old, inner)
                        what = node.value
                    else:
                        bits = low_mask(node)
                        inner = body.value(node.parts[0]) if bits else None
                        if inner is None:
                            continue
                        old, exact, _ = joined("&", inner, body.value(node.parts[1]))
                        relation = Relation(min(bits, 32), 0 <= inner.low and inner.high < 1 << bits, old, inner)
                        # (which byte of a value goes into another one is worth saying: only one that is stored so)
                        if not relation.equal and any(outer.kind not in ("paren", "assign", "call", "cast") or outer.kind == "assign"
                                                      and outer.value != "=" for outer, _ in way):
                            continue
                        what = "mask"
                    kept = node.parts[0]
                    if not body.same((statement, at), way, relation):
                        # ("(int8_t)(count - 1u)" is "count - 1" where no count gets there)
                        kept = counted(node.parts[0]) if node.kind == "cast" and kind[2] else None
                        inner = kept and body.value(kept)
                        if not inner or not body.same((statement, at), way, Relation(kind[1], False, old, inner)):
                            continue
                    body.put((statement, at), way, kept)
                    count[what] += 1
                    found = again = True
                    break
    return count


# ---- the types ----

CAST, NEAR = 4, 1    # what a cast costs the reader, and two variables one of which is given to the other, of two types


class Places:
    """Where a function reads and writes what has a type of its own: 'found' {what: [(statement, which expression, way,
    node)]}; 'keys' {id of such a node: what}; 'loose': what is also used as no number (an array handed to a function), whose
    type stays; 'pairs': what is of one type with another, a variable whose address a function takes and what that
    function's parameter points at"""

    def __init__(self, body):
        self.found, self.keys, self.loose, self.pairs = defaultdict(list), {}, set(), []
        types, self.body = body.types, body
        for statement, top, at in body.tops():
            for node, way in places_of(top):
                if node.kind == "call" and node.parts[0].kind == "name" and node.parts[0].value in types.functions:
                    self.add(("result", node.parts[0].value), statement, at, way, node)
                if node.kind not in ("name", "member"):
                    continue
                key, number = self.of(node)
                if key is None:
                    continue
                outer = without_parens(way)
                parent, place = outer[-1] if outer else (None, 0)
                called = parent.parts[0].value if parent is not None and parent.kind == "call" \
                    and parent.parts[0].kind == "name" and place else None
                if called in ("ACROSS16", "ADDRESS"):
                    continue                   # (its place alone)
                if number:
                    if parent is not None and parent.kind == "unary" and parent.value == "&":
                        self.handed(key, outer[:-1])
                    else:
                        self.add(key, statement, at, way, node)
                elif parent is not None and (parent.kind == "index" and place == 0 or parent.kind == "unary"
                                             and parent.value == "*" or called == "ELEMENT" and place == 1):
                    self.add(key, statement, at, outer[:-1], parent)
                elif key[0] == "to" and called:
                    self.handed(key, outer)
                elif not (parent is not None and parent.kind == "call" and place == 0):
                    self.loose.add(key)

    def add(self, key, statement, at, way, node):
        self.found[key].append((statement, at, way, node))
        self.keys[id(node)] = key

    def of(self, node):
        """(what a name or a member is, by a key; whether it is a number itself, no array and no pointer)"""
        body = self.body
        if node.kind == "name":
            kind = body.names.get(node.value)
            if kind is None:
                return (("table", node.value), False) if node.value in body.types.tables else (None, False)
            what = "to" if kind[0] == "pointer" else "local"
            return (what, body.unit.name, node.value), what == "local"
        base = body.kind(node.parts[0])
        base = base[1] if base and base[0] == "pointer" else base
        if not base or base[0] != "struct":
            return None, False
        name = node.value.lstrip("->.")
        kind = body.types.records.get(base[1], {}).get(name)
        return ("field", base[1], name), bool(kind) and kind[0] != "array"

    def handed(self, key, way):
        """The address of what 'key' is given to a function"""
        way = without_parens(way)
        node, place = way[-1] if way else (None, 0)
        name = node.parts[0].value if node is not None and node.kind == "call" and node.parts[0].kind == "name" else None
        params = self.body.types.params.get(name, ())
        if name == "ADDRESS":
            return
        if 0 < place <= len(params):
            self.pairs.append((key, ("to", name, params[place - 1])))
        else:
            self.loose.add(key)


def without_parens(way):
    way = list(way)
    while way and way[-1][0].kind == "paren":
        way.pop()
    return way


class Weight:
    """What signing something does: the casts to signed that 'go', those to unsigned that 'come' [(function, statement, at,
    way, node)], how many places read 'worse' (a comparison C makes unsigned, a bit of a number that is one of its flags),
    the constants written another way ('numbers': [(function, node, value)]), what is compared with it ('tied') and what it
    is given to, or is given ('near')"""

    def __init__(self):
        self.go, self.come, self.worse, self.numbers, self.tied, self.near = 0, [], 0, [], [], []


class Signing:
    """What is unsigned in the C and signed in the game, of its signed type"""

    def __init__(self, bodies, types, prototypes, keep):
        self.bodies, self.types = {body.unit.name: body for body in bodies}, types
        self.prototypes, self.keep = prototypes, keep
        self.lines = {}
        for number, line in enumerate(prototypes):
            found = re.search(r"(\w+)\([^()]*\);", line)
            if found:
                self.lines[found[1]] = number
        self.places, self.fields, self.tables, self.count = {}, [], [], Counter()
        for name in self.bodies:
            self.places[name] = Places(self.bodies[name])

    def run(self):
        while True:
            groups, used = self.groups()
            chosen = self.chosen(groups, used)
            touched = set()
            for root in chosen:
                touched |= self.sign(groups[root], used)
            for name in sorted(touched):
                self.count.update(dropped(self.bodies[name]))
                self.places[name] = Places(self.bodies[name])
            if not chosen:
                return

    def groups(self):
        """({one of them: what is of one type}, {what: the functions that have it})"""
        used, parent = defaultdict(set), {}

        def root(key):
            while key in parent:
                key = parent[key]
            return key
        for name, places in self.places.items():
            for key in [*places.found, *places.loose, *(key for pair in places.pairs for key in pair)]:
                used[key].add(name)
            for one, other in places.pairs:
                one, other = root(one), root(other)
                if one != other:
                    parent[one] = other
        groups = defaultdict(set)
        for key in used:
            groups[root(key)].add(key)
        return groups, used

    def kind(self, key):
        """The type of what a key is of, or None"""
        what, owner, *name = key
        if what == "field":
            kind = self.types.records[owner].get(name[0])
        elif what == "result":
            kind = self.types.functions[owner][0]
        elif what == "table":
            kind = self.types.kind(re.match(r"\(\(const (\w+)", self.types.macros[owner][1])[1])
        else:
            kind = self.bodies[owner].names.get(name[0]) if owner in self.bodies else None
        return kind[1] if kind and (kind[0] == "array" or kind[0] == "pointer" and what == "to") else kind

    def chosen(self, groups, used):
        """The groups that are best signed, together"""
        gains, costs, near, of = {}, {}, defaultdict(list), {key: root for root, keys in groups.items() for key in keys}
        weights = {}
        for root, keys in groups.items():
            weight = self.weigh(keys, used, True)
            if weight is not None:
                weights[root] = weight
        for root, weight in weights.items():
            gain = CAST * (weight.go - len(weight.come) - weight.worse)
            for others, cost in ((weight.tied, CAST), (weight.near, NEAR)):
                for key in others:
                    other = of.get(key)
                    if other == root:
                        continue
                    if other in weights:
                        near[root].append((other, cost))
                        near[other].append((root, cost))
                    elif cost == CAST or other is None or not (self.kind(key) or ("", 0, False))[-1]:
                        gain -= cost
                    else:
                        gain += cost
            gains[root], costs[root] = max(gain, 0), max(-gain, 0)
        near = {node: near.get(node, ()) for node in gains}
        return best(gains, costs, near, str)

    def weigh(self, keys, used, ties=False):
        """The Weight of signing what 'keys' are, or None where that cannot be; 'ties': "a == b" of two that could be signed
        both is no cast that comes yet"""
        kinds = {self.kind(key) for key in keys}
        if len(kinds) != 1 or not kinds <= {INTS["uint8_t"], INTS["uint16_t"]}:
            return None
        for key in keys:
            if key[0] in ("to", "result", "local") and key[1] not in self.bodies or key[1:] in self.keep \
                    or key[0] == "to" and key[2] in self.types.constant[key[1]] \
                    or any(key in self.places[name].loose for name in used[key]):
                return None
        (_, bits, _), = kinds
        weight = Weight()
        for key in keys:
            for name in used[key]:
                for place in self.places[name].found.get(key, ()):
                    if not self.read(self.bodies[name], self.places[name], place, ("int", bits, True), weight, ties):
                        return None
        return weight

    def read(self, body, places, place, kind, weight, ties):
        """Puts in 'weight' what a place that has it does; False where it cannot be signed for it"""
        statement, at, way, node = place
        old, bits, name = body.value(node), kind[1], body.unit.name
        relation = Relation(bits, False, old, cut(old, kind)[0])
        way = without_parens(way)
        parent, part = way[-1] if way else (None, 0)
        if parent is None and statement.kind == "expression":
            return True
        written = part == 0 and parent is not None and (
            parent.kind == "assign" or parent.kind in ("unary", "postfix") and parent.value in ("++", "--"))
        if written:
            if parent.kind == "assign":
                mark, given = parent.value, bare(parent.parts[1])
                if given.kind == "number":
                    value = cut(body.value(given), kind)[0].low
                    weight.worse += bits == 8 and (value < -1 or mark in ("&=", "|=", "^=")) and mark not in ("+=", "-=")
                if given.kind == "binary" and given.value == "|" and bare(given.parts[0]).kind == "binary" \
                        and bare(given.parts[0]).value == "<<":
                    weight.worse += 1          # (two values side by side: no number with a sign)
                if mark != "=":
                    left = body.binary(mark[:-1], 0, relation, given, None)
                    if left is False or left is not True and not left.stored(kind):
                        return False
                elif id(given) in places.keys:
                    weight.near.append(places.keys[id(given)])
            way.pop()
            if not way and statement.kind == "expression":
                return True
            relation = Relation(bits, False, of_type(("int", bits, False)), of_type(kind))
            parent, part = way[-1] if way else (None, 0)
        weight.go += parent is not None and parent.kind == "cast" and self.types.kind(parent.value) == kind
        # ("x >> 15 ? 0u - x : x" asks for its sign too)
        weight.go += parent is not None and parent.kind == "binary" and parent.value == ">>" and part == 0 \
            and bare(parent.parts[1]).value.rstrip("uU") == str(bits - 1) and len(way) > 1 and way[-2][0].kind == "ternary"
        weight.near += self.given(body, places, statement, at, parent, part)
        weight.worse += bits == 8 and parent is not None and parent.kind == "binary" and parent.value in ("&", "|", "^")
        numbers, tied, worse = [], [], []

        def said(what, *more):
            if what == "order":
                new, other = more
                worse.append(new.low < 0 and not other.signed and other.low == other.high)
                return True
            beside, there = bare(more[0]), more[1]
            if not there.new.signed or any(value.high - value.low >= 1 << there.bits for value in (there.old, there.new)):
                return False
            if beside.kind == "number":
                known, size = body.value(beside).low, 1 << there.bits
                value = known - (known - there.new.low) // size * size
                if not there.old.low <= known <= there.old.high or value > there.new.high:
                    return False
                numbers.append((name, beside, value))
                return True
            other = places.keys.get(id(beside))
            if not ties or other is None or self.kind(other) != ("int", bits, False) or there.bits != bits:
                return False
            tied.append(other)
            return True
        if body.same((statement, at), way, relation, said):
            weight.numbers += numbers
            weight.tied += tied
            weight.worse += any(worse) + sum(bits == 8 and value < -1 for _, _, value in numbers)
            return True
        if written:
            return False
        weight.come.append((name, statement, at, place[2], node))
        return True

    @staticmethod
    def given(body, places, statement, at, parent, part):
        """What takes the value of a place as it is"""
        if parent is None and statement.kind == "return":
            return [("result", body.unit.name)]
        if parent is None and statement.kind == "declare":
            return [("local", body.unit.name, [name for name in statement.names if name[2] is not None][at][0])]
        if parent is not None and parent.kind == "assign" and parent.value == "=" and part == 1:
            found = places.keys.get(id(bare(parent.parts[0])))
            return [found] if found else []
        if parent is not None and parent.kind == "call" and part and parent.parts[0].kind == "name":
            params = body.types.params.get(parent.parts[0].value, ())
            return [("local", parent.parts[0].value, params[part - 1])] if part <= len(params) else []
        return []

    # ---- the change ----

    def sign(self, keys, used):
        """Gives what 'keys' are its signed type; the functions that changed"""
        weight = self.weigh(keys, used)
        if weight is None:
            return set()
        names = set().union(*(used[key] for key in keys))
        for name, statement, at, way, node in weight.come:
            body = self.bodies[name]
            unsigned = next(word for word in SIGNED if INTS[word] == self.kind(next(iter(keys))))
            body.put((statement, at), way, Expression("cast", unsigned, [node], 0, 0))
        for _, node, value in weight.numbers:
            node.value = number(value)
        beside = [(name, *place) for key in keys for name in used[key] for place in self.places[name].found.get(key, ())]
        for key in keys:
            self.count[key[0]] += 1
            self.declare(key)
            names.add(key[1]) if key[0] in ("local", "to", "result") else None
        if any(key[0] == "result" for key in keys) or any(key[0] == "to" for key in keys):
            names |= {name for key in keys for name in used[key]}
        for name in names:
            self.bodies[name].unit.changed = True
            self.bodies[name].settle()
        for name, statement, at, way, node in beside:
            self.constants(self.bodies[name], statement, at, without_parens(way), node)
        for name in names:
            self.bodies[name].settle()
        return names

    def declare(self, key):
        what, owner, *name = key
        types = self.types
        kind = self.kind(key)
        old = next(word for word in SIGNED if INTS[word] == kind)
        new, kind = SIGNED[old], INTS[SIGNED[old]]
        if what == "field":
            types.records[owner][name[0]] = ("array", kind) if types.records[owner][name[0]][0] == "array" else kind
            self.fields.append((owner, name[0], old, new))
            return
        if what == "table":
            types.macros[owner] = None, types.macros[owner][1].replace(old, new)
            types.trees.pop(owner, None)
            self.tables.append((owner, new))
            return
        body = self.bodies[owner]
        function = body.function
        params = [param[2] for param in function.params]
        if what == "result":
            types.functions[owner] = kind, types.functions[owner][1]
            function.type = new
            self.head(body.unit, rf"^(\W*){old} (?={owner}\()", rf"\1{new} ")
        elif name[0] in params:
            at = params.index(name[0])
            stars = function.params[at][1]
            types.functions[owner][1][at] = ("pointer", kind) if stars else kind
            function.params[at] = (new, *function.params[at][1:])
            self.head(body.unit, rf"\b{old} (?={re.escape('*' * stars)}{name[0]}\b)", f"{new} ")
        else:
            redeclared(function.body, name[0], new)

    def head(self, unit, old, new):
        """The function's first line, and its prototype"""
        before, line = unit.head.rstrip("\n").rpartition("\n")[::2]
        place = self.lines[unit.name]
        made, count = re.subn(old, new, line)
        if count != 1 or line + ";" not in self.prototypes[place]:
            raise SystemExit(f"casts: {unit.name}: its first line is not as its prototype: {line}")
        unit.head = unit.head.replace(line + "\n", made + "\n")
        self.prototypes[place] = self.prototypes[place].replace(line + ";", made + ";")

    @staticmethod
    def constants(body, statement, at, way, node):
        """The numbers beside a place that is signed now, as numbers of its own type"""
        parent, part = way[-1] if way else (None, 0)
        if parent is None or parent.kind not in ("assign", "binary"):
            return
        beside, bits = bare(parent.parts[1 - part]), body.kind(node)[1]
        if beside.kind != "number" or parent.kind == "assign" and part:
            return
        value = body.value(beside)
        if parent.kind == "assign":
            if parent.value not in ("=", "+=", "-="):
                return
            new = cut(value, ("int", bits, True))[0].low
            if parent.value != "=" and new < 0:
                parent.value, new = "-=" if parent.value == "+=" else "+=", -new
        elif parent.value in COMPARES and value.high <= MOST:
            new = value.low
            relation = Relation(32, True, value, Value(True, new, new))
            if "u" not in beside.value or not body.same((statement, at), way[:-1] + [(parent, 1 - part)], relation):
                return
        else:
            return
        beside.value = number(new)
        body.values = {}


def number(value):
    """A number as the C has a signed one"""
    return f"{'-' if value < 0 else ''}{f'0x{abs(value):X}' if abs(value) > 9 else abs(value)}"


def redeclared(statements, name, kind):
    """A local variable's declaration, of another type: with the others of that type beside it, in the order they had"""
    for place, statement in enumerate(statements):
        if statement.kind == "declare" and any(one[0] == name for one in statement.names):
            at = [one[0] for one in statement.names].index(name)
            parts = [statement.names[:at], [statement.names[at]], statement.names[at + 1:]]
            value = parts[1][0][2]
            if value is not None and bare(value).kind == "number":
                bare(value).value = bare(value).value.rstrip("uU")
            if all(plain(one[2]) for one in statement.names):
                parts = [parts[0] + parts[2], parts[1]]
            made = []
            for number, names in enumerate(parts):
                if names:
                    new = Statement("declare", statement.start)
                    new.type, new.names = kind if number == 1 else statement.type, names
                    new.expressions = [one[2] for one in names if one[2] is not None]
                    made.append(new)
            statements[place:place + 1] = made
            return True
        if redeclared(statement.body, name, kind) or redeclared(statement.other, name, kind):
            return True
    return False


def plain(value):
    return value is None or bare(value).kind == "number" or bare(value).kind == "name" and bare(value).value == "NULL"


def together(statements, order):
    """Declarations of a type that follow one another as one, where nothing in them depends on another; the lines as long
    as they were at most"""
    done = []
    for statement in statements:
        statement.body, statement.other = together(statement.body, order), together(statement.other, order)
        if statement.kind == "declare" and all(plain(one[2]) for one in statement.names):
            for before in reversed(done):
                if before.kind != "declare" or not all(plain(one[2]) for one in before.names):
                    break
                if before.type == statement.type and not before.type.startswith(("struct", "const")):
                    before.names = sorted(before.names + statement.names, key=lambda one: order.get(one[0], 0))
                    before.expressions = [one[2] for one in before.names if one[2] is not None]
                    break
            else:
                done.append(statement)
                continue
            if before.type != statement.type or statement.names[0] not in before.names:
                done.append(statement)
            continue
        done.append(statement)
    return done


# ---- said plainly ----

def plainly(body):
    """What reads better once the types are right, and is the same: "x >> 15 ? 0u - x : x" of a signed x, "(x >> 8) < 0",
    and the top bit of a byte that is no number with a sign, "(int8_t)flags < 0"; how many"""
    count = Counter()
    for statement, top, at in list(body.tops()):
        if statement.kind == "case":
            continue
        again = True
        while again:
            again = False
            for node, way in places_of(statement.expressions[at]):
                made, what = plainer(body, node), None
                if made is None:
                    continue
                made, what, relation = made
                if relation is None or body.same((statement, at), way, relation):
                    body.put((statement, at), way, made)
                    count[what] += 1
                    again = True
                    break
    return count


def between(body, mark, cast, limit):
    """"(uint8_t)(x - 3u) < 4u" as "x >= 3u && x < 7u": which numbers of its type a variable has where a comparison of its sum
    with a constant holds; None where that is no stretch of them, or all but one"""
    kind, inner = body.types.kind(cast.value), bare(cast.parts[0])
    if inner.kind != "binary" or inner.value not in ("+", "-") or kind[0] != "int" or kind[1] > 16:
        return None
    one, by = bare(inner.parts[0]), bare(inner.parts[1])
    own = body.kind(one)
    if by.kind != "number" or own is None or own[0] != "int" or own[1] != kind[1] \
            or any(part.kind not in ("name", "member") for part in one.walk()) or own[2] and kind[2]:
        return None
    size, step = 1 << kind[1], body.value(by).low * (1 if inner.value == "+" else -1)
    least, most = (-(size >> 1), (size >> 1) - 1) if own[2] else (0, size - 1)
    low = of_type(kind).low
    tests = {"<": int.__lt__, "<=": int.__le__, ">": int.__gt__, ">=": int.__ge__, "==": int.__eq__, "!=": int.__ne__}
    if limit.low != limit.high or not low <= limit.low < low + size:
        return None
    # (where the answer turns: the sum goes past the type's end, or past the limit)
    says = [tests[mark]((number + step - low) % size + low, limit.low) for number in range(least, most + 1)]
    turns = [at for at in range(1, size) if says[at] != says[at - 1]]
    if not turns or len(turns) > 2:
        return None

    def test(what, at):
        value = number(least + at)
        return Expression("binary", what, [one, Expression("number", value if own[2] else f"{value}u", [], 0, 0)], 0, 0)
    if len(turns) == 1 and turns[0] in (1, size - 1):
        return test("==" if says[0] == (turns[0] == 1) else "!=", 0 if turns[0] == 1 else size - 1)
    if len(turns) == 1:
        return test("<" if says[0] else ">=", turns[0])
    if turns[1] == turns[0] + 1:
        return test("==" if says[turns[0]] else "!=", turns[0])
    return Expression("binary", "||", [test("<", turns[0]), test(">=", turns[1])], 0, 0) if says[0] else \
        Expression("binary", "&&", [test(">=", turns[0]), test("<", turns[1])], 0, 0)


def plainer(body, node):
    """(another way to say 'node', what for, its Relation, None where it is the same for certain), or None"""
    if node.kind != "binary":
        return None
    left, right = (bare(part) for part in node.parts)
    mark, value = node.value, body.value(left)
    if value is None or right.kind != "number":
        if mark == "-" and left.kind == "number" and value.high == 0 and "u" in left.value:
            other = body.value(right)
            if other is not None and other.low < 0:
                (new, _, wrong), old = alone("-", other), body.value(node)
                inner = Expression("paren", None, [right], 0, 0) if right.kind in ("binary", "ternary", "assign") else right
                return None if wrong else (Expression("unary", "-", [inner], 0, 0), "negated", Relation(32, False, old, new))
        return None
    zero = body.value(right).high == 0
    if mark == ">>" and left.kind == "binary" and left.value == ">>" and bare(left.parts[1]).kind == "number":
        steps = body.value(right).high + body.value(bare(left.parts[1])).high
        if steps < 32:
            return Expression("binary", ">>", [left.parts[0], Expression("number", str(steps), [], 0, 0)], 0, 0), "shifts", None
    if mark in ("<", ">=") and zero and left.kind == "binary" and left.value == ">>" and value.signed:
        return Expression("binary", mark, [left.parts[0], Expression("number", "0", [], 0, 0)], 0, 0), "sign", None
    if mark in COMPARES and left.kind == "cast" and left.value in INTS:
        made = between(body, mark, left, body.value(right))
        if made is not None:
            return made, "range", None
    if mark in ("<", ">=") and zero and left.kind == "cast" and left.value in ("int8_t", "int16_t"):
        inner = bare(left.parts[0])
        bits = body.types.kind(left.value)[1]
        if bits == 8 and inner.kind == "binary" and inner.value == ">>" and bare(inner.parts[1]).value in ("8", "8u") \
                and body.kind(bare(inner.parts[0])) == ("int", 16, False):
            inner, bits = bare(inner.parts[0]), 16
        if inner.kind in ("name", "member") and body.kind(inner) == ("int", bits, False):
            bit = Expression("binary", "&", [inner, Expression("number", f"0x{1 << bits - 1:X}u", [], 0, 0)], 0, 0)
            return Expression("binary", "!=" if mark == "<" else "==", [Expression("paren", None, [bit], 0, 0),
                              Expression("number", "0u", [], 0, 0)], 0, 0), "top bit", None
    if mark == ">>" and value.signed and value.low < 0:
        by, kind = body.value(right).high, body.kind(left)
        if kind and kind[0] == "int" and by == kind[1] - 1:
            made = Expression("binary", "<", [left, Expression("number", "0", [], 0, 0)], 0, 0)
            # (-1 or 0, and 1 or 0: the same where only being 0 counts)
            return made, "sign", Relation(1, False, Value(True, -1, 0), Value(True, 0, 1))
    return None


# ---- the program ----

def headers_of(parts, opened, prototypes, said):
    """What declares what the C names, as text"""
    texts = [file.read_text(encoding="utf-8") for file in said.get("HEADERS", ())]
    kept, pointers.STRUCT_FUNCTION = pointers.STRUCT_FUNCTION, "ram_at"    # (as write_program has them)
    lines = [*parts.named.declarations(work_ram_too=False), *parts.numbers, *parts.layouts()]
    pointers.STRUCT_FUNCTION = kept
    for name, (struct, *_) in getattr(parts, "records", {}).items():
        lines.append(f"#define {name} ((const {struct} *){name}_data)")
    return [*texts, "\n".join(lines), "\n".join(opened.structure.declarations()),
            "\n".join([*prototypes, *getattr(parts, "links", ())])]           # (ram.h's functions of links.py)


def tidy(texts, prototypes, parts, opened, said):
    """The program's C and prototypes ({entry: text}), changed; see plainer.py"""
    types = Types(headers_of(parts, opened, prototypes, said), said)
    types.tables = {name for name, found in types.macros.items() if found[0] is None
                    and re.fullmatch(rf"\(\(const u?int\d+_t \*\){name}_data\)", found[1])}
    for name in types.ranges:
        owner, _, field = name.rpartition(".")
        if name not in types.macros and field not in types.records.get(owner, {}) and not (
                " - " in name and any(name in text for text in texts.values())):
            raise SystemExit(f"casts: RANGES has {name}, and the program has none")
    bodies, before, count = {}, 0, Counter()
    for key, text in texts.items():
        unit = Unit(text)
        if not unit.same and unit.function.body:
            raise SystemExit(f"casts: {unit.name}: not written back as it was")
        bodies[key] = Body(unit, types)
        before += casts_in(bodies[key])
    for body in bodies.values():
        count.update(dropped(body))
    prototypes = list(prototypes)
    orders = {body.unit.name: {name: at for at, name in enumerate(body.names)} for body in bodies.values()}
    signing = Signing(bodies.values(), types, prototypes, said.get("KEEP", set()))
    signing.run()
    count.update({what: number for what, number in signing.count.items() if what not in ("field", "local", "to", "result", "table")})
    applied(signing, parts, opened)
    for body in bodies.values():
        count.update(plainly(body))
        if body.unit.changed:
            body.function.body = together(body.function.body, orders[body.unit.name])
    after = sum(casts_in(body) for body in bodies.values())
    print("casts:      signed now: " + ", ".join(f"{signing.count[what]} {name}" for what, name in (
        ("field", "fields"), ("table", "tables"), ("local", "variables and parameters"), ("result", "results"),
        ("to", "parameters by address"))))
    print(f"casts:      {before} before, {after} now; gone: " + ", ".join(f"{number} {what}" for what, number in count.most_common()))
    return {key: bodies[key].unit.text() if bodies[key].unit.changed else text for key, text in texts.items()}, prototypes


def applied(signing, parts, opened):
    """The fields and the tables that are signed now, in what declares them"""
    fields = defaultdict(dict)
    for owner, name, old, new in signing.fields:
        struct, *views = owner.split(".")
        if struct == STRUCT:
            opened.structure.fields[name].signed = True
        else:
            fields[struct][".".join([*views, name])] = old, new
    if fields:
        layouts = parts.layouts
        parts.layouts = lambda: signed_lines(layouts(), fields)
    tables = {item.name: item for item in parts.named.tables.values()}
    for name, new in signing.tables:
        if name in tables:
            tables[name].signed = True
        else:
            parts.records[name] = (new, *parts.records[name][1:])


def signed_lines(lines, fields):
    """The structures' declarations with those fields {structure: {"view.field": (its type, the new one)}} signed"""
    lines, struct, inside = list(lines), None, []
    done = set()
    for at in range(len(lines) - 1, -1, -1):    # (from the end: a view's name is after its fields)
        line = lines[at]
        closing, opening = re.match(r"\t+\} ?(\w*);", line), re.match(r"\t+\{$", line)
        if line == "};":
            inside = []
            struct = next(lines[up][7:] for up in range(at, -1, -1) if lines[up].startswith("struct "))
        elif closing:
            inside.append(closing[1])
        elif opening:
            inside.pop()
        else:
            field = re.match(r"(\t+)(\w+) (\w+)((?:\[\w+\])?;.*)$", line)
            path = field and ".".join([*filter(None, inside), field[3]])
            if field and path in fields.get(struct, ()):
                old, new = fields[struct][path]
                if field[2] != old:
                    raise SystemExit(f"casts: {struct}.{path} is {field[2]}, not {old}")
                lines[at] = f"{field[1]}{new} {field[3]}{field[4]}"
                done.add((struct, path))
    missing = {(struct, path) for struct, paths in fields.items() for path in paths} - done
    if missing:
        raise SystemExit(f"casts: no field {sorted(missing)[0]}")
    return lines


def casts_in(body):
    return sum(node.kind == "cast" and "*" not in node.value for _, top, _ in body.tops() for node in top.walk())
