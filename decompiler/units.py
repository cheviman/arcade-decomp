# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        units.py
Description: a number in the unit of what it counts: frames, pixels, speeds, turns
Version:     0.1.0
Created:     30-12-2026
Modified:    30-12-2026
Author:      Sebastian Toyos

A processor's listing has every number in hexadecimal, and the C has them so: "object->timer = 0x3Cu;",
"object->x_speed = -0x180;". A person writes 60 frames, and a pixel and a half: "object->timer = 60u;",
"object->x_speed = -PIXELS(3) / 2;". Which it is, the place of the number says, never the number:

  - Kinds      the game's file ('said', plain_rules/units.py) has the kinds of its places (MEASURES): the fields, the variables
               of the work RAM, the parameters and the answers that hold frames, pixels, a speed, a heading... A local variable,
               a parameter or an answer it does not name is of a kind when all it is set to, added to, compared with
               and handed as is of that kind: found by going round the program until nothing new comes.
  - Finder     what a number is by where it is: what the sum it is in is of, what it is compared with, what it is put in or
               handed as. A parameter that is one thing or another (ASKED) is what the variable set just before says. The
               numbers of a mask ("x & 0x7Fu") are bits, and stay as they are.
  - Names      the names the header has already for the values of a kind: the steps of a switch, a family of an enum.
  - Writer     the number as its kind is written: a plain decimal; one with its sign ("-16" for 0xFFF0u in 16 bits); in parts of
               a whole, by a macro of the game's header, all in integers and exact ("PIXELS(3) / 2", "TURN * 3 / 4"); a
               letter; a name; the two numbers a word holds ("(STATE_WAIT << 8) | 60u"). Left in hexadecimal: bits, colours,
               tiles, places, decimal digits in nibbles, and all whose kind nothing says.

No number changes its value. Where the new one has another type (a macro's is an int, a number with a sign too), casts.py's
Body follows both up to where they are stored or compared, and it is written only if they do the same.
"""
import re
from collections import Counter, defaultdict
from math import gcd

from . import casts
from .c_text import TYPES, Expression
from .copies import bare, number_of, said as c_of
from .leftovers import Unit
from .numbers import COMPARED, Program, bared, pointed, spelled

SUMS = {"+", "-"}
STEPS = {"=", "+=", "-="}
TOP = 1 << 32
COUNTED = ("decimal", "signed", "signed byte")
HALVES = {0xFF, 0xFF00}                 # (the masks that keep a half of a word, the number put beside it being the other)
BITS, FACTOR, INDEX = "bits", "factor", "index"
LETTER = {"letter": True}               # (a way a kind is written: see plain_rules/units.py)


def number(value, suffix):
    return Expression("number", f"{value}{suffix}", [], 0, 0)


def name(value):
    return Expression("name", value, [], 0, 0)


def binary(mark, one, other):
    return Expression("binary", mark, [one, other], 0, 0)


def paren(node):
    return Expression("paren", None, [node], 0, 0)


def suffix_of(node):
    return node.value[len(node.value.rstrip("uUlL")):]


def hexadecimal(node):
    return node.kind == "number" and node.value[:2] in ("0x", "0X")


class Measure:
    """One kind of the game's file: its name, how it is written ('written') and the places that are of it"""

    def __init__(self, said):
        self.name, self.written = said["name"], said.get("written", "decimal")
        self.places = [re.compile(one) for one in said["at"]]
        self.unit = said.get("unit", self.name)     # (kinds of one unit are added to and compared with one another)
        self.high = said.get("high", False)         # (counted in the high byte of a word, where a step is of 0x100)
        self.used = set()


class Kinds:
    """The kind of each place"""

    def __init__(self, program, said):
        self.program = program
        self.measures = [Measure(one) for one in said.get("MEASURES", ())]
        self.of_name = {}
        for one in self.measures:
            if self.of_name.setdefault(one.name, one) is not one:
                raise SystemExit(f"UNITS: {one.name} is there twice")
        self.told, self.found, self.mixed = {}, {}, {}
        self.several = Measure({"name": "one count or another", "at": ()})
        self.halves = said.get("HALVES", {})        # {a kind: that of its high byte}
        self.wholes = {high: whole for whole, high in self.halves.items()}

    def by_rule(self, place):
        """The kind the game's file has for a place, the first that says it"""
        key = pointed(place) or spelled(place)
        if key not in self.told:
            self.told[key] = None
            for one in self.measures:
                rule = next((rule for rule in one.places if rule.fullmatch(key) or rule.fullmatch(spelled(place))), None)
                if rule is not None:
                    one.used.add(rule.pattern)
                    self.told[key] = one
                    break
        return self.told[key]

    def at(self, place):
        kind = place and (self.by_rule(place) or self.found.get(place))
        return kind if kind and kind.written else None

    def of(self, look, node):
        """The kind of what an expression gives, or None"""
        node = bare(node)
        place = look.place(node) if node.kind != "binary" else None
        if place is not None:
            return self.at(place)
        if node.kind == "cast" or node.kind == "unary" and node.value in ("-", "+", "++", "--") or node.kind == "postfix":
            return self.of(look, node.parts[0])
        if node.kind == "assign":
            return self.of(look, node.parts[0])
        if node.kind == "ternary":
            return self.either(look, node.parts[1:])
        if node.kind == "binary":
            if node.value in SUMS or node.value == "|":
                return self.either(look, node.parts)
            if node.value == "&":
                return self.of(look, node.parts[0]) if number_of(node.parts[1]) is not None else None
            if node.value in ("<<", ">>"):
                inner, by = self.of(look, node.parts[0]), number_of(node.parts[1])
                if inner is None or by is None:
                    return None
                other = (self.halves if node.value == ">>" else self.wholes).get(inner.name) if by == 8 else None
                if other:
                    return self.of_name[other]
                return inner if inner.written in COUNTED or by < 4 else None
        return None

    def either(self, look, parts):
        found = [one for one in (self.of(look, part) for part in parts) if one is not None]
        return found[0] if found and len({one.unit for one in found}) == 1 else None

    def spread(self):
        """What the variables, the parameters and the answers with no kind of their own are of"""
        meetings = [(look, one, other) for look in self.program.looks.values() for one, other in look.meetings]
        while True:
            seen = defaultdict(dict)
            for look, one, other in meetings:
                for side, beside in ((one, other), (other, one)):
                    place = side if isinstance(side, tuple) else None
                    if place is None and bared(side).kind in ("name", "call"):
                        place = look.place(side)
                    if place is None or place[0] not in ("var", "answer") or place in self.mixed or self.by_rule(place):
                        continue
                    kind = self.at(beside) if isinstance(beside, tuple) else self.of(look, beside)
                    if kind is not None:
                        seen[place].setdefault(kind.unit, kind)
            changed = False
            for place, kinds in seen.items():
                if len(kinds) > 1 and all(one.written == "decimal" for one in kinds.values()):
                    if self.found.get(place) is not self.several:
                        self.found[place], changed = self.several, True
                elif len(kinds) > 1:
                    self.mixed[place] = sorted(kinds)
                    changed |= self.found.pop(place, None) is not None
                elif place not in self.found:
                    self.found[place], = kinds.values()
                    changed = True
            if not changed:
                return


def meetings_of(look):
    """The pairs of things that are of one kind in a function: [(an expression or a place, another)]"""
    found = []
    for statement in look.unit.statements():
        if statement.kind == "declare":
            found += [(("var", look.name, one), value) for one, _, value in statement.names if value is not None]
        elif statement.kind == "return" and statement.expressions:
            found.append((("answer", look.name), statement.expressions[0]))
        for whole in statement.expressions:
            for node in whole.walk():
                if node.kind == "assign" and node.value in STEPS or node.kind == "binary" and node.value in COMPARED | SUMS:
                    found.append(tuple(node.parts))
                elif node.kind == "ternary":
                    found.append(tuple(node.parts[1:]))
                elif node.kind == "call" and node.parts[0].kind == "name":
                    called = node.parts[0].value
                    taken = look.program.params.get(called, ())
                    if len(taken) == len(node.parts) - 1:
                        found += [(("var", called, one), part) for one, part in zip(taken, node.parts[1:])]
    return found


class Finder:
    """What each number of a function is, by where it is"""

    def __init__(self, look, kinds, asked):
        self.look, self.kinds, self.asked = look, kinds, asked
        self.switches = {}
        for statement in look.unit.statements():
            if statement.kind == "switch":
                for inner in statement.body[0].body:
                    self.switches[id(inner)] = statement

    def of(self, statement, at, way):
        """(the kind of the number at the end of a way: a Measure, BITS, FACTOR, INDEX or None; the place that says so)"""
        self.high = False                           # (true for one put in the high byte of a word that keeps its low one)
        for up in range(len(way) - 1, -1, -1):
            outer, place = way[up]
            beside = outer.parts[1 - place] if outer.kind in ("binary", "assign") else None
            if outer.kind == "paren" or outer.kind == "cast" and outer.value in TYPES or \
                    outer.kind == "unary" and outer.value in ("-", "+"):
                continue
            if outer.kind == "unary":
                return (BITS, None) if outer.value == "~" else (None, outer.value)
            if outer.kind == "ternary" and place:
                kind = self.kinds.of(self.look, outer.parts[3 - place])
                if kind is not None:
                    return kind, None
                continue
            if outer.kind == "binary":
                mark = outer.value
                if mark in SUMS:
                    kind = self.kinds.of(self.look, beside)
                    if kind is not None and mark == "+" and kind.written == LETTER:     # (what turns it into something else)
                        return None, c_of(beside)
                    if kind is not None:
                        goes, why = self.of(statement, at, way[:up])
                        left = kind.written != LETTER and isinstance(goes, Measure) and goes.written == "hexadecimal"
                        return (goes, why) if left else (kind, None)
                    continue
                if mark in COMPARED:
                    return self.kinds.of(self.look, beside), c_of(beside)
                if mark == "|" and (number_of(beside) is None):
                    kept = bare(beside)
                    if kept.kind == "binary" and kept.value == "&" and mask_of(kept.parts[1]) in HALVES:
                        self.high = mask_of(kept.parts[1]) == 0xFF
                        continue
                    if self.flag(kept):
                        kind, why = self.of(statement, at, way[:up])
                        return (kind, why) if isinstance(kind, Measure) else (BITS, why)
                    kind, why = self.of(statement, at, way[:up])
                    return (kind, why) if isinstance(kind, Measure) and isinstance(kind.written, tuple) else (BITS, why)
                if mark in ("&", "|", "^"):
                    return BITS, None
                if mark in ("*", "/", "%"):
                    return (FACTOR, None) if place or mark == "*" else (None, mark)
                if mark in ("<<", ">>"):
                    if place:
                        return FACTOR, None
                    if number_of(beside) == 8 and mark == "<<":
                        kind, why = self.of(statement, at, way[:up])
                        high = self.kinds.halves.get(kind.name) if isinstance(kind, Measure) else None
                        return self.kinds.of_name[high] if high else None, why
                return None, mark
            if outer.kind == "assign":
                if place == 0:
                    return None, None
                if outer.value in STEPS:
                    kind = self.kinds.of(self.look, outer.parts[0])
                    self.high |= kind is not None and kind.high and outer.value != "="
                    return kind, c_of(outer.parts[0])
                return (FACTOR if outer.value in ("*=", "/=", "%=", "<<=", ">>=") else BITS), None
            if outer.kind == "index":
                return (INDEX, None) if place else (None, None)
            if outer.kind == "call" and outer.parts[0].kind == "name" and place:
                called, taken = outer.parts[0].value, self.look.program.params.get(outer.parts[0].value, ())
                one = ("var", called, taken[place - 1] if place <= len(taken) else str(place))
                return self.asked_for(statement, spelled(one)) or self.kinds.at(one), spelled(one)
            return None, outer.kind
        if statement.kind == "return":
            return self.kinds.at(("answer", self.look.name)), "return"
        if statement.kind == "declare":
            one = [one for one, _, value in statement.names if value is not None][at]
            return self.kinds.at(("var", self.look.name, one)), one
        if statement.kind == "case" and id(statement) in self.switches:
            kind = self.kinds.of(self.look, self.switches[id(statement)].expressions[0])
            return kind or (INDEX if (number_of(statement.expressions[0]) or 0x100) < 0x40 else None), "case"
        return None, statement.kind

    def asked_for(self, statement, param):
        """The kind of what a function is handed, where a variable set just before says what it is asked for"""
        if param not in self.asked:
            return None
        variable, meanings = self.asked[param]
        around, _ = self.look.above[id(statement)]
        at = next(number for number, one in enumerate(around) if one is statement)
        for before in reversed(around[:at]):
            node = before.expressions[0] if before.kind == "expression" else None
            if node is None or any(inner.kind == "call" for inner in node.walk()):
                return None
            if node.kind == "assign" and c_of(node.parts[0]) == variable:
                meaning = meanings.get(c_of(node.parts[1]))
                return self.kinds.of_name[meaning] if meaning else None
        return None

    @staticmethod
    def flag(node):
        """True for a flag by its name, or a choice of it: what is beside it is a number of its own"""
        node = bare(node)
        if node.kind == "ternary":
            return all(Finder.flag(part) or number_of(part) == 0 for part in node.parts[1:])
        return node.kind == "name" and node.value.isupper()


def mask_of(node):
    """The bits a mask keeps of a word, or None"""
    node = bare(node)
    if node.kind == "unary" and node.value == "~":
        inner = number_of(node.parts[0])
        return None if inner is None else ~inner & 0xFFFF
    return number_of(node)


class Names:
    """The names the header has for the values of a kind: those that start the same, or the steps of a switch"""

    def __init__(self, program, values):
        self.program, self.values = program, values    # ({a name of the header: its value})
        self.steps, self.reached = {}, {}
        for one in program.dispatchers:
            found = {}
            for label, _ in one.labels:
                if label.kind == "name" and label.value in values:
                    found.setdefault(values[label.value], label.value)
            self.steps.setdefault(one.function, found)

    def under(self, function):
        """The functions that a switch's own function comes to"""
        if function not in self.reached:
            if function not in self.steps:
                raise SystemExit(f"UNITS: {function} has no switch of steps")
            seen, waiting = set(), [function]
            while waiting:
                one = waiting.pop()
                if one not in seen and one in self.program.looks:
                    seen.add(one)
                    waiting += [called for called, _ in self.program.looks[one].calls]
            self.reached[function] = seen
        return self.reached[function]

    def of(self, how, function, value):
        """The name of a value, or None"""
        if "starts" in how:
            return next((one for one, its in self.values.items() if its == value and one.startswith(how["starts"])), None)
        whose = how["steps"]
        if len(whose) > 1:
            whose = [one for one in whose if function in self.under(one)]
        return self.steps[whose[0]].get(value) if len(whose) == 1 and whose[0] in self.steps else None


class Writer:
    """The numbers of a function as their kinds are written"""

    def __init__(self, look, body, kinds, names, said):
        self.look, self.body, self.kinds, self.names = look, body, kinds, names
        self.finder = Finder(look, kinds, said.get("ASKED", {}))
        self.wholes = said.get("WHOLES", {})
        self.count, self.left, self.why = Counter(), Counter(), defaultdict(list)

    def run(self):
        sites = [((statement, at), way, node) for statement, top, at in self.body.tops()
                 for node, way in casts.places_of(top) if node.kind == "number"]
        found = [(site, *self.finder.of(site[0][0], site[0][1], site[1]), self.finder.high) for site in sites]
        for (statement, way, node), kind, why, high in found:
            self.write(statement, way, node, kind, why, high)

    def leave(self, node, reason, why=None):
        if hexadecimal(node):
            self.left[reason] += 1
            self.why[reason].append((self.look.name, node.value, why))

    def write(self, statement, way, node, kind, why, high):
        value, suffix = number_of(node), suffix_of(node)
        if kind in (FACTOR, INDEX):
            if value >= 0x100 and not value & value - 1:
                self.leave(node, f"a power of two as a {kind}", why)
            elif hexadecimal(node):
                self.put(statement, way, node, number(value, suffix), kind)
            return
        if not isinstance(kind, Measure):
            self.leave(node, kind or "nothing says of what", why)
            return
        how = kind.written
        if how == "hexadecimal" or value in (0xFFFF, 0x7FFF):
            self.leave(node, kind.name if how == "hexadecimal" else "the most a word holds", why)
            return
        less = bool(way) and way[-1][0].kind == "unary" and way[-1][0].value == "-"
        summed = any(outer.kind == "binary" and outer.value in SUMS for outer, _ in way)
        if isinstance(how, (tuple, dict)) and (less or summed) and "letter" not in how:
            added = all(outer.kind != "binary" or outer.value != "-" or not place for outer, place in way)
            if not hexadecimal(node):
                return
            new = number(value, suffix) if "flag" in how and value < 0x80 and added and not less else None
        elif isinstance(how, tuple):
            new = self.pair(value, suffix, how)
        elif isinstance(how, dict):
            new = self.one(value, suffix, how)
        elif how in self.wholes:
            new = self.parts(self.signed(statement, way, -value if less else value, how), self.wholes[how])
            if new is None and hexadecimal(node):
                new = self.plain(-value if less else value, suffix)
        elif not hexadecimal(node):
            return
        elif high:
            new = None if value & 0xFF else binary("<<", number(value >> 8, suffix), number(8, ""))
            new = Expression("unary", "-", [paren(new)], 0, 0) if new and less else new
        else:
            new = self.plain(-value if less else self.signed(statement, way, value, how), suffix)
        negative = value >= 0x8000 and isinstance(how, str) and not high    # (in a place that does not say so: read as it is)
        if new is None or negative and self.worth(new).low == value:
            self.leave(node, f"{kind.name}: as it is", why)
            return
        self.put(statement, way[:-1] if less else way, node, new, kind.name)

    @staticmethod
    def plain(value, suffix):
        if value >= 0:
            return number(value, suffix)
        return Expression("unary", "-", [number(-value, "")], 0, 0)

    def signed(self, statement, way, value, how):
        """A number as one with its sign, where the place it goes to is as wide as its top bit says"""
        kind = self.goes_to(statement, way)
        if kind is None or kind[0] != "int" or value < 0:
            return value
        bits = kind[1]
        if bits == 16 or bits == 8 and how == "signed byte":
            return value - (1 << bits) if value >> bits - 1 == 1 else value
        return value

    def goes_to(self, statement, way):
        """The type of what a number alone is put in, or handed to"""
        for up in range(len(way) - 1, -1, -1):
            outer, place = way[up]
            if outer.kind == "paren" or outer.kind == "ternary" and place or outer.kind == "binary" and outer.value == "|" \
                    or outer.kind == "cast" and outer.value in TYPES:
                continue
            if outer.kind == "assign" and place and outer.value in STEPS:
                return self.body.kind(outer.parts[0])
            if outer.kind == "call" and place and outer.parts[0].kind == "name":
                _, taken = self.body.types.functions.get(outer.parts[0].value, (None, ()))
                return taken[place - 1] if place <= len(taken) else None
            return None
        if statement[0].kind == "return":
            return self.body.types.kind(self.body.function.type, self.body.function.stars)
        if statement[0].kind == "declare":
            return self.body.types.kind(statement[0].type)
        return None

    @staticmethod
    def parts(value, whole):
        """A value in parts of a whole, or None: "PIXELS(3) / 2", "TURN * 3 / 4" """
        if value == 0:
            return None
        common = gcd(value, whole["is"])
        times, by = abs(value) // common, whole["is"] // common
        if by > whole.get("least", whole["is"]):
            return None
        if whole.get("takes"):
            node = Expression("call", None, [name(whole["macro"]), number(times, "")], 0, 0)
            node = Expression("unary", "-", [node], 0, 0) if value < 0 else node
        else:
            node = name(whole["macro"])
            node = Expression("unary", "-", [node], 0, 0) if value < 0 else node
            node = binary("*", node, number(times, "")) if times > 1 else node
        return binary("/", node, number(by, "")) if by > 1 else node

    def one(self, value, suffix, how):
        """A number by its name, as a letter, with the flag its top bit is, in parts of a whole, or None"""
        if isinstance(how, str):
            node = self.parts(value, self.wholes[how]) or number(value, suffix)
            return paren(node) if node.kind == "binary" else node
        if "letter" in how:
            return Expression("text", f"'{chr(value)}'", [], 0, 0) if 0x20 < value < 0x7F and chr(value) not in "'\\" else None
        if "plain" in how:
            return number(value, suffix)
        if "bits" in how:
            return Expression("number", f"0x{value:X}{suffix}" if value > 9 else f"{value}{suffix}", [], 0, 0)
        if "flag" in how:
            if value < 0x80:
                return number(value, suffix)
            flag = name(how["flag"]) if how["flag"] else Expression("number", f"0x80{suffix}", [], 0, 0)
            return binary("|", flag, number(value - 0x80, suffix)) if value > 0x80 else flag
        found = self.names.of(how, self.look.name, value)
        return name(found) if found else number(value, suffix)

    def pair(self, value, suffix, how):
        """A word as the two numbers it holds, or None"""
        if not 0x100 <= value <= 0xFFFF:
            return None
        high, low = self.one(value >> 8, suffix, how[0]), value & 0xFF
        node = binary("<<", high, number(8, ""))
        return binary("|", paren(node), self.one(low, suffix, how[1])) if low else node

    def worth(self, node):
        """The Value of a number as it is written here: two joined by "|" are one, and casts.py has a range for them"""
        if node.kind == "text":
            return casts.Value(True, ord(node.value[1]), ord(node.value[1]))
        if node.kind == "paren":
            return self.worth(node.parts[0])
        if node.kind == "binary" and node.value == "|":
            one, other = (self.worth(part) for part in node.parts)
            both = one.low | other.low
            return casts.Value(one.signed and other.signed, both, both)
        return self.body.value(node)

    def put(self, statement, way, node, new, kind):
        """The new number in the old one's place, if the statement does the same with it"""
        if c_of(new) == node.value:
            return
        old, made = self.body.value(way_end(statement, way)), self.worth(new)
        if old is None or made is None or made.low != made.high or (made.low - old.low) % (1 << 8):
            raise SystemExit(f"UNITS: {self.look.name}: {node.value} is not {c_of(new)}")
        bits = next(bits for bits in (32, 16, 8) if (made.low - old.low) % (1 << bits) == 0)
        if not self.body.same(statement, way, casts.Relation(bits, made.low == old.low, old, made)):
            self.leave(node, f"{kind}: not the same as an int", c_of(new))
            return
        self.count[kind] += hexadecimal(node)
        self.body.put(statement, way, new)


def way_end(statement, way):
    """What is at the end of a way"""
    if way:
        outer, at = way[-1]
        return outer.parts[at]
    return statement[0].expressions[statement[1]]


def headers_of(parts, opened, prototypes, said):
    """What declares what the C names, and the macros the units are written with"""
    return casts.headers_of(parts, opened, prototypes, said) + ["\n".join(macros(said))]


def macros(said, texts=None):
    """The header's lines of the macros the units are written with: those that some text has"""
    found = []
    for whole in said.get("WHOLES", {}).values():
        if texts is not None and not any(re.search(rf"\b{whole['macro']}\b", text) for text in texts):
            continue
        found.append(f"/* {whole['says']} */")
        found.append(f"#define {whole['macro']}(n) ((n) * {whole['is']})" if whole.get("takes") else
                     f"#define {whole['macro']} {whole['is']}")
    return found


def tidy(texts, prototypes, parts, opened, said, report=print):
    """The program's C and prototypes ({entry: text}), changed; see plainer.py"""
    if not said.get("MEASURES"):
        return texts, prototypes
    headers = headers_of(parts, opened, prototypes, said)
    texts, lines = tidied(texts, casts.Types(headers, said), names_in(headers), said, report, links=getattr(parts, "links", ()))
    parts.numbers += lines
    return texts, prototypes


def names_in(headers):
    """{a name of the header's enums: its value}"""
    return {one: int(value, 0) for one, value in re.findall(r"^\t([A-Z]\w+) = (-?\w+),", "\n".join(headers), re.M)}


def tidied(texts, types, values, said, report=print, look_at=None, links=()):
    for one, value in values.items():
        types.macros.setdefault(one, (None, str(value)))
    units, keys = {}, {}
    for key, text in texts.items():
        unit = Unit(text)
        if unit.function.body is None or not unit.same:
            continue
        units[unit.name], keys[key] = unit, unit.name
    program = Program(units, {}, links)
    for look in program.looks.values():
        look.meetings = meetings_of(look)
    kinds = Kinds(program, said)
    kinds.spread()
    names = Names(program, values)
    count, left, why = Counter(), Counter(), defaultdict(list)
    for name_, look in program.looks.items():
        writer = Writer(look, casts.Body(units[name_], types), kinds, names, said)
        writer.run()
        count.update(writer.count)
        left.update(writer.left)
        for reason, sites in writer.why.items():
            why[reason] += sites
    gone = [f"{one.name} {rule.pattern}" for one in kinds.measures for rule in one.places if rule.pattern not in one.used]
    if gone:
        raise SystemExit("UNITS: rules that match nothing: " + ", ".join(gone))
    report(f"units:      {sum(count.values())} written as what they count: "
           + ", ".join(f"{number_} {what}" for what, number_ in count.most_common()))
    report(f"            {sum(left.values())} left: " + ", ".join(f"{number_} {what}" for what, number_ in left.most_common()))
    if look_at is not None:
        look_at.update(why=why, kinds=kinds, program=program)
    texts = {key: units[keys[key]].text() if key in keys and units[keys[key]].changed else text for key, text in texts.items()}
    lines = macros(said, texts.values())
    return texts, ["", *lines] if lines else []
