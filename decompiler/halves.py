# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        halves.py
Description: a variable or a parameter that carries two bytes with a meaning each, as the two of them
Version:     0.1.0
Created:     30-12-2026
Modified:    30-12-2026
Author:      Sebastian Toyos

A processor whose 16-bit register is two of 8 bits hands two things over in one: "heading = (angle << 8) | 0x30u;
set_speed(object, heading);", where the routine takes them apart at once. This pass looks at the whole program: each web of
a function's 16-bit variable (the writes some read of it has in common), each parameter, each result and each pointer to a
caller's variable is a Word, and

  - Flow      works out which of its two bytes anything reads, through whatever hands it on;
  - Choice    weighs, for all of them at once, how many times the C would put two bytes together or take them apart with
              each Word whole or in two, and takes the least there is (a minimum cut). A position, a speed or a score is
              worked out and compared whole, so it stays whole: splitting it would only cost;
  - Rewrite   writes the chosen ones as a byte each, the byte no one reads not at all;
  - Names     calls each byte what the C itself says it is: the field or the parameter it goes to, or the one it comes from.
              What nothing names is NAME_high and NAME_low, and is counted.

Three steps make room for it: a pointer through which a routine is handed one thing and leaves another is a value and a
pointer (apart); a word that is a number where it is read is that number (numbers_said); and a routine that hands back in one
byte what it was given leaves its callers with what they gave (Program.backs). And one after it: a byte every call gives
the same number for is no parameter (the_same).

What a word in memory holds is another pass's (fields.py). 'said' may have FUNCTIONS {function: [(old, new, why)]}, rules as
board_calls.py's, applied first, for what the C cannot show; NAMES {(function, variable): (high, low)}, and
WHOLE {function: (variables)}: the ones that stay as they are, each with its reason beside it.
"""
import copy
import re
from collections import Counter, deque

from . import copies, demand
from .c_text import Expression, Statement
from .board_calls import BoardCallError, Locals, Rewriting, Rule
from .copies import bare, block_of, number_of, said as c_of
from .handed import clean
from .leftovers import Unit, number, quiet

LOW, HIGH, ABOVE = 0, 1, 2
WORDS = ("uint16_t", "int16_t")
BITS = {"uint8_t": 8, "int8_t": 8, "uint16_t": 16, "int16_t": 16, "uint32_t": 32, "int32_t": 32}
NEVER = 10 ** 6                                # a cost no choice pays
ALWAYS = ("always",)                           # what is read whatever is chosen
RESULT = "return"
COMPARE = {"<", ">=", ">", "<="}


def name(value):
    return Expression("name", value, [], 0, 0)


def cast(kind, node):
    return Expression("cast", kind, [node if node.kind in ("name", "number", "call", "member", "index", "paren", "cast",
                                                          "unary") else paren(node)], 0, 0)


def paren(node):
    return node if node.kind in ("name", "number", "call", "member", "index", "paren") else Expression("paren", None, [node], 0, 0)


def binary(mark, one, other):
    return Expression("binary", mark, [one, other], 0, 0)


def called(node):
    """The name of what a call calls, or None"""
    return node.parts[0].value if node.kind == "call" and node.parts[0].kind == "name" else None


def shift_of(node, mark):
    """How far "x << n" or "x >> n" goes, or None"""
    return number_of(node.parts[1]) if node.kind == "binary" and node.value == mark else None


# ---- what a value can be ----

def mask_of(node):
    """The value of a number, or of "~" one, or None"""
    node = bare(node)
    if node.kind == "unary" and node.value == "~" and number_of(node.parts[0]) is not None:
        return ~number_of(node.parts[0]) & 0xFFFFFFFF
    return number_of(node)


class Types:
    """The types of the game's fields, tables and macros, out of the lines that declare them"""

    MEMBER = re.compile(r"^\s*(?:const )?((?:struct )?\w+) (\**)(\w+)((?:\[[^\]]*\])*);")

    def __init__(self, lines, tables):
        self.structs, self.macros = {}, {}
        self.tables = {name: ("" if signed else "u") + f"int{bits}_t" for name, (bits, signed) in tables.items()}
        open_, last = [], None
        for line in "\n".join(lines).split("\n"):
            line = re.sub(r"/\*.*?\*/", "", line).rstrip()
            found = re.match(r"^#define (\w+)\(\w+\) \(\*\((?:const )?(\w+) \*\)", line)
            if found:
                self.macros[found[1]] = found[2]
            found = re.match(r"^#define (\w+)\(\w+\) \(\((?:const )?(struct \w+) \*\)", line)
            if found:
                self.macros[found[1]] = found[2]
            text = line.strip()
            if text == "{":
                open_.append((last, {}))
            elif text.startswith("}") and open_:
                kind, fields = open_.pop()
                named = re.match(r"^\} ?(\w*)", text)[1]
                if kind and kind not in ("struct", "union"):
                    self.structs[kind] = fields
                elif named and open_:
                    inner = f"{named} in {len(self.structs)}"
                    self.structs[inner] = fields
                    open_[-1][1][named] = (inner, 0)
                elif open_:
                    open_[-1][1].update(fields)
            elif open_:
                found = self.MEMBER.match(line)
                if found:
                    open_[-1][1][found[3]] = (found[1], len(found[2]) + found[4].count("["))
            last = text

    def of(self, node, function):
        """(type, how many times it is pointed at) of an expression that is a place or a value of one, or None"""
        node = bare(node)
        kind = node.kind
        if kind == "name":
            if node.value in function.types:
                return function.types[node.value]
            if node.value == "ram":
                return "struct work_ram", 0
            return (self.tables[node.value], 1) if node.value in self.tables else None
        if kind == "member":
            base = self.of(node.parts[0], function)
            field = node.value.lstrip("->.")
            return self.structs.get(base[0], {}).get(field) if base is not None else None
        if kind == "index" or kind == "unary" and node.value == "*":
            base = self.of(node.parts[0], function)
            return (base[0], base[1] - 1) if base is not None and base[1] else None
        if kind == "unary" and node.value == "&":
            base = self.of(node.parts[0], function)
            return (base[0], base[1] + 1) if base is not None else None
        if kind == "cast":
            found = re.match(r"^(?:const )?((?:struct )?\w+) ?(\**)$", node.value)
            return (found[1], len(found[2])) if found else None
        if kind == "call":
            told = called(node)
            if told in function.program.functions:
                unit = function.program.functions[told].unit.function
                return unit.type, unit.stars
            if told in ("ELEMENT", "AFTER") and len(node.parts) == 3:
                base = self.of(node.parts[1], function)
                return None if base is None else (base[0], base[1] - (told == "ELEMENT"))
            if told in self.macros:
                return self.macros[told], int(self.macros[told].startswith("struct"))
            if told == "OBJECT_NUMBER":
                return "struct object", 1
        if kind == "binary" and node.value in ("+", "-"):
            base = self.of(node.parts[0], function)
            return base if base is not None and base[1] else None
        return None

    def most(self, node, function):
        """The most an expression's value can be, None where it is not known or it can be below 0"""
        node = bare(node)
        kind, value = node.kind, node.value
        if kind == "number":
            return number_of(node)
        if kind == "cast" and value in BITS:
            inner = self.most(node.parts[0], function)
            top = (1 << BITS[value] - (value[0] == "i")) - 1
            if value[0] == "i":
                return inner if inner is not None and inner <= top else None
            return top if inner is None else min(inner, top)
        if kind == "binary":
            one, other = (self.most(part, function) for part in node.parts)
            if value == "&":
                known = [top for top in (one, other) if top is not None]
                return min(known) if known else None
            if value in ("==", "!=", "<", ">", "<=", ">=", "&&", "||"):
                return 1
            if one is None:
                return None
            if value == ">>":
                return one >> (number_of(node.parts[1]) or 0)
            if value in ("/", "%"):
                return one
            if other is None:
                return None
            if value in ("|", "^"):
                return (1 << max(one.bit_length(), other.bit_length())) - 1
            if value == "+" and one + other < 1 << 31:
                return one + other
            if value == "*" and one * other < 1 << 31:
                return one * other
            if value == "<<" and number_of(node.parts[1]) is not None and one << number_of(node.parts[1]) < 1 << 31:
                return one << number_of(node.parts[1])
            return None
        if kind == "unary" and value == "!":
            return 1
        if kind == "ternary":
            tops = [self.most(part, function) for part in node.parts[1:]]
            return None if None in tops else max(tops)
        found = self.of(node, function)
        if found is None or found[1] or not found[0].startswith("uint"):
            return None
        return (1 << BITS[found[0]]) - 1


# ---- the program ----

class Word:
    """One 16-bit value of the program: 'key' (function, variable, which web of it), (function, RESULT), (function, "*p_x")"""

    def __init__(self, key, param=None):
        self.key, self.param = key, param      # (param: its place in the function's list)
        self.whole_cost = self.split_cost = 0
        self.names = {LOW: Counter(), HIGH: Counter()}
        self.read = set()                      # the halves something reads
        self.split = False
        self.called = {}                       # half -> the variable it is
        self.defs, self.uses = [], []          # the steps that write it, and (step, slot) of the ones that read it


class Function:
    def __init__(self, program, unit):
        self.program, self.unit, self.name = program, unit, unit.name
        self.read_types()
        self.words = {}                        # id of a name's node -> its Word
        self.webs = []
        self.firsts = {}                       # variable -> the assignment its declaration makes

    def read_types(self):
        function = self.unit.function
        self.types = {one: (kind.replace("const ", ""), stars) for kind, stars, one, *_ in function.params}
        for statement in self.unit.statements():
            for one, stars, _ in statement.names if statement.kind == "declare" else ():
                self.types[one] = (statement.type.replace("const ", ""), stars)

    def expressions(self):
        """Every (statement, expression): "uint16_t word = *p_word;" is the assignment it makes"""
        for statement in self.unit.statements():
            if statement.kind == "declare":
                for one, _, value in statement.names:
                    if value is not None and value.kind != "number":
                        yield statement, self.first(one, value)
                continue
            for node in statement.expressions:
                yield statement, node

    def lists(self):
        """{id of a statement: (the list it is in, its place there)}"""
        found = {}
        for some in [self.unit.function.body, *(one for statement in self.unit.statements()
                                                for one in (statement.body, statement.other))]:
            for place, statement in enumerate(some):
                found[id(statement)] = (some, place)
        return found

    def first(self, one, value):
        """The assignment a declaration makes, the same one each time it is asked for"""
        if one not in self.firsts:
            self.firsts[one] = Expression("assign", "=", [name(one), value], 0, 0)
        return self.firsts[one]

    def find_words(self, known, whole):
        """The webs of its 16-bit variables; the ones of 'whole' stay as they are"""
        function = self.unit.function
        for place, (kind, stars, one, *_) in enumerate(function.params):
            if kind in WORDS and stars == 1 and one.startswith("p_"):
                self.webs.append(Word((self.name, "*" + one), place))
                self.webs[-1].split_cost += NEVER * (one in whole)
        look = self.unit.look()
        look.program = known
        pointers = {word.key[1][1:]: word for word in self.webs}
        nodes = {}
        for statement, node in self.expressions():
            for part in node.walk():
                if part.kind == "name":
                    nodes.setdefault(part.value, []).append(part)
                    if part.value in pointers:
                        self.words[id(part)] = pointers[part.value]
        places = {one: place for place, (_, _, one, *_) in enumerate(function.params)}
        for one, variable in look.variables.items():
            if variable.type not in WORDS or one not in nodes:
                continue
            own = []
            for definitions, uses in look.groups(one):
                param = any(atom is look.way.entry for atom, _ in definitions)
                word = Word((self.name, one, len(own)), places[one] if param else None)
                word.defs = [atom for atom, _ in definitions]
                word.uses = [(atom, atom.events[place][2]) for atom, place in uses]
                for atom, place in definitions:
                    event = atom.events[place]
                    if len(event) > 2:
                        self.words[id(event[2])] = word
                    elif one in self.firsts and atom.statement is not None and atom.statement.kind == "declare":
                        self.words[id(self.firsts[one].parts[0])] = word
                for atom, place in uses:
                    self.words[id(atom.events[place][2].node)] = word
                own.append(word)
            # (a pointer's variable a call always writes first is read by no web that reaches the call)
            if one in whole or any(id(node) not in self.words for node in nodes[one]):
                for word in own:
                    word.split_cost += NEVER
            self.webs += own
            if one in places and not any(word.param is not None for word in own):
                self.webs.append(Word((self.name, one, len(own)), places[one]))
        self.params = {word.param: word for word in self.webs if word.param is not None}
        self.result = None
        if function.type in WORDS and not function.stars:
            self.result = Word((self.name, RESULT))
            if RESULT in whole:
                self.result.split_cost += NEVER
            self.webs.append(self.result)
        for one in set(whole) - {word.key[1].lstrip("*") for word in self.webs}:
            raise SystemExit(f"HALVES: {self.name} has no word {one}")

    def word(self, node):
        """The Word a name, "*p_x", or a call of one of the program's functions is, or None"""
        node = bare(node)
        if node.kind == "name":
            return self.words.get(id(node))
        if node.kind == "unary" and node.value == "*" and bare(node.parts[0]).kind == "name":
            return self.words.get(id(bare(node.parts[0])))
        if called(node) in self.program.functions:
            return self.program.functions[called(node)].result
        return None

    def pointed(self, node):
        """The Word a call is given the place of: "&x", or the function's own p_x"""
        node = bare(node)
        if node.kind == "unary" and node.value == "&":
            return self.words.get(id(bare(node.parts[0])))
        if node.kind == "name" and self.types.get(node.value, ("", 0))[1]:
            return self.words.get(id(node))
        return None


class Sources:
    """Where the low byte of what a function gives comes from"""

    def __init__(self, function):
        self.function = function
        self.look = look = function.unit.look()
        self.from_ = {}
        for number_, uses in look.reached.uses.items():
            for atom, place in uses:
                if atom.events[place][0] == "use":
                    self.from_.setdefault(id(atom.events[place][2].node), []).append(look.reached.definitions[number_])

    def low(self, node, backs, depth=0):
        """The place of the parameter 'node's low byte is, or None"""
        node = bare(node)
        if depth > 8:
            return None
        if node.kind == "cast" and node.value in BITS and node.value != "int8_t":
            return self.low(node.parts[0], backs, depth + 1)
        if node.kind == "binary" and node.value == "&":
            for one, other in (node.parts, node.parts[::-1]):
                if (number_of(bare(one)) or 0) & 0xFF == 0xFF:
                    return self.low(other, backs, depth + 1)
        if node.kind == "binary" and node.value == "|":
            for one, other in (node.parts, node.parts[::-1]):
                if (shift_of(bare(one), "<<") or 0) >= 8:
                    return self.low(other, backs, depth + 1)
        if called(node) in backs:
            return self.low(node.parts[1 + backs[called(node)]], backs, depth + 1)
        if node.kind != "name" or id(node) not in self.from_:
            return None
        found = set()
        for atom, place in self.from_[id(node)]:
            if atom is self.look.way.entry:
                found.add(next(at for at, one in enumerate(self.function.unit.function.params) if one[2] == node.value))
                continue
            pair = self.look.assignment(atom)
            found.add(self.low(pair[1], backs, depth + 1) if pair is not None else None)
        return found.pop() if len(found) == 1 else None


class Program:
    def __init__(self, units, types, whole):
        self.types = types
        self.functions = {}
        for one, unit in units.items():
            self.functions[one] = Function(self, unit)
        self.known = known = copies.Program([unit.text() for unit in units.values()])
        for one in set(whole) - set(units):
            raise SystemExit(f"HALVES: no function named {one}")
        for one, function in self.functions.items():
            function.find_words(known, whole.get(one, ()))
        self.find_backs()

    def find_backs(self):
        """'backs' {function: the place of the parameter whose low byte its result's always is}"""
        found = {one: function for one, function in self.functions.items() if function.result is not None}
        looks = {}
        self.backs = {}
        again = True
        while again:
            again = False
            for one, function in found.items():
                if one in self.backs:
                    continue
                if one not in looks:
                    looks[one] = Sources(function)
                places = {looks[one].low(statement.expressions[0], self.backs) for statement in function.unit.statements()
                          if statement.kind == "return" and statement.expressions}
                if len(places) == 1 and None not in places:
                    self.backs[one] = places.pop()
                    again = True
        # (only where every call gives something that is the same after it)
        for one, function in self.functions.items():
            for _, node in function.expressions():
                for part in node.walk():
                    place = self.backs.get(called(part))
                    if place is not None and not (all(
                            inner.kind in ("name", "number", "cast", "paren") for inner in part.parts[1 + place].walk())
                            and bare(part.parts[1 + place]).kind != "call"):
                        del self.backs[called(part)]

    def words(self):
        return [word for function in self.functions.values() for word in function.webs]


# ---- what is handed over in one place ----

def pointer_nodes(unit, pointer):
    """The nodes that are "*pointer" and the ones that are the pointer itself, handed on; None if it is used otherwise"""
    values, places, other = [], [], []

    def visit(node):
        if node.kind == "unary" and node.value == "*" and bare(node.parts[0]).kind == "name" \
                and bare(node.parts[0]).value == pointer:
            values.append(node)
            return
        if node.kind == "name" and node.value == pointer:
            other.append(node)
        for part in node.parts:
            if node.kind == "call" and part.kind == "name" and part.value == pointer and part is not node.parts[0]:
                places.append(part)
            else:
                visit(part)
    for statement in unit.statements():
        for node in statement.expressions:
            visit(node)
        for node in statement.other[0].expressions if statement.kind == "for" and statement.other else ():
            visit(node)
    return None if other else (values, places)


def handed_in(unit, place, known):
    """The nodes that read what a pointer to a word held when the function was called, where it always leaves something
    else there and nothing reads one or the other; or None"""
    function = unit.function
    kind, _, pointer, *rest = function.params[place]
    found = pointer_nodes(unit, pointer)
    if found is None:
        return None
    values, places = found
    kept = [(node, node.kind, node.value, node.parts) for node in values + places]
    params = function.params
    try:                                       # (as if it were a variable of the function's)
        for node in values:
            node.kind, node.value, node.parts = "name", pointer, []
        for node in places:
            node.kind, node.value, node.parts = "unary", "&", [name(pointer)]
        function.params = [(kind, 0, pointer, *rest) if at == place else one for at, one in enumerate(params)]
        look = Locals(function, None, known)
        look.look()
        entry = next(number_ for number_, (atom, at) in enumerate(look.reached.definitions)
                     if atom is look.way.entry and atom.events[at][1] == pointer)
        for atom in look.way.ends:
            state = look.reached.states[atom.index]
            for at, event in enumerate(atom.events):
                if event[0] != "use":
                    state = state & ~look.reached.masks[event[1]] | 1 << look.reached.number[atom.index, at]
            if state >> entry & 1 and atom.index in look.reached.live:
                return None
        inside = []
        for atom, at in look.reached.uses.get(entry, ()):
            event = atom.events[at]
            if event[0] == "both":
                if len(event) < 5 or known.keeps(event[3], event[4]):
                    return None
            elif look.reached.reaching[atom.index, at] != 1:
                return None
            else:
                inside.append(event[2].node)
        return inside
    finally:
        function.params = params
        for node, *was in kept:
            node.kind, node.value, node.parts = was


def apart(units, prototypes, fixed, numbers):
    """([(function, value, pointer)] of the pointers that are a value and a pointer now, the prototypes); 'numbers': the ones
    to leave as they are"""
    done = []
    while True:
        known, chosen = copies.Program([unit.text() for unit in units.values()]), {}
        for one, unit in units.items():
            if one in fixed:
                continue
            for place, (kind, stars, pointer, *_) in enumerate(unit.function.params):
                if kind == "uint16_t" and stars == 1 and pointer.startswith("p_") and (one, pointer) not in numbers \
                        and known.keeps(
                        Expression("call", None, [name(one)], 0, 0), place):
                    inside = handed_in(unit, place, known)
                    if inside:
                        chosen.setdefault(one, []).append((place, inside))
        if not chosen:
            return done, prototypes
        changed = set(chosen)
        for one, unit in units.items():        # (the calls: what the place holds, and the place)
            for statement in unit.statements():
                for node in statement.expressions:
                    for part in list(node.walk()):
                        for place, _ in reversed(chosen.get(called(part), ())):
                            given = bare(part.parts[1 + place])
                            value = copy.deepcopy(given.parts[0]) if given.kind == "unary" and given.value == "&" \
                                else Expression("unary", "*", [copy.deepcopy(given)], 0, 0)
                            part.parts.insert(1 + place, value)
                            changed.add(one)
        for one, some in chosen.items():
            unit = units[one]
            function = unit.function
            old = unit.head.rstrip("\n").rsplit("\n", 1)[-1]
            new = old
            for place, inside in reversed(some):
                pointer = function.params[place][2]
                plain = pointer[2:]
                for statement in function.body:    # ("uint16_t value = (uint16_t)*p_value;": the parameter is that variable)
                    for at, (local, stars, value) in enumerate(statement.names if statement.kind == "declare" else ()):
                        inner = bare(value) if value is not None else None
                        inner = bare(inner.parts[0]) if inner is not None and inner.kind == "cast" and inner.value == "uint16_t" \
                            else inner
                        if local == plain and statement.type == "uint16_t" and inner is not None \
                                and any(inner is node for node in inside) and len(inside) == 1:
                            del statement.names[at]
                            statement.expressions = [value for _, _, value in statement.names if value is not None]
                            break
                names = {local for statement in function.body if statement.kind == "declare" for local, _, _ in statement.names} \
                    | {param[2] for param in function.params}
                while plain in names or plain in units:
                    plain += "_in"
                for node in inside:
                    node.kind, node.value, node.parts = "name", plain, []
                function.params.insert(place, ("uint16_t", 0, plain, 0, 0))
                new = new.replace(f"uint16_t *{pointer}", f"uint16_t {plain}, uint16_t *{pointer}")
                done.append((one, plain, pointer))
            function.body = [statement for statement in function.body if statement.kind != "declare" or statement.names]
            unit.set_head(old + "\n", new + "\n")
            prototypes = [text.replace(old + ";", new + ";") for text in prototypes]
        texts = [units[one].text() for one in units]
        results, known = copies.result_types(texts), copies.Program(texts)
        for one in sorted(changed):
            unit = units[one]
            unit.function, = [Unit(unit.text()).function]
            numbers_said(unit)
            clean(unit, results, known)


def numbers_said(unit):
    """A word whose place is handed to a routine too, read where a number is all it can be, is that number"""
    if not any(part.kind == "unary" and part.value == "&" for statement in unit.statements() for node in statement.expressions
               for part in node.walk()):
        return 0
    look, done = unit.look(), 0
    placed = {event[1] for atom in look.way.atoms for event in atom.events if event[0] == "both" and len(event) > 3}
    for number_, (atom, place) in enumerate(look.reached.definitions):
        pair = look.assignment(atom)
        if pair is None or pair[0] not in placed or number_of(pair[1]) is None or look.variables[pair[0]].type not in WORDS:
            continue
        for use, at in look.reached.uses.get(number_, ()):
            event = use.events[at]
            if event[0] == "use" and look.reached.reaching[use.index, at] == 1 and copies.converted(event[2]):
                node = event[2].node
                node.kind, node.value, node.parts = "number", bare(pair[1]).value, []
                done += 1
    return done


# ---- which bytes are read ----

NOTHING = (frozenset(), frozenset(), frozenset())
ALL = frozenset([ALWAYS])
WHOLLY = (ALL, ALL, ALL)
A_BYTE = (ALL, frozenset(), frozenset())


class Flow:
    """What reads each byte of each Word: 'reads' {(word, half): what it is read for}, a set of ALWAYS and of other bytes; and
    how it is read, for Choice: 'uses' [(word, "half" / "free" / "test" / "whole")], 'links' [(word, target)]"""

    def __init__(self, program):
        self.program = program
        self.feeds = {}                        # (word, half) -> the bytes that are read if it is
        self.uses, self.links, self.puts, self.ties = [], [], [], []
        for function in program.functions.values():
            self.function = function
            for statement, node in function.expressions():
                self.statement(statement, node)
        seen, pending = {ALWAYS}, [ALWAYS]
        while pending:
            for one in self.feeds.get(pending.pop(), ()):
                if one not in seen:
                    seen.add(one)
                    pending.append(one)
        for one in seen - {ALWAYS}:
            one[0].read.add(one[1])
        again = True
        while again:                           # (what a routine leaves needs a place, read by its caller or not)
            again = False
            for given, word in self.ties:
                if not word.read <= given.read:
                    given.read |= word.read
                    again = True

    def reads(self, word, want):
        for half in (LOW, HIGH):
            for reader in want[half]:
                self.feeds.setdefault(reader, set()).add((word, half))

    @staticmethod
    def of(word):
        return frozenset([(word, LOW)]), frozenset([(word, HIGH)]), frozenset()

    def statement(self, statement, node):
        if statement.kind in ("expression", "declare"):
            self.flow(node, NOTHING, ("half",))
        elif statement.kind == "return" and self.function.result is not None:
            self.flow(node, self.of(self.function.result), ("link", self.function.result))
            self.puts.append((self.function, self.function.result, node))
        else:
            self.flow(node, WHOLLY, ("whole",))

    def flow(self, node, want, how):
        """'want': what each byte of the node's value (and what is above them) is read for; 'how' it is read"""
        function = self.function
        kind, value = node.kind, node.value
        if kind == "paren":
            return self.flow(node.parts[0], want, how)
        if kind in ("number", "text"):
            return None
        word = function.word(node)
        if word is not None and kind != "call":
            self.reads(word, want)
            if want != NOTHING:
                self.links.append((word, how[1])) if how[0] == "link" else self.uses.append((word, how[0]))
            return None
        low, high, above = want
        if kind == "cast" and value in BITS:
            if BITS[value] == 8:
                return self.flow(node.parts[0], (low if value[0] == "u" else low | high | above, frozenset(), frozenset()),
                                 ("half",))
            return self.flow(node.parts[0], (low, high if value[0] == "u" else high | above,
                                             frozenset() if BITS[value] == 16 else above), how)
        if kind == "binary":
            return self.binary(node, want, how)
        if kind == "unary" and value == "~":
            return self.flow(node.parts[0], want, how)
        if kind == "unary" and value == "-":
            return self.flow(node.parts[0], (low | high | above, high | above, above), self.sum(want))
        if kind == "ternary":
            self.flow(node.parts[0], WHOLLY, ("whole",))
            self.flow(node.parts[1], want, how)
            return self.flow(node.parts[2], want, how)
        if kind == "assign":
            return self.assign(node, want)
        if kind in ("postfix", "unary") and value in ("++", "--"):
            word = function.word(node.parts[0])
            if word is None:
                return self.flow(node.parts[0], WHOLLY, ("whole",))
            mine = tuple(one | other for one, other in zip(self.of(word), want))
            self.reads(word, (mine[0] | mine[1] | mine[2], mine[1] | mine[2], mine[2]))
            self.puts.append((function, word, None))
            return None
        if kind == "call":
            return self.call(node, want, how)
        for part in node.parts:
            self.flow(part, WHOLLY, ("whole",))
        return None

    @staticmethod
    def sum(want):
        return ("whole",) if want[HIGH] or want[ABOVE] else ("free",)

    def binary(self, node, want, how):
        low, high, above = want
        mark, (one, other) = node.value, node.parts
        count = number_of(other)
        if mark == "&" and (count is not None or number_of(one) is not None):
            if count is None:
                one, count = other, number_of(one)
            none = frozenset()
            want = (low if count & 0xFF else none, high if count & 0xFF00 else none, above if count >> 16 else none)
            return self.flow(one, want, how if want[LOW] and want[HIGH] or want[ABOVE] else ("half",))
        if mark in ("&", "|", "^"):
            self.flow(one, want, how)
            return self.flow(other, want, how)
        if mark in ("+", "-") and count is not None and count & 0xFF == 0 and not above:
            return self.flow(one, want, how)
        if mark in ("+", "-", "*"):
            want, how = (low | high | above, high | above, above), self.sum(want)
            self.flow(one, want, how)
            return self.flow(other, want, how)
        if mark == "<<" and count is not None:
            none = frozenset()
            if count >= 8:
                return self.flow(one, (high | above, above, above) if count < 16 else (above, above, above),
                                 ("free",) if not above else ("whole",))
            return self.flow(one, (low | high | above, high | above, above) if count else want, self.sum(want))
        if mark == ">>" and count is not None:
            none = frozenset()
            every = low | high | above
            if count >= 8 and (self.program.types.most(one, self.function) or 1 << 16) < 1 << 16:
                return self.flow(one, (none, every, none), ("half",))
            if count >= 8:
                return self.flow(one, (none, every, every), ("whole",))
            return self.flow(one, (every, every, every), ("whole",))
        if mark in COMPARE and count is not None and self.high_test(node) is not None:
            return self.flow(one, (frozenset(), ALL, ALL), ("free",))
        if mark in ("==", "!=") and count is not None:
            return self.flow(one, WHOLLY, ("test",))
        self.flow(one, WHOLLY, ("whole",))
        return self.flow(other, WHOLLY, ("whole",))

    @staticmethod
    def high_test(node):
        """(mark, number, signed) of the test of the high byte "word < 0x4000u" or "(int16_t)word < 0" is, or None"""
        one, count = bare(node.parts[0]), number_of(node.parts[1])
        signed = one.kind == "cast" and one.value == "int16_t"
        if signed and (count or node.value not in ("<", ">=")) or not signed and (
                not count or one.kind == "cast" and one.value[0] != "u"):
            return None
        if node.value in ("<", ">=") and count is not None and count & 0xFF == 0 and count <= 0xFF00:
            return node.value, count >> 8, signed
        if node.value in (">", "<=") and count is not None and count & 0xFF == 0xFF and count <= 0xFFFF:
            return node.value, count >> 8, False
        return None

    def assign(self, node, want):
        function = self.function
        left, right = node.parts
        word = function.word(left)
        if word is not None:
            mine = tuple(one | other for one, other in zip(self.of(word), want))
            self.puts.append((function, word, node))
            if node.value == "=":
                return self.flow(right, mine, ("link", word))
            if node.value in ("|=", "&=", "^="):
                self.reads(word, mine)
                return self.flow(right, mine, ("link", word))
            if node.value in ("+=", "-="):
                carried = (mine[0] | mine[1], mine[1], frozenset())
                if number_of(right) is not None and number_of(right) & 0xFF == 0:
                    carried = mine
                self.reads(word, carried)
                return self.flow(right, carried, ("whole",) if number_of(right) is None else ("free",))
            self.reads(word, (ALL, ALL, ALL))
            word.split_cost += NEVER
            return self.flow(right, WHOLLY, ("whole",))
        self.flow_place(left)
        if node.value in (">>=", "<<=", "/=", "%="):
            return self.flow(right, WHOLLY, ("whole",))
        kind = self.program.types.of(left, function)
        if kind is not None and not kind[1] and BITS.get(kind[0]) == 8:
            return self.flow(right, A_BYTE, ("half",))
        if kind is not None and not kind[1] and BITS.get(kind[0]) == 16:
            return self.flow(right, (ALL, ALL, frozenset()), ("whole",))
        return self.flow(right, WHOLLY, ("whole",))

    def flow_place(self, node):
        """What working out the place an assignment writes reads"""
        node = bare(node)
        for part in node.parts if node.kind != "name" else ():
            self.flow(part, WHOLLY, ("whole",))

    def call(self, node, want, how):
        program, told = self.program, called(node)
        function = program.functions.get(told)
        if function is None:
            byte = told in ("put_byte",) and len(node.parts) == 3
            for place, part in enumerate(node.parts):
                self.flow(part, A_BYTE if byte and place == 2 else WHOLLY, ("half",) if byte and place == 2 else ("whole",))
            return
        if told in program.backs and want[LOW]:    # (its low byte is what it was given)
            self.flow(node.parts[1 + program.backs[told]], (want[LOW], frozenset(), frozenset()), ("free",))
            want = (frozenset(), want[HIGH], want[ABOVE])
        if function.result is not None and want != NOTHING:
            self.reads(function.result, want)
            self.links.append((function.result, how[1])) if how[0] == "link" else self.uses.append((function.result, how[0]))
        params = function.unit.function.params
        for place, part in enumerate(node.parts[1:]):
            word = function.params.get(place)
            kind, stars = params[place][0], params[place][1]
            if word is not None and stars:
                given = self.function.pointed(part)
                if given is None:
                    word.split_cost += NEVER
                    self.reads(word, WHOLLY)
                    self.flow(part, WHOLLY, ("whole",))
                    continue
                self.ties.append((given, word))
                keeps = program.known.keeps(node, place)
                for half in (LOW, HIGH):
                    if keeps:                  # (it reads what the variable held, or can leave it as it was)
                        self.feeds.setdefault((word, half), set()).add((given, half))
                    self.feeds.setdefault((given, half), set()).add((word, half))
            elif word is not None:
                self.flow(part, self.of(word), ("link", word))
                self.puts.append((self.function, word, part))
            elif self.function.pointed(part) is not None:
                given = self.function.pointed(part)
                given.split_cost += NEVER
                self.reads(given, WHOLLY)
            else:
                self.flow(part, A_BYTE if not stars and BITS.get(kind) == 8 else WHOLLY,
                          ("half",) if not stars and BITS.get(kind) == 8 else ("whole",))


# ---- which are split ----

def least_cut(count, edges, start, end):
    """The nodes on the side of 'start' of the least cut of a graph: 'edges' [(from, to, cost)] (Dinic's way)"""
    after = [[] for _ in range(count)]
    to, room = [], []
    for one, other, cost in edges:
        after[one].append(len(to))
        to.append(other)
        room.append(cost)
        after[other].append(len(to))
        to.append(one)
        room.append(0)
    while True:
        level = [-1] * count
        level[start] = 0
        queue = deque([start])
        while queue:
            one = queue.popleft()
            for edge in after[one]:
                if room[edge] > 0 and level[to[edge]] < 0:
                    level[to[edge]] = level[one] + 1
                    queue.append(to[edge])
        if level[end] < 0:
            return {one for one in range(count) if level[one] >= 0}
        place = [0] * count
        while True:                            # (one way through the levels at a time)
            path, one = [], start
            while one != end:
                while place[one] < len(after[one]):
                    edge = after[one][place[one]]
                    if room[edge] > 0 and level[to[edge]] == level[one] + 1:
                        break
                    place[one] += 1
                else:
                    if not path:
                        break
                    edge = path.pop()
                    one = to[edge ^ 1]
                    place[one] += 1
                    continue
                path.append(edge)
                one = to[edge]
            if one != end:
                break
            flow = min(room[edge] for edge in path)
            for edge in path:
                room[edge] -= flow
                room[edge ^ 1] += flow


class Choice:
    """Word.split of every Word: the choice with the fewest bytes put together and taken apart"""

    HALF, JOIN, TEST = 4, 6, 3                 # what one costs: a cast or a shift, "(a << 8) | b", "a == 0u && b == 0u"

    def __init__(self, program, flow, fixed):
        self.program, self.types = program, program.types
        words = program.words()
        for function in fixed:
            for word in program.functions[function].webs:
                if word.param is not None or word is program.functions[function].result:
                    word.split_cost += NEVER
        for word, how in flow.uses:
            if how == "half":
                word.whole_cost += self.HALF
            elif how == "test":
                word.split_cost += self.TEST
            elif how == "whole":
                word.split_cost += self.JOIN if len(word.read) == 2 else self.HALF
        for word in words:
            one = len(word.read) == 1
            word.whole_cost += one             # (a word with one byte in it)
            if not word.read or word.key[1] == RESULT and not one:
                word.split_cost += NEVER       # (what a call leaves for no one is demand.py's)
        for word in {other for _, other in flow.ties}:
            word.split_cost += self.HALF * (len(word.read) == 2)    # (one more place to give)
        for function, word, node in flow.puts:
            self.put(function, word, node)
        ids = {word: number for number, word in enumerate(words)}
        start, end = len(words), len(words) + 1
        edges = [(start, ids[word], word.whole_cost) for word in words] + [(ids[word], end, word.split_cost) for word in words]
        # (the side of 'start' is split: what is left whole pays whole_cost, cut from it)
        for word, target in flow.links:
            read = target.read & word.read or target.read
            if word is target:
                continue
            edges.append((ids[word], ids[target], self.JOIN if len(read) == 2 else self.HALF))
            edges.append((ids[target], ids[word], self.HALF * len(read)))
        for one, other in flow.ties:
            edges += [(ids[one], ids[other], NEVER), (ids[other], ids[one], NEVER)]
        split = least_cut(len(words) + 2, edges, start, end)
        for word in words:
            word.split = ids[word] in split

    def put(self, function, word, node):
        """What writing 'node' (an assignment, or the value given) costs"""
        if not word.read:
            return
        if node is None:                       # (a step by one)
            word.split_cost += NEVER if HIGH in word.read else 0
            return
        if node.kind == "assign":
            if node.value in ("+=", "-="):
                count = number_of(node.parts[1])
                if HIGH in word.read and (count is None or count & 0xFF):
                    word.split_cost += NEVER
                return
            node = node.parts[1]
        node = bare(node)
        joins = self.shape(function, node)
        if joins == "join":
            word.whole_cost += self.JOIN if len(word.read) == 2 else self.HALF
        elif joins == "other" and HIGH in word.read:
            alike = quiet(node) and sum(1 for _ in node.walk()) < 8 or len(word.read) == 1 \
                or called(node) in self.program.backs
            word.split_cost += self.HALF * len(word.read) if alike else NEVER

    def shape(self, function, node):
        """"join": two bytes put together; "plain": each byte of it is said as easily as it; "other": neither"""
        node = bare(node)
        if node.kind == "number" or function.word(node) is not None:
            return "plain"
        if node.kind == "cast" and BITS.get(node.value, 0) >= 16 and node.value[0] == "u":
            return self.shape(function, node.parts[0])
        if node.kind == "binary" and node.value == "<<" and (number_of(node.parts[1]) or 0) == 8:
            return "join"
        if node.kind == "binary" and node.value in ("|", "&", "^"):
            shapes = [self.shape(function, part) for part in node.parts]
            return "other" if "other" in shapes else "join" if "join" in shapes else "plain"
        if node.kind == "binary" and node.value in ("+", "-") and (number_of(node.parts[1]) or 1) & 0xFF == 0:
            return self.shape(function, node.parts[0])
        if node.kind == "ternary":
            shapes = [self.shape(function, part) for part in node.parts[1:]]
            return "other" if "other" in shapes else "join" if "join" in shapes else "plain"
        most = self.types.most(node, function)
        return "plain" if most is not None and most <= 0xFF else "other"


# ---- the C with them split ----

class Refused(Exception):
    """'word' cannot be split there"""

    def __init__(self, word, why):
        self.word, self.why = word, why
        super().__init__(why)


def is_zero(node):
    return number_of(node) == 0


class Rewrite:
    """One function with the chosen Words in two. The new C is kept apart until every function's is written"""

    def __init__(self, program, function):
        self.program, self.function, self.types = program, function, program.types
        self.fresh = {}                        # the variables this makes: their type
        self.starts = {}                       # ... and what one of them is declared with
        self.made = Counter()

    def involves(self, node):
        """True if a split Word is read in it, or a call in it has another signature now"""
        for part in node.walk():
            word = self.function.word(part) if part.kind in ("name", "call") else None
            if word is not None and word.split:
                return True
            other = self.program.functions.get(called(part))
            if other is not None and any(one.split for one in other.params.values()):
                return True
        return False

    def most(self, node):
        node = bare(node)
        if node.kind == "name" and node.value in self.fresh:
            return 0xFF
        if node.kind == "unary" and node.value == "*" and bare(node.parts[0]).value in self.fresh:
            return 0xFF
        if called(node) in self.program.functions:
            result = self.program.functions[called(node)].result
            if result is not None and result.split:
                return 0xFF
        if node.kind in ("cast", "binary", "ternary", "unary") and any(self.touched(part) for part in node.parts):
            kept, self.types.of = self.types.of, self.of
            try:
                return self.types.most(node, self.function)
            finally:
                self.types.of = kept
        return self.types.most(node, self.function)

    def touched(self, node):
        return any(part.kind == "name" and part.value in self.fresh or part.kind == "call" for part in node.walk())

    def of(self, node, function):
        inner = bare(node)
        if inner.kind == "name" and inner.value in self.fresh:
            return "uint8_t", 0
        if called(inner) in self.program.functions:
            result = self.program.functions[called(inner)].result
            if result is not None and result.split:
                return "uint8_t", 0
        return Types.of(self.types, node, function)

    # -- an expression's bytes --

    def byte(self, node):
        """'node', of which only the low byte counts, as a byte"""
        most = self.most(node)
        return node if most is not None and most <= 0xFF else cast("uint8_t", node)

    def half(self, word, half):
        """The variable a byte of a split Word is; a byte no one reads is any: 0"""
        if half not in word.called:
            return number(0)
        new = word.called[half]
        self.fresh[new] = "uint8_t"
        return Expression("unary", "*", [name(new)], 0, 0) if word.key[1][0] == "*" else name(new)

    def result(self, node, half):
        """The call's result, where 'half' is the byte of it the function gives now"""
        word = self.function.word(node)
        if half == LOW and called(node) in self.program.backs:
            return self.low(node.parts[1 + self.program.backs[called(node)]])
        return self.value_call(node) if half in word.read else number(0)

    def low(self, node):
        """The low byte of an expression, as a byte"""
        return self.byte(self.low_of(node))

    def low_of(self, node):
        """An expression with the low byte of 'node'"""
        node = bare(node)
        if node.kind == "number":
            return number(number_of(node) & 0xFF)
        word = self.function.word(node)
        if word is not None and word.split:
            return self.result(node, LOW) if node.kind == "call" else self.half(word, LOW)
        if not self.involves(node) and node.kind != "binary":
            return bare(node.parts[0]) if node.kind == "cast" and BITS.get(node.value, 0) >= 16 else node
        if node.kind == "cast" and node.value in BITS and node.value != "int8_t":
            return self.low(node.parts[0]) if node.value == "uint8_t" else self.low_of(node.parts[0])
        if node.kind == "binary" and node.value in ("|", "&", "^", "+", "-", "*"):
            if node.value in ("+", "-") and (number_of(node.parts[1]) or 1) & 0xFF == 0:
                return self.low_of(node.parts[0])
            if node.value == "&" and number_of(node.parts[1]) is not None and number_of(node.parts[1]) & 0xFF == 0xFF:
                return self.low_of(node.parts[0])
            if node.value in ("&", "|", "^"):
                parts = [self.low_of(part) for part in node.parts]
                for one, other in (parts, parts[::-1]):
                    if is_zero(one):
                        return one if node.value == "&" else other
            else:
                parts = [self.low_of(part) if self.involves(part) else part for part in node.parts]
            return binary(node.value, *(self.operand(part, node.value) for part in parts))
        if node.kind == "binary" and node.value == "<<" and number_of(node.parts[1]) is not None:
            if number_of(node.parts[1]) >= 8:
                return number(0)
            return binary("<<", self.operand(self.low_of(node.parts[0]), "<<"), node.parts[1])
        if node.kind == "binary" and node.value == ">>" and (number_of(node.parts[1]) or 0) >= 8 \
                and (self.most(node.parts[0]) or 1 << 16) < 1 << 16:
            high = self.high(node.parts[0])
            count = number_of(node.parts[1]) - 8
            return binary(">>", self.operand(high, ">>"), Expression("number", str(count), [], 0, 0)) if count else high
        if node.kind == "unary" and node.value in ("~", "-"):
            return Expression("unary", node.value, [paren(self.low_of(node.parts[0]))], 0, 0)
        if node.kind == "ternary":
            return Expression("ternary", None, [self.value(node.parts[0]), self.low_of(node.parts[1]),
                                                self.low_of(node.parts[2])], 0, 0)
        return self.value(node)

    @staticmethod
    def operand(node, mark):
        """'node' with the parentheses it takes in an operation (the ones it has stay)"""
        loose = node.kind in ("ternary", "assign") or node.kind == "binary" and node.value != mark \
            or node.kind == "binary" and mark in ("-", "<<", ">>")
        return paren(node) if loose else node

    def high(self, node):
        """The high byte of an expression of 16 bits, as a byte"""
        node = bare(node)
        if node.kind == "number":
            return number(number_of(node) >> 8 & 0xFF)
        most = self.most(node) if not self.involves(node) else None
        if most is not None and most <= 0xFF:
            return number(0)
        word = self.function.word(node)
        if word is not None and word.split:
            return self.result(node, HIGH) if node.kind == "call" else self.half(word, HIGH)
        if node.kind == "cast" and node.value in ("uint16_t", "uint32_t", "int16_t"):
            return self.high(node.parts[0])
        if node.kind == "cast" and node.value == "uint8_t":
            return number(0)
        if node.kind == "binary" and node.value in ("|", "&", "^"):
            parts = [self.high(part) for part in node.parts]
            for one, other in (parts, parts[::-1]):
                if is_zero(one):
                    return one if node.value == "&" else other
                if node.value == "&" and number_of(one) == 0xFF:
                    return other
            return self.byte(binary(node.value, *(self.operand(part, node.value) for part in parts)))
        if node.kind == "binary" and node.value in ("+", "-") and (number_of(node.parts[1]) or 1) & 0xFF == 0:
            return self.byte(binary(node.value, self.operand(self.high(node.parts[0]), node.value),
                                    number(number_of(node.parts[1]) >> 8 & 0xFF)))
        if node.kind == "binary" and node.value == "<<" and (number_of(node.parts[1]) or 0) >= 8:
            count = number_of(node.parts[1]) - 8
            low = self.low_of(node.parts[0])
            return self.byte(binary("<<", self.operand(low, "<<"), number(count)) if count else low)
        if node.kind == "ternary":
            return Expression("ternary", None, [self.value(node.parts[0]), self.high(node.parts[1]),
                                                self.high(node.parts[2])], 0, 0)
        return cast("uint8_t", paren(binary(">>", self.operand(self.value(node), ">>"),
                                            Expression("number", "8", [], 0, 0))))

    # -- an expression with its value --

    def value(self, node):
        """'node' with the same value, its split Words read by their bytes"""
        if not self.involves(node):
            return node
        kind, mark = node.kind, node.value
        if kind == "paren":
            inner = self.value(node.parts[0])
            return inner if inner.kind in ("name", "number", "paren") else paren(inner)
        word = self.function.word(node)
        if word is not None and word.split:
            self.made["joined"] += 1
            low, high = (self.result(node, one) if kind == "call" else self.half(word, one) for one in (LOW, HIGH)) \
                if kind != "call" else (self.result(node, LOW), self.result(node, HIGH))
            if is_zero(high):
                return low
            high = binary("<<", high, Expression("number", "8", [], 0, 0))
            return paren(high if is_zero(low) else binary("|", paren(high), low))
        if kind == "cast" and mark in ("uint8_t", "int8_t"):
            low = self.low(node.parts[0])
            return low if mark == "uint8_t" else cast("int8_t", low)
        if kind == "cast" and mark == "uint16_t" and bare(node.parts[0]).kind in ("name", "call"):
            return self.value(node.parts[0])
        if kind == "binary":
            one, other = node.parts
            count = number_of(other)
            if mark == ">>" and count is not None and count >= 8 and (self.wide(one) or 1 << 16) < 1 << 16:
                high = self.high(one)
                return high if count == 8 else binary(">>", self.operand(high, ">>"),
                                                      Expression("number", str(count - 8), [], 0, 0))
            if mark == "&" and count is not None and count <= 0xFF:
                low = self.low_of(one)
                return self.byte(low) if count == 0xFF else binary("&", self.operand(low, "&"), other)
            if mark == "&" and self.splits(one) and mask_of(other) is not None and mask_of(other) & 0xFFFF == 0xFF00:
                return paren(binary("<<", self.high(one), Expression("number", "8", [], 0, 0)))
            if mark in COMPARE and Flow.high_test(node) is not None:
                sign, count, signed = Flow.high_test(node)
                high = self.high(bare(one).parts[0] if signed else one)
                return binary(sign, cast("int8_t", high) if signed else high, Expression("number", "0", [], 0, 0)
                              if signed else number(count))
            if mark in ("==", "!=") and count is not None and self.splits(one):
                pairs = [(self.high(one), number(count >> 8)), (self.low(one), number(count & 0xFF))]
                tests = [binary(mark, *pair) for pair in pairs if number_of(pair[0]) is None
                         or number_of(pair[0]) != number_of(pair[1])]
                if len(tests) == 2:
                    return paren(binary("&&" if mark == "==" else "||", *tests))
                if tests:
                    return tests[0]
        if kind == "call":
            return self.value_call(node)
        new = copy.copy(node)
        new.parts = [self.value(part) for part in node.parts]
        if kind == "binary":
            new.parts = [part if part is old else self.within(part, mark) for part, old in zip(new.parts, node.parts)]
        return new

    def within(self, node, mark):
        return paren(node) if node.kind == "binary" and node.value != mark else node

    def wide(self, node):
        inner = bare(node)
        word = self.function.word(inner)
        return 0xFFFF if word is not None else self.types.most(node, self.function)

    def splits(self, node):
        word = self.function.word(node)
        return word is not None and word.split

    def value_call(self, node):
        """The call, with what each function takes now"""
        new = copy.copy(node)
        function = self.program.functions.get(called(node))
        if function is None:
            new.parts = [node.parts[0]] + [bare(self.value(part)) if part.kind == "paren" else self.value(part)
                                           for part in node.parts[1:]]
            return new
        new.parts = [node.parts[0]]
        for place, part in enumerate(node.parts[1:]):
            word = function.params.get(place)
            if word is None or not word.split:
                new.parts.append(bare(self.value(part)))
                continue
            for half in (HIGH, LOW):
                if half not in word.read:
                    continue
                if word.key[1][0] == "*":
                    given = self.function.pointed(part)
                    into = name(given.called[half])
                    self.fresh[into.value] = "uint8_t"
                    new.parts.append(into if given.key[1][0] == "*" else Expression("unary", "&", [into], 0, 0))
                    continue
                if len(word.read) == 2 and not quiet(part):
                    raise Refused(word, "an argument that does something")
                new.parts.append(self.plain_byte(self.high(copy.deepcopy(part)) if half and not self.involves(part)
                                                 else self.high(part) if half else self.low(part)))
            self.made["given"] += 1
        return new

    @staticmethod
    def plain_byte(node):
        """A byte that goes to a byte, which needs no cast"""
        node = bare(node)
        return bare(node.parts[0]) if node.kind == "cast" and node.value == "uint8_t" and bare(node.parts[0]).kind in (
            "name", "number") else node

    # -- the statements --

    def assigned(self, node):
        """The statements "word = value;" is with the word split"""
        word = self.function.word(node.parts[0])
        right, mark = node.parts[1], node.value
        halves = [half for half in (HIGH, LOW) if half in word.read]
        if len(halves) == 2 and not quiet(right) and called(bare(right)) not in self.program.backs:
            raise Refused(word, "a value that does something")
        done = []
        for half in halves:
            target = self.half(word, half)
            value = self.high(copy.deepcopy(right) if not self.involves(right) else right) if half else self.low(right)
            if mark in ("+=", "-="):
                if number_of(right) is None and half:
                    raise Refused(word, "a sum")
                if is_zero(value):
                    continue
            elif mark in ("|=", "^=") and is_zero(value) or mark == "&=" and number_of(value) == 0xFF:
                continue
            elif mark == "&=" and is_zero(value):
                mark, value = "=", number(0)
            if mark == "=" and c_of(bare(value)) == c_of(target):
                continue
            done.append(Expression("assign", mark, [target, self.plain_byte(value)], 0, 0))
            mark = node.value
        if len(done) == 2:                     # (the first one's variable, read by the second)
            if self.mentions(done[1].parts[1], done[0].parts[0]):
                done.reverse()
                if self.mentions(done[1].parts[1], done[0].parts[0]):
                    raise Refused(word, "each byte is worked out from the other")
        return done

    @staticmethod
    def mentions(node, target):
        said = c_of(target)
        return any(c_of(part) == said for part in node.walk())

    def expression(self, node):
        """The expressions a statement's is now"""
        inner = bare(node)
        if inner.kind == "assign":
            word = self.function.word(inner.parts[0])
            if word is not None and word.split:
                return self.assigned(inner)
            if not self.involves(inner):
                return [node]
            left = self.value(inner.parts[0]) if self.involves(inner.parts[0]) else inner.parts[0]
            kind = self.types.of(inner.parts[0], self.function)
            right = inner.parts[1]
            if kind is not None and not kind[1] and BITS.get(kind[0]) == 8 and inner.value in ("=", "|=", "&=", "^=", "+=", "-="):
                right = self.plain_byte(self.low(right))
                if inner.value == "=" and left.kind == "name" and right.kind == "name" and left.value == right.value:
                    return []                  # (Names.kept_in)
            else:
                right = bare(self.value(right))
            return [Expression("assign", inner.value, [left, right], 0, 0)]
        if inner.kind in ("postfix", "unary") and inner.value in ("++", "--"):
            word = self.function.word(inner.parts[0])
            if word is not None and word.split:
                return [Expression(inner.kind, inner.value, [self.half(word, LOW)], 0, 0)]
        return [self.value(node)]

    def statements(self, some):
        done = []
        for statement in some:
            kind = statement.kind
            new = copy.copy(statement)
            if kind == "expression":
                for one in self.expression(statement.expressions[0]):
                    made = Statement("expression", 0)
                    made.expressions = [one]
                    done.append(made)
                continue
            if kind == "return" and statement.expressions:
                result = self.function.result
                node = statement.expressions[0]
                if result is not None and result.split:
                    new.expressions = [self.plain_byte(self.high(node) if HIGH in result.read else self.low(node))]
                else:
                    new.expressions = [bare(self.value(node))]
            elif kind == "declare":
                new.names = [one for name_ in statement.names for one in self.declared(*name_)]
                new.expressions = [value for _, _, value in new.names if value is not None]
            elif kind != "case":
                if kind == "for" and any(self.involves(node) for node in statement.expressions[1:]):
                    raise Refused(next(self.function.word(part) for node in statement.expressions[1:] for part in node.walk()
                                       if self.splits(part)), "a for's step")
                new.expressions = [bare(self.value(node)) for node in statement.expressions]
            if kind in ("if", "while", "do", "for"):
                new.body = self.branch(statement.body)
                new.other = self.branch(statement.other) if kind == "if" else self.statements(statement.other)
            elif kind in ("block", "switch"):
                new.body = self.statements(statement.body)
            done.append(new)
        return done

    def declared(self, one, stars, value):
        """What a declaration's variable is now"""
        if one not in self.function.firsts:
            return [(one, stars, value)]
        node = self.function.firsts[one]
        word = self.function.word(node.parts[0])
        if word is None or not word.split:
            return [(one, stars, bare(self.value(value)))]
        done = self.assigned(node)             # (declared with the rest of the bytes, which run() starts there)
        self.starts.update({c_of(part.parts[0]): part.parts[1] for part in done})
        return [(one, stars, Expression("number", "0", [], 0, 0))]

    def branch(self, some):
        if not some:
            return []
        done = self.statements(some)
        return done if len(done) == 1 else [block_of(done)]

    def run(self):
        function, unit = self.function, self.function.unit
        body = self.statements(unit.function.body)
        starts = [new for word in function.webs if word.split and word.param is None and word.key[1] != RESULT
                  for new in word.called.values() if function.types.get(new) != ("uint8_t", 0)]
        params = []
        for place, one in enumerate(unit.function.params):
            word = function.params.get(place)
            if word is None or not word.split:
                params.append(one)
                continue
            params += [("uint8_t", one[1], word.called[half], 0, 0) for half in (HIGH, LOW) if half in word.read]
        starts = [new for new in starts if new not in {one[2] for one in params}]
        lost = [new for new, value in self.starts.items() if new not in starts and number_of(value) != 0]
        if lost:
            raise SystemExit(f"HALVES: {function.name}: the value {lost[0]} starts with is lost")
        used = set(function.words.values())
        gone = {word.key[1] for word in function.webs if word.split} - {
            word.key[1] for word in function.webs if not word.split and word in used}
        gone |= set(starts)
        if gone:                               # (a variable that is a byte now is declared as one)
            for some in [body, *(one for statement in body for inner in statement.walk() for one in (inner.body, inner.other))]:
                for at, one in enumerate(some):
                    if one.kind == "declare" and any(new[0] in gone for new in one.names):
                        some[at] = kept = copy.copy(one)
                        kept.names = [new for new in one.names if new[0] not in gone]
                        kept.expressions = [value for _, _, value in kept.names if value is not None]
                some[:] = [one for one in some if one.kind != "declare" or one.names]
        # (a parameter that is gone, of which another web of the function's own is left)
        gone = {one[2] for one in unit.function.params} - {one[2] for one in params}
        left = {part.value for statement in body for inner in statement.walk() for node in inner.expressions
                for part in node.walk() if part.kind == "name"}
        own = {one[2]: one[0] for one in unit.function.params if one[2] in gone & left}
        # (what one starts with is put there after the declarations, where the cleaning follows it as any other value)
        said = {part.value for one in body if one.kind == "declare" for node in one.expressions for part in node.walk()
                if part.kind == "name"}
        said |= {part.value for value in self.starts.values() for part in value.walk() if part.kind == "name"}
        late = [new for new, value in self.starts.items() if number_of(value) != 0 and new not in said]
        place = next((at for at, one in enumerate(body) if one.kind != "declare"), len(body))
        for new in reversed(late):
            first = Statement("expression", 0)
            first.expressions = [Expression("assign", "=", [name(new), self.starts.pop(new)], 0, 0)]
            body.insert(place, first)
        for kind, names in (("uint8_t", sorted(set(starts), key=starts.index)), *((kind, [one]) for one, kind in own.items())):
            if not names:
                continue
            new = [(one, 0, self.starts.get(one, Expression("number", "0", [], 0, 0))) for one in names]
            place = next((at for at, one in enumerate(body) if one.kind == "declare" and one.type == kind), None)
            if place is None:
                first = Statement("declare", 0)
                first.type, first.names = kind, new
                body.insert(0, first)
            else:
                body[place] = first = copy.copy(body[place])
                first.names = first.names + new
            first.expressions = [value for _, _, value in first.names if value is not None]
        return body, params


# ---- what each byte is called ----

class Names:
    """Word.called of every split Word"""

    PAIR = re.compile(r"^(?:p_)?(\w+?)_(?:and|then|with|or)_(\w+)$")
    PLAIN = re.compile(r"_(?:halfword|word|low|high|byte|pair)(?=_\d+$|$)|_\d+$")
    UNREAD = re.compile(r"^ignored16(?:_\d+)?$")
    WEAK = {"value", "word", "data", "number", "result", "half", "x", "y", "z", "a", "b"}

    def __init__(self, program, flow, told):
        self.program, self.told, self.left = program, told, []
        self.used = set()
        words = [word for word in program.words() if word.split]
        for function in program.functions.values():
            self.function = function
            if any(word.split for word in function.webs) or any(
                    word.split for node in self.nodes(function) if called(node) in program.functions
                    for word in program.functions[called(node)].params.values()):
                for statement, node in function.expressions():
                    self.visit(statement, node)
        # (what one hands to another says it too)
        for _ in range(3):
            for one, other in flow.links + flow.ties:
                if one.split and other.split:
                    for half in (LOW, HIGH):
                        for from_, to in ((one, other), (other, one)):
                            best = self.best(from_, half)
                            if best is not None:
                                to.names[half][best] = max(to.names[half][best], 1)
        # (a variable that is all split leaves its name)
        taken = {}
        for one, function in program.functions.items():
            used = set(function.words.values())
            kept = {word.key[1].lstrip("*") for word in function.webs if not word.split and word in used}
            gone = {word.key[1].lstrip("*") for word in words if word.key[0] == one}
            taken[one] = set(function.types) - (gone - kept)
        self.shared = {}                       # (function, variable, what a byte is called) -> its variable
        for word in sorted(words, key=lambda one: one.param is None):
            self.kept_in(program.functions[word.key[0]], word)
            self.call(word, taken[word.key[0]])
        unused = set(told) - self.used
        if unused:
            raise SystemExit(f"HALVES: names for no split word: {sorted(unused)}")

    @staticmethod
    def nodes(function):
        for _, node in function.expressions():
            yield from node.walk()

    def hint(self, node):
        """What a place of memory or a variable is called"""
        node = bare(node)
        while node.kind == "cast" or node.kind == "binary" and number_of(node.parts[1]) is not None \
                and node.value in ("&", "+", "-", "|"):
            node = bare(node.parts[0])
        if node.kind == "member":
            told, of = re.sub(r"^per_kind_\w+$|^pad_\w+$", "", node.value.lstrip("->.")), bare(node.parts[0])
            # (a field of one letter, a place, is no name of its own: "entrance->x" is 'entrance_x')
            return f"{self.PLAIN.sub('', of.value)}_{told}" if len(told) == 1 and of.kind == "name" else told
        if node.kind == "name" and node.value in self.function.types and self.function.words.get(id(node)) is None:
            return node.value
        return ""

    def visit(self, statement, node):
        inner = bare(node)
        if inner.kind == "assign" and inner.value == "=":
            word = self.function.word(inner.parts[0])
            if word is not None and word.split:
                self.source(word, inner.parts[1])
            elif word is None and (self.program.types.of(inner.parts[0], self.function) or ("",))[0] in ("uint8_t", "int8_t"):
                self.goes(inner.parts[1], self.hint(inner.parts[0]))
        for part in inner.walk():
            other = self.program.functions.get(called(part))
            if other is None:
                continue
            for place, given in enumerate(part.parts[1:]):
                word = other.params.get(place)
                param = other.unit.function.params[place]
                if word is not None and word.split and not param[1]:
                    self.source(word, given)
                elif word is None and param[:2] == ("uint8_t", 0):
                    self.goes(given, param[2])

    def halves(self, node):
        """[(half, expression)] of "(a << 8) | b" """
        node = bare(node)
        if node.kind == "binary" and node.value == "|":
            return self.halves(node.parts[0]) + self.halves(node.parts[1])
        if node.kind == "binary" and node.value == "<<" and number_of(node.parts[1]) == 8:
            return [(HIGH, node.parts[0])]
        return [(LOW, node)] if (self.program.types.most(node, self.function) or 0x100) <= 0xFF else []

    def source(self, word, node):
        for half, part in self.halves(node):
            told = self.hint(part)
            if told:
                word.names[half][told] += 2

    def goes(self, node, told):
        """'node', a byte of a split Word, goes to what is called 'told'"""
        if not told:
            return
        node, half = bare(node), LOW
        while True:
            if node.kind == "cast":
                node = bare(node.parts[0])
            elif node.kind == "binary" and node.value == ">>" and number_of(node.parts[1]) == 8:
                node, half = bare(node.parts[0]), HIGH
            else:
                break
        word = self.function.word(node)
        if word is not None and word.split and half in word.read:
            word.names[half][told] += 3

    def best(self, word, half):
        known = [(one not in self.WEAK, count, one) for one, count in word.names[half].items()]
        return max(known)[2] if known else None

    def other_half(self, word, node, call):
        """True if 'node' is given to a function that reads none of the word's bytes that are read"""
        other = self.program.functions.get(called(call))
        if other is None:
            return False
        place = next((at for at, one in enumerate(call.parts[1:]) if bare(one) is node), None)
        param = other.params.get(place)
        return param is not None and param.split and not param.read & word.read

    def kept_in(self, function, word):
        """A byte that only goes, right after it is there, to a variable of the function's is that variable"""
        if word.param is not None or word.key[1] == RESULT:
            return
        goes = {LOW: [], HIGH: []}
        for atom, slot in word.uses:
            node = atom.statement.expressions[0] if atom.statement is not None and atom.statement.kind == "expression" else None
            if LOW not in word.read and atom.statement is not None and any(
                    part.kind == "cast" and part.value == "uint8_t" and bare(part.parts[0]) is slot.node
                    for one in atom.statement.expressions for part in one.walk()):
                continue                       # (what is read of it there is not its)
            if atom.statement is not None and any(self.other_half(word, slot.node, part)
                                                  for one in atom.statement.expressions for part in one.walk()):
                continue
            if node is None or node.kind != "assign" or node.value != "=" or node.parts[0].kind != "name":
                return
            inner, half = bare(node.parts[1]), LOW
            while inner is not slot.node:
                if inner.kind == "cast" and inner.value in ("uint8_t", "uint16_t"):
                    inner = bare(inner.parts[0])
                elif shift_of(inner, ">>") == 8 and half == LOW:
                    inner, half = bare(inner.parts[0]), HIGH
                else:
                    return
            goes[half].append((atom.statement, node.parts[0].value))
        lists = function.lists()
        starts = [lists.get(id(atom.statement)) for atom in word.defs]
        if None in starts or not starts or any(atom.statement.kind == "declare" for atom in word.defs) or any(one[0] is not starts[0][0] for one in starts):
            return
        some, first = starts[0][0], min(at for _, at in starts)
        for half in word.read:
            if len(goes[half]) != 1:
                continue
            statement, into = goes[half][0]
            where = lists[id(statement)]
            if function.types.get(into) != ("uint8_t", 0) or where[0] is not some or where[1] <= first \
                    or into in word.called.values() or any(
                        part.kind == "name" and part.value == into for between in some[first:where[1]]
                        for inner in between.walk() for one in inner.expressions for part in one.walk()):
                continue
            word.called[half] = into

    def call(self, word, taken):
        function, variable = word.key[0], word.key[1]
        if variable == RESULT:
            return
        pointer = variable[0] == "*"
        plain = re.sub(r"^\*?p_", "", variable) if pointer else variable
        own = (function, variable[1:]) if pointer and (function, variable[1:]) in self.told else (function, plain)
        told = self.told.get(own)
        if told is not None:
            self.used.add(own)
            wanted = dict(zip((HIGH, LOW), told))
        else:
            pair = self.PAIR.match(plain)
            stem = self.PLAIN.sub("", plain)
            wanted = {}
            if self.UNREAD.match(plain):       # (named by its type, as the rest; the halves apart, for demand.py)
                wanted, pair = {half: "ignored8" for half in word.read}, None
            for half in word.read if not wanted else ():
                if pair:
                    wanted[half] = pair[1] if half else self.PLAIN.sub("", pair[2])
                    if len(wanted[half]) == 1:     # (a register's)
                        wanted[half] = self.best(word, half) or wanted[half]
                else:
                    wanted[half] = (stem if len(word.read) == 1 and stem not in self.WEAK else None) or self.best(word, half)
            if len(word.read) == 2 and not self.UNREAD.match(plain) and (None in wanted.values() or wanted[LOW] == wanted[HIGH]):
                for half in word.read:
                    if wanted[half] is None or wanted[LOW] == wanted[HIGH]:
                        wanted[half] = None
                for half in word.read:
                    wanted[half] = wanted[half] or stem + ("_high" if half else "_low")
                self.left.append(word)
        for half in sorted(word.read, reverse=True):
            if half in word.called:
                continue
            new = base = ("p_" if pointer else "") + (wanted.get(half) or stem)
            count = 2
            # (another use of the same variable, which ends before this one starts, may have its name)
            before = self.shared.get((function, plain, base)) if word.param is None else None
            if before is not None and before not in word.called.values():
                word.called[half] = before
                continue
            while new in taken or new in self.program.functions or new in ("ram",):
                new, count = f"{base}_{count}", count + 1
            taken.add(new)
            word.called[half] = new
            if not pointer:
                self.shared[function, plain, base] = new


# ---- a value said where it is read ----

def never_written(node, types, function):
    """True if an expression reads only variables of the function's and the program's data, which nothing writes"""
    constant = {one[2] for one in function.unit.function.params if one[0].startswith("const ")}
    constant |= {one for statement in function.unit.statements() if statement.kind == "declare"
                 and statement.type.startswith("const ") for one, _, _ in statement.names}

    def visit(node):
        node = bare(node)
        if node.kind in ("member", "index") or node.kind == "unary" and node.value == "*":
            base = node
            while base.kind in ("member", "index", "unary", "paren"):
                if base.kind == "index" and not visit(base.parts[1]):
                    return False
                base = base.parts[0]
            return base.kind == "name" and (base.value in constant or base.value in types.tables)
        if node.kind == "call" or node.kind == "assign" or node.kind == "unary" and node.value == "&":
            return False
        return node.kind != "name" or node.value in function.types and not function.types[node.value][1]             if node.kind == "name" else all(visit(part) for part in node.parts)
    return visit(node)


def in_place(unit, fresh, types, function):
    """"angle_2 = object->direction; set_speed(object, angle_2);" is "set_speed(object, object->direction);": what this pass
    puts in a variable of its own and the next statement alone reads, once"""
    done = 0
    while True:
        look = unit.look()
        found = {}
        for number_, (atom, place) in enumerate(look.reached.definitions):
            pair = look.assignment(atom)
            uses = look.reached.uses.get(number_, [])
            if pair is not None and pair[0] in fresh and len(uses) == 1 and quiet(pair[1]):
                use, at = uses[0]
                if look.reached.reaching[use.index, at] == 1 and use.events[at][0] == "use":
                    found[id(atom.statement)] = (pair, use, use.events[at][2])
        moved = None
        for some in [unit.function.body, *(one for statement in unit.statements() for one in (statement.body, statement.other))]:
            for at, statement in enumerate(some):
                if id(statement) not in found:
                    continue
                (variable, value), use, slot = found[id(statement)]
                read = {part.value for part in value.walk() if part.kind == "name"}
                after = at + 1
                fixed = never_written(value, types, function)
                while after < len(some) and some[after] is not use.statement and some[after].kind == "expression":
                    pair = some[after].expressions[0]
                    if pair.kind != "assign" or not quiet(pair) or pair.parts[0].kind == "name" and (
                            pair.parts[0].value in read or pair.parts[0].value not in fresh and not fixed) \
                            or pair.parts[0].kind != "name" and not fixed:
                        break
                    after += 1
                if after >= len(some) or some[after] is not use.statement or use.statement.kind not in ("expression", "return",
                                                                                                       "if", "switch"):
                    continue
                node = use.statement.expressions[0]
                calls = [part for part in node.walk() if part.kind == "call" and c_of(part.parts[0]).upper() != c_of(part.parts[0])]
                inside = [one for one in calls if any(part is slot.node for part in one.walk())]
                # (nothing the statement does comes before the read)
                if len(calls) > len(inside) or len(inside) > 1 or node.kind == "binary" and node.value in ("&&", "||") and calls:
                    continue
                moved = statement
                value = bare(copy.deepcopy(value))
                outer = slot.path[-1] if slot.path else None
                if isinstance(outer, Expression) and outer.kind not in ("call", "paren", "assign", "index"):
                    value = value if outer.kind == "assign" else paren(value) if value.kind in ("binary", "ternary") else value
                    if value.kind == "cast" and outer.kind in ("member", "index"):
                        value = paren(value)
                slot.node.kind, slot.node.value, slot.node.parts = value.kind, value.value, value.parts
                break
            if moved is not None:
                break
        if moved is None:
            return done
        unit.tidy([id(moved)])
        done += 1


# ---- two bytes that are one number ----

JOINED = re.compile(r"\((\w+) << 8\) \| (\w+)\b")


def whole_again(unit):
    """True if two variables of a byte that are the halves of one number, and are only read put together, are it again:
    "x_high = place >> 8; x_low = (uint8_t)place; ... (x_high << 8) | x_low" """
    done = False
    while True:
        for high, low in dict.fromkeys(JOINED.findall(unit.text())):
            if one_number(unit, high, low):
                done = True
                break
        else:
            return done


def one_number(unit, high, low):
    look = unit.look()
    if not {high, low} <= set(look.variables) or high == low:
        return False
    sites = {high: [], low: []}                # the steps that write each: (atom, value, what reads it)
    for number_, (atom, at_) in enumerate(look.reached.definitions):
        pair = look.assignment(atom)
        uses = look.reached.uses.get(number_, [])
        if atom.events[at_][1] not in sites:
            continue
        if pair is not None and pair[0] in sites:
            sites[pair[0]].append((atom, bare(pair[1]), [use.events[at] for use, at in uses]))
        elif uses:
            return False
    joins = {}                                 # id of the name -> the join it is in
    for statement in unit.statements():
        for node in statement.expressions:
            for part in node.walk():
                if part.kind == "binary" and part.value == "|" and shift_of(bare(part.parts[0]), "<<") == 8:
                    one, other = bare(bare(part.parts[0]).parts[0]), bare(part.parts[1])
                    if one.kind == other.kind == "name" and (one.value, other.value) == (high, low):
                        joins[id(one)] = joins[id(other)] = part
    return any(one_place(unit, look, high, low, site, sites[high], joins) for site in sites[low])


def one_place(unit, look, high, low, site, highs, joins):
    """one_number() of the joins one step writes the low byte of"""
    def reads(uses):
        return [id(event[2].node) if event[0] == "use" else None for event in uses]

    def written(node):
        """The one step what 'node' reads of the high byte comes from"""
        found = [one for one in highs if id(node) in reads(one[2])]
        return found[0] if len(found) == 1 else None

    atom, value, uses = site
    if not uses or any(one not in joins for one in reads(uses)):
        return False
    if not (value.kind == "cast" and value.value == "uint8_t") or not quiet(value):
        return False
    whole = bare(value.parts[0])
    parts = {id(joins[one]): joins[one] for one in reads(uses)}
    last = {id(step[0]): step for step in (written(bare(bare(part.parts[0]).parts[0])) for part in parts.values()) if step}
    if len(last) != 1:
        return False
    step, node, read = next(iter(last.values()))
    if any(one not in joins or id(joins[one]) not in parts for one in reads(read)):
        return False
    # (the high one may go through "& number" and "| number" on its way)
    keep, put, steps = 0xFF, 0, [atom, step]
    if node.kind == "binary" and node.value == "|" and number_of(node.parts[1]) is not None:
        node, put = bare(node.parts[0]), number_of(node.parts[1]) & 0xFF
    if node.kind == "binary" and node.value == "&" and number_of(node.parts[1]) is not None:
        node, keep = bare(node.parts[0]), number_of(node.parts[1]) & 0xFF
    if node.kind == "name" and node.value == high:
        before = written(node)
        if before is None or len(before[2]) != 1:
            return False
        steps.append(before[0])
        node = before[1]
    while node.kind == "cast" and node.value in ("uint8_t", "uint16_t"):
        node = bare(node.parts[0])
    if shift_of(node, ">>") != 8:
        return False
    node = bare(node.parts[0])
    while node.kind == "cast" and node.value == "uint16_t":
        node = bare(node.parts[0])
    if c_of(node) != c_of(whole):
        return False
    # the steps follow one another
    where = {id(statement): (some, at) for some in [unit.function.body, *(one for statement in unit.statements()
                                                                          for one in (statement.body, statement.other))]
             for at, statement in enumerate(some)}
    places = [where[id(step.statement)] for step in steps]
    some, ats = places[0][0], sorted(at for _, at in places)
    if any(one is not some for one, _ in places) or ats != list(range(ats[0], ats[0] + len(ats))):
        return False
    names = {part.value for part in whole.walk() if part.kind == "name"}
    if names & {high, low}:
        return False
    after = some[ats[-1] + 1] if ats[-1] + 1 < len(some) else None
    words = {one for statement in unit.statements() if statement.kind == "declare" and statement.type == "uint16_t"
             for one, stars, _ in statement.names if not stars}
    # (read at once: it is said there; else it is a variable)
    if not (whole.kind == "name" and whole.value in words and after is not None and len(parts) == 1
            and any(part is next(iter(parts.values())) for node in after.expressions for part in node.walk())):
        taken = set(look.variables) | names_in(unit)
        stem = re.sub(r"_high(?=_\d+$|$)", "", high)
        if stem == high or stem in taken:
            return False
        first = Statement("expression", 0)
        first.expressions = [Expression("assign", "=", [name(stem), copy.deepcopy(whole)], 0, 0)]
        some.insert(ats[-1] + 1, first)
        own = Statement("declare", 0)
        own.type, own.names = "uint16_t", [(stem, 0, Expression("number", "0", [], 0, 0))]
        own.expressions = [own.names[0][2]]
        unit.function.body.insert(0, own)
        whole = name(stem)
    for part in parts.values():
        new = copy.deepcopy(whole)
        if keep != 0xFF:
            new = binary("&", new if new.kind == "name" else paren(new), number(keep << 8 | 0xFF))
        if put:
            new = binary("|", paren(new) if new.kind == "binary" else new, number(put << 8))
        part.kind, part.value, part.parts = new.kind, new.value, new.parts
    unit.tidy([id(step.statement) for step in steps])
    return True


def names_in(unit):
    return {part.value for statement in unit.statements() for node in statement.expressions for part in node.walk()
            if part.kind == "name"} | {one for statement in unit.statements() if statement.kind == "declare"
                                       for one, _, _ in statement.names} | {one[2] for one in unit.function.params}


def without_number(text, before, prototypes):
    """The names this pass gave a number to because of one that is gone, without it: (the text, the prototypes)"""
    at = text.rfind("\n", 0, text.index("\n{")) + 1
    said, code = text[:at], text[at:]          # (what is said of the function is not its code)
    for old in dict.fromkeys(re.findall(r"\b[a-z]\w*?_\d+\b", code)):
        plain = re.sub(r"_\d+$", "", old)
        if re.search(rf"\b{old}\b", before) or re.search(rf"\b{plain}\b", code) \
                or not re.search(rf"\b(?:uint8_t|uint16_t) (?:\w+ = [^;]*, )?\*?{old}\b", code):
            continue
        line = code[:code.index("\n{")]
        code = re.sub(rf"\b{old}\b", plain, code)
        prototypes = [one.replace(line + ";", code[:code.index("\n{")] + ";") for one in prototypes]
    return said + code, prototypes


# ---- a parameter that is a variable, a pointer that gives back a parameter ----

def never_set(unit):
    """True if a byte of the function's that nothing sets, 0 as it is declared, is said as the 0 it is"""
    own = {one for statement in unit.statements() if statement.kind == "declare" and statement.type == "uint8_t"
           for one, stars, value in statement.names if not stars and number_of(value) == 0}
    for statement in unit.statements():
        for top in statement.expressions if statement.kind != "declare" else ():
            for node in top.walk():
                if node.kind in ("assign", "postfix") or node.kind == "unary" and node.value in ("&", "++", "--"):
                    own.discard(bare(node.parts[0]).value)
    found = False
    for statement in unit.statements():
        for top in statement.expressions:
            for node in top.walk():
                if node.kind == "name" and node.value in own:
                    node.kind, node.value, found = "number", "0u", True
    return found


def straight_out(unit, known):
    """"read_setting(at, &value); setting = value;", 'value' read nowhere else: the function leaves it in 'setting'; True if
    there was one"""
    done, bytes_ = False, {one for statement in unit.statements() if statement.kind == "declare" and statement.type == "uint8_t"
                           for one, stars, _ in statement.names if not stars}
    while True:
        look, moved = unit.look(), None
        after = {id(one): other for some in [unit.function.body, *(one for statement in unit.statements()
                                                                   for one in (statement.body, statement.other))]
                 for one, other in zip(some, some[1:])}
        for number_, (atom, place) in enumerate(look.reached.definitions):
            event, uses = atom.events[place], [
                (use, at) for use, at in look.reached.uses.get(number_, []) if use.events[at][0] == "use"
                or len(use.events[at]) < 5 or known.keeps(use.events[at][3], use.events[at][4])]
            then = after.get(id(atom.statement))
            if len(event) < 5 or event[1] not in bytes_ or known.keeps(event[3], event[4]) or len(uses) != 1 or then is None \
                    or uses[0][0].statement is not then or then.kind != "expression" or atom.statement.kind != "expression":
                continue
            node = bare(then.expressions[0])
            if node.kind != "assign" or node.value != "=" or node.parts[0].kind != "name" or node.parts[0].value not in bytes_ \
                    or bare(node.parts[1]).kind != "name" or bare(node.parts[1]).value != event[1]:
                continue
            into, given = node.parts[0].value, bare(event[3].parts[1 + event[4]])
            if given.kind != "unary" or given.value != "&" or into == event[1] or look.reached.reaching[
                    uses[0][0].index, uses[0][1]] != 1 or any(part.kind == "name" and part.value == into
                                                              for part in atom.statement.expressions[0].walk()):
                continue
            given.parts = [name(into)]
            moved = then
            break
        if moved is None:
            return done
        unit.tidy([id(moved)])
        done = True


def variable_given(unit, prototypes):
    """"uint8_t value = value_in;", of a parameter read nowhere else: the parameter is "value"; the prototypes"""
    function = unit.function
    for one in function.params:
        kind, stars, param = one[:3]
        if stars:
            continue
        reads = sum(node.kind == "name" and node.value == param for statement in unit.statements()
                    for top in statement.expressions for node in top.walk())
        for statement in function.body:
            if reads != 1 or statement.kind != "declare" or statement.type != kind:
                continue
            for at, (local, pointed, value) in enumerate(statement.names):
                inner = bare(value) if value is not None else None
                if inner is not None and inner.kind == "cast" and inner.value == kind:
                    inner = bare(inner.parts[0])
                if pointed or inner is None or inner.kind != "name" or inner.value != param:
                    continue
                del statement.names[at]
                statement.expressions = [value for _, _, value in statement.names if value is not None]
                function.body = [some for some in function.body if some.kind != "declare" or some.names]
                new = re.sub(r"_in$", "", param) if Names.PAIR.match(local) else local
                if new in names_in(unit) - {param}:
                    new = local
                for some in unit.statements():
                    for top in some.expressions:
                        for node in top.walk():
                            if node.kind == "name" and node.value == local:
                                node.value = new
                old = unit.head.rstrip("\n").rsplit("\n", 1)[-1]
                line = re.sub(rf"\b{param}\b", new, old)
                function.params = [(*some[:2], new, *some[3:]) if some is one else some for some in function.params]
                unit.set_head(old + "\n", line + "\n")
                prototypes = [text.replace(old + ";", line + ";") for text in prototypes]
                return variable_given(unit, prototypes)
    return prototypes


def variable_set(unit, prototypes):
    """"direction = direction_2;", the first said of a variable, of a parameter read nowhere else: the parameter is it"""
    function = unit.function
    own = {local: statement for statement in function.body if statement.kind == "declare"
           for local, stars, value in statement.names if not stars and number_of(value) == 0}
    for one in function.params:
        plain = re.sub(r"_\d+$", "", one[2])
        if one[1] or plain == one[2] or plain not in own or own[plain].type != one[0]:
            continue
        reads = sum(node.kind == "name" and node.value == one[2] for statement in unit.statements()
                    for top in statement.expressions for node in top.walk())
        first = next((statement for statement in function.body if statement.kind != "declare" and any(
            node.kind == "name" and node.value == plain for inner in statement.walk() for top in inner.expressions
            for node in top.walk())), None)
        if reads != 1 or first is None or first.kind != "expression" or c_of(first.expressions[0]) != f"{plain} = {one[2]}":
            continue
        function.body = [statement for statement in function.body if statement is not first]
        own[plain].names = [some for some in own[plain].names if some[0] != plain]
        own[plain].expressions = [value for _, _, value in own[plain].names if value is not None]
        function.body = [statement for statement in function.body if statement.kind != "declare" or statement.names]
        old = unit.head.rstrip("\n").rsplit("\n", 1)[-1]
        line = re.sub(rf"\b{one[2]}\b", plain, old)
        function.params = [(*some[:2], plain, *some[3:]) if some is one else some for some in function.params]
        unit.set_head(old + "\n", line + "\n")
        prototypes = [text.replace(old + ";", line + ";") for text in prototypes]
        return variable_set(unit, prototypes)
    return prototypes


def given_back(units, fixed, prototypes):
    """(the functions changed, the prototypes): "*p_kept = kept;", where 'kept' is a parameter nothing changes, is said by
    who calls"""
    changed = set()
    for one, unit in units.items():
        function = unit.function
        if one in fixed or function.type != "void" or any(statement.kind == "return" for statement in unit.statements()):
            continue
        params = {param[2]: (place, param) for place, param in enumerate(function.params)}
        for place, (kind, stars, pointer, *_) in enumerate(function.params):
            if kind != "uint8_t" or stars != 1:
                continue
            said = [statement for statement in function.body if statement.kind == "expression"
                    and c_of(statement.expressions[0]).startswith(f"*{pointer} = ")]
            count = Counter(node.value for statement in unit.statements() for top in statement.expressions
                            for node in top.walk() if node.kind == "name")
            if len(said) != 1 or count[pointer] != 1:
                continue
            value = bare(said[0].expressions[0].parts[1])
            if value.kind != "name" or value.value not in params or params[value.value][1][:2] != ("uint8_t", 0) \
                    or count[value.value] != 1:
                continue
            taken = params[value.value][0]
            sites = calls_of(units, one)
            if sites is None or not all(can_say(call, taken, place) for _, _, _, call in sites):
                continue
            for caller, some, statement, call in sites:
                new = Statement("expression", 0)
                target = bare(call.parts[1 + place])
                target = target.parts[0] if target.kind == "unary" and target.value == "&" \
                    else Expression("unary", "*", [target], 0, 0)
                new.expressions = [Expression("assign", "=", [target, call.parts[1 + taken]], 0, 0)]
                some.insert(next(at for at, one_ in enumerate(some) if one_ is statement) + 1, new)
                call.parts = [part for at, part in enumerate(call.parts) if at - 1 not in (place, taken)]
                changed.add(caller)
            function.body = [statement for statement in function.body if statement is not said[0]]
            left = [param for at, param in enumerate(function.params) if at not in (place, taken)]
            prototypes = new_line(unit, left, False, prototypes)
            function.params = left
            changed.add(one)
            break
    return changed, prototypes


def calls_of(units, one):
    """[(function, the list, the statement, the call)] of what calls a function, each a statement; None if one is not"""
    found, seen = [], 0
    for name_, unit in units.items():
        for statement in unit.statements():
            seen += sum(node.kind == "name" and node.value == one for top in statement.expressions for node in top.walk())
        for some in [unit.function.body, *(one_ for statement in unit.statements()
                                           for one_ in (statement.body, statement.other))]:
            for statement in some:
                if statement.kind == "expression" and called(statement.expressions[0]) == one:
                    found.append((name_, some, statement, bare(statement.expressions[0])))
    return found if len(found) == seen else None


def can_say(call, taken, place):
    """True if what the call is given at 'taken' is the same after it, and goes to a variable at 'place'"""
    value, target = bare(call.parts[1 + taken]), bare(call.parts[1 + place])
    if target.kind == "unary" and target.value == "&" and bare(target.parts[0]).kind != "name" \
            or target.kind not in ("unary", "name"):
        return False
    if number_of(value) is not None:
        return True
    others = {node.value for at, part in enumerate(call.parts[1:]) if at not in (taken, place) for node in part.walk()
              if node.kind == "name" and bare(part).kind == "unary"}
    return value.kind == "name" and value.value not in others


# ---- a byte that is always the same ----

def the_same(units, program, written, prototypes, changed):
    """(how many of the new byte parameters every call gives the same number are gone, the prototypes)"""
    done = 0
    while True:
        given, gone = {}, {}                   # (function, place) -> the numbers it is given
        for unit in units.values():
            for statement in unit.statements():
                for node in statement.expressions:
                    for part in node.walk():
                        if called(part) in written:
                            for place, one in enumerate(part.parts[1:]):
                                given.setdefault((called(part), place), set()).add(number_of(one))
        fresh = {(one, place) for one in written for place, param in enumerate(units[one].function.params)
                 if not param[1] and any(param[2] in word.called.values() for word in program.functions[one].webs
                                         if word.param is not None and word.key[1][0] != "*")}
        for (one, place), numbers in sorted(given.items(), key=str):
            if (one, place) in fresh and len(numbers) == 1 and None not in numbers:
                gone.setdefault(one, {})[place] = next(iter(numbers))
        if not gone:
            return done, prototypes
        for unit in units.values():
            for statement in unit.statements():
                for node in statement.expressions:
                    for part in node.walk():
                        if called(part) in gone:
                            part.parts = [one for place, one in enumerate(part.parts) if place - 1 not in gone[called(part)]]
                            changed.add(unit.name)
        for one, places in gone.items():
            unit = units[one]
            params = unit.function.params
            prototypes = new_line(unit, [param for place, param in enumerate(params) if place not in places], False, prototypes)
            unit.function.params = [param for place, param in enumerate(params) if place not in places]
            for place, value in places.items():
                done += 1
                first = Statement("expression", 0)
                first.expressions = [Expression("assign", "=", [name(params[place][2]), number(value)], 0, 0)]
                start = next((at for at, statement in enumerate(unit.function.body) if statement.kind != "declare"),
                             len(unit.function.body))
                unit.function.body.insert(start, first)
                own = Statement("declare", 0)
                own.type, own.names = "uint8_t", [(params[place][2], 0, Expression("number", "0", [], 0, 0))]
                own.expressions = [own.names[0][2]]
                unit.function.body.insert(0, own)
            changed.add(one)
        texts = [unit.text() for unit in units.values()]
        results, known = copies.result_types(texts), copies.Program(texts)
        for one in gone:
            told_numbers(units[one])
            clean(units[one], results, known)
            told_numbers(units[one])


def told_numbers(unit):
    """What is left of the numbers in the function's own arithmetic: "(0u << 8) | row" is "row\""""
    def visit(node):
        node.parts = [visit(part) for part in node.parts]
        if node.kind == "paren" and node.parts[0].kind in ("name", "number"):
            return node.parts[0]
        if node.kind == "binary" and node.value == "|":
            for one, other in (node.parts, node.parts[::-1]):
                if number_of(one) == 0:
                    return other
        return node
    for some in [unit.function.body, *(one for statement in unit.statements() for one in (statement.body, statement.other))]:
        for one, other in zip(some, some[1:]):  # ("step = 0u; step |= table[at];" is "step = table[at];")
            if one.kind == other.kind == "expression" and bare(other.expressions[0]).kind == "assign":
                first, then = bare(one.expressions[0]), bare(other.expressions[0])
                if first.kind == "assign" and first.value == "=" and number_of(first.parts[1]) == 0 and then.value == "|=" \
                        and c_of(first.parts[0]) == c_of(then.parts[0]) and first.parts[0].kind == "name" \
                        and all(node.value != first.parts[0].value for node in then.parts[1].walk()):
                    then.value = "="
    for statement in unit.statements():
        if statement.kind not in ("declare", "case"):
            statement.expressions = [visit(copies.worked_out(node)) for node in statement.expressions]


def by_rule(units, one, rules):
    if one not in units:
        raise SystemExit(f"HALVES: no function named {one}")
    unit, problems = units[one], []
    before, rewriting = unit.look(), Rewriting(unit.function)
    # (a variable a rule declares may start as the place a routine is given)
    unset = rewriting.unset(before) | {new for rule in rules for made in getattr(rule, "declares", ()) for new, _, _ in made.names}
    for rule in rules:
        times = rewriting.apply(rule)
        if times != (rule.times or 1):
            problems.append(f"{one}: {times} times, not {rule.times or 1}, what its rule says: {rule.old!r}")
    try:
        rewriting.check(before, unset)
    except BoardCallError as problem:
        problems.append(str(problem))
    if problems:
        raise SystemExit("HALVES:\n  " + "\n  ".join(problems))
    rewriting.tidy()


# ---- the pass ----

def new_line(unit, params, result, prototypes):
    """The function's first line and its prototype with what it takes and gives now"""
    old = unit.head.rstrip("\n").rsplit("\n", 1)[-1]
    start, words = re.match(r"^(.*)\(([^()]*)\)$", old).groups()
    kept = {tuple(one[:3]): word for one, word in zip(unit.function.params, words.split(", "))}
    said = [kept.get(tuple(one[:3]), f"uint8_t {'*' * one[1]}{one[2]}") for one in params]
    if result:
        start = re.sub(r"\bu?int16_t (?=\w+(?:\(\w+\))?$)", "uint8_t ", start)
    new = f"{start}({', '.join(said) or 'void'})"
    if not any(old + ";" in one for one in prototypes):
        raise SystemExit(f"HALVES: {unit.name}: no prototype")
    unit.set_head(old + "\n", new + "\n")
    return [one.replace(old + ";", new + ";") for one in prototypes]


def tidy(texts, prototypes, parts, opened, said, report=print):
    """The program's C and prototypes ({entry: text}), changed; see plainer.py"""
    first = texts
    count, left, refused, functions, unread = Count(), set(), Counter(), set(), []
    while True:                                # (a byte nobody reads any more may leave another unread)
        texts, prototypes = once(texts, prototypes, parts, opened, said, count, left, refused, functions)
        if not count["again"]:
            break
        before, told = texts, []
        texts, prototypes = demand.demanded_texts(texts, prototypes, parts.handlers, told.append)
        if all(texts[key] == before[key] for key in texts):
            break
        unread += told
        said = {"WHOLE": said.get("WHOLE", {})}
    texts = dict(texts)
    for key in texts:
        if texts[key] != first[key]:
            texts[key], prototypes = without_number(texts[key], first[key], prototypes)
    report(f"halves:     {count['variables', 2]} variables, {count['parameters', 2]} parameters of two bytes in one word are "
           f"the two; {count['variables', 1]} variables, {count['parameters', 1]} parameters and {count['results', 1]} results of "
           f"which one byte is read are that byte; in {len(functions)} functions")
    report(f"            {count['pointers']} pointers a value went in and another came out through are a value and a pointer; "
           f"{count['same']} parameters every call gives the same number are gone; in "
           f"{count['again whole']} functions two bytes are one number again")
    for one in unread:
        report("            " + one)
    if left:
        report("            called by their place: " + ", ".join(sorted(left)))
    if refused:
        report("            as they were: " + ", ".join(f"{times} ({why})" for why, times in refused.most_common()))
    return texts, prototypes


class Count(Counter):
    """What the pass did, and the pointers that go in and out and are left as they are"""

    def __init__(self):
        super().__init__()
        self.numbers = set()


def noise(text):
    """How many casts and shifts by a byte a function has"""
    return len(re.findall(r"\((?:u?int8_t|u?int16_t)\)|<< 8|>> 8", text))


def alone(program, one):
    """True if nothing the function takes, gives or calls is another now"""
    function = program.functions[one]
    if any(word.split and (word.param is not None or word.key[1] == RESULT) for word in function.webs):
        return False
    return not any(word.split for node in Names.nodes(function) if called(node) in program.functions
                   for word in program.functions[called(node)].webs if word.param is not None or word.key[1] == RESULT)


def once(texts, prototypes, parts, opened, said, count, left, refused, functions):
    lines = [*parts.layouts(), *opened.structure.declarations()]
    tables = {item.name: (item.bits, bool(item.signed)) for item in parts.named.tables.values()}
    whole = {one: set(some) for one, some in said.get("WHOLE", {}).items()}
    units, keys = {}, {}
    for key, text in texts.items():
        unit = Unit(text)
        units[unit.name], keys[unit.name] = unit, key
        if not unit.same and unit.function.body:
            raise SystemExit(f"HALVES: {unit.name}: not written back as it was")
    types, changed = Types(lines, tables), set()
    for one, some in said.get("FUNCTIONS", {}).items():
        by_rule(units, one, [Rule(*rule) for rule in some])
        changed.add(one)
    again_whole = set()
    for one, unit in units.items():
        if JOINED.search(unit.text()) and whole_again(unit):
            changed.add(one)
            again_whole.add(one)
    changed |= {one for one, unit in units.items() if numbers_said(unit)}
    before = {one: unit.text() for one, unit in units.items()}
    given, (pointers, prototypes) = prototypes, apart(units, prototypes, parts.handlers, count.numbers)
    started, as_it_was = {one: unit.text() for one, unit in units.items()}, set()
    changed |= {one for one, text in started.items() if text != before[one]}
    while True:
        program = Program(units, types, whole)
        flow = Flow(program)
        Choice(program, flow, parts.handlers)
        split = {word.key[:2] for word in program.words() if word.split and (word.param is not None or word.key[1][0] == "*")}
        useless = {(one, pointer) for one, value, pointer in pointers if not {(one, value), (one, "*" + pointer)} & split}
        if useless:                            # (a number that goes in and out stays one place)
            count.numbers |= useless
            return once(texts, given, parts, opened, said, count, left, refused, functions)
        names = Names(program, flow, said.get("NAMES", {}))
        written, again = {}, False
        for function in program.functions.values():
            if not any(word.split for word in function.webs) and not any(
                    word.split for node in Names.nodes(function) if called(node) in program.functions
                    for word in program.functions[called(node)].webs if word.param is not None or word.key[1] == RESULT):
                continue
            rewrite = Rewrite(program, function)
            try:
                written[function.name] = (rewrite, *rewrite.run())
            except Refused as problem:         # (it stays whole, and the choice is made again)
                refused[problem.why] += 1
                whole.setdefault(problem.word.key[0], set()).add(problem.word.key[1].lstrip("*"))
                again = True
        if not again:
            break
    count["again"] = 0
    for one, (rewrite, body, params) in written.items():
        unit = units[one]
        result = program.functions[one].result
        given = result is not None and result.split
        if given or [param[:3] for param in params] != [param[:3] for param in unit.function.params]:
            prototypes = new_line(unit, params, given, prototypes)
        unit.function.body, unit.function.params = body, params
        if given:
            unit.function.type = "uint8_t"
    all_texts = [unit.text() for unit in units.values()]
    results, known = copies.result_types(all_texts), copies.Program(all_texts)
    for one, (rewrite, *_) in written.items():
        unit = units[one]
        fresh = {new for word in program.functions[one].webs if word.split and word.param is None and word.key[1] != RESULT
                 for new in word.called.values()}
        clean(unit, results, known)
        count["placed"] += in_place(unit, fresh, types, program.functions[one])
        clean(unit, results, known)
        changed.add(one)
        # (a word that was only the function's own, and is said with more casts as a byte, stays as it was)
        if alone(program, one) and noise(unit.text()) > noise(started[one]):
            units[one] = Unit(started[one])
            as_it_was.add(one)
    for one in as_it_was:
        del written[one]
    for word in program.words():
        if word.split and word.key[0] not in as_it_was:
            what = "results" if word.key[1] == RESULT else "parameters" if word.param is not None else "variables"
            count[what, len(word.read)] += 1
    for one in changed - set(written):
        clean(units[one], results, known)
    back, prototypes = given_back(units, parts.handlers, prototypes)
    for one in sorted(back):
        clean(units[one], results, known)
    changed |= back
    same, prototypes = the_same(units, program, written, prototypes, changed)
    count["pointers"] += len(pointers)
    count["same"] += same
    count["again whole"] += len(again_whole)
    texts_now = [unit.text() for unit in units.values()]
    results, known = copies.result_types(texts_now), copies.Program(texts_now)
    for one in changed:
        if never_set(units[one]):
            told_numbers(units[one])
            clean(units[one], results, known)
        prototypes = variable_set(units[one], variable_given(units[one], prototypes))
    # (and the functions of the rounds before this one: what no one reads is gone from them now)
    for one in sorted(changed | functions & set(units)):
        same_again = [id(statement) for statement in units[one].statements() if statement.kind == "expression"
                      and bare(statement.expressions[0]).kind == "assign" and bare(statement.expressions[0]).value == "="
                      and bare(statement.expressions[0]).parts[0].kind == "name"
                      and c_of(bare(statement.expressions[0]).parts[0]) == c_of(bare(bare(statement.expressions[0]).parts[1]))]
        if same_again:                         # ("line = line;")
            units[one].tidy(same_again)
            changed.add(one)
        if "&" in units[one].text() and straight_out(units[one], known):
            clean(units[one], results, known)
            changed.add(one)
    done = {key: units[one].text() if one in changed else texts[key] for one, key in keys.items()}
    count["again"] = sum(done[key] != texts[key] for key in texts)
    left |= {f"{word.key[0]}.{word.key[1]}" for word in names.left}
    functions |= set(written)
    return done, prototypes
