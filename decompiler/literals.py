# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        literals.py
Description: plain numbers with no suffix where C gives the same value without it
Version:     0.1.0
Created:     30-12-2026
Modified:    30-12-2026
Author:      Sebastian Toyos

The decompiler works in unsigned numbers of 32 bits, and says so in each: "timer = 0u", "(flags & 0x80u) != 0u". Bytes and
words are an int in C's sums, and nearly none of them gets near where the two differ. This step says them as a person would:

  - Suffixes     a number loses its "u" where the C does the same without it: the value with it and without it are followed
                 from there up through the expression (casts.py: its types, its ranges, its Relation) until they are the same
                 for certain, or are stored, compared or handed over the same. It stays where they may differ, and where the
                 sum would leave what an int has, or a negative number would be shifted right, which C leaves to the compiler.
                 The named numbers (ram.h) are followed the same way from every place that uses them.
  - questions()  a test of bits is one where only its being 0 counts: "if (flags & 0x80)", "if (!(flags & 0x80))". Where its
                 value is kept it stays a comparison; what counts or numbers something is compared with a number.
  - shorter(), folded(), negated()   two tests of one variable that one says, "z < 0 || z < 0u"; two numbers that are one,
                 "0x81 + 1"; "0 - x", which is "-x".
  - casts.py's dropped() once more, for the casts only an unsigned number beside them asked for.
  - brackets()   the parentheses: those C needs, those of "&", "|", "^", "<<" and ">>" beside another operator, of a sum that
                 is shifted and of "&&" in a "||", which who reads needs; no others.

What only the game can say of a number's range is in casts.py's rules (HEADERS, RANGES), which 'said' has too.
"""
import re
from collections import Counter, defaultdict

from .c_text import BINARY, Expression
from .casts import COMPARES, MOST, TOP, Body, Relation, Types, Value, dropped, headers_of, number, of_type
from .copies import bare, said
from .leftovers import Unit
from .units import names_in

NUMBER = re.compile(r"\b(0[xX][0-9A-Fa-f]+|\d+)[uU]\b")
DEFINED = re.compile(r"[ \t]*#define (\w+)(?:\([^()]*\))?[ \t]+(.*?)[ \t]*(?:/\*.*)?$")    # (a named number's line)
BITS = {"&", "|", "^", "<<", ">>"}
TESTS = {"<": int.__lt__, "<=": int.__le__, ">": int.__gt__, ">=": int.__ge__, "==": int.__eq__, "!=": int.__ne__}
FOLDED = {"+": int.__add__, "-": int.__sub__, "*": int.__mul__, "&": int.__and__, "|": int.__or__}


class Declared(Types):
    """What the program declares, records with pointers in them too"""

    def __init__(self, headers, rules):
        kept = re.compile(r"^(\t+)(?:const )?(?:struct )?(\w+) \*(\w+(?:\[\w+\])?;)", re.M)
        super().__init__([kept.sub(r"\1struct pointer_to__\2 \3", text) for text in headers], rules)
        for fields in self.records.values():
            for name, kind in fields.items():
                inner = kind[1] if kind and kind[0] == "array" else kind
                if inner and inner[0] == "struct" and inner[1].startswith("pointer_to__"):
                    to = inner[1][len("pointer_to__"):]
                    inner = "pointer", self.kind(to) or ("struct", to)
                    fields[name] = ("array", inner) if kind[0] == "array" else inner

    def add(self, function):
        """A function of the program as its own first line has it: one that only its file has is in no header"""
        self.functions.setdefault(function.name, (self.kind(function.type, function.stars),
                                                  [self.kind(kind, stars) for kind, stars, *_ in function.params]))

    def is_place(self, name):
        """True for NAME_ADDRESS, a place of the program's data: write_program has yet to say it as the processor does"""
        return name.endswith("_ADDRESS") and name in self.macros and self.macros[name][0] is None


class Same(Body):
    """A function's expressions, whose numbers lose their "u" one by one"""
    why = None        # (what the last one that stays is in the way of)

    def expand(self, node):
        found = super().expand(node)
        if found:                               # (a type the macro is given: "((const type *)...)")
            macro = self.types.macros[node.value if node.kind == "name" else node.parts[0].value]
            given = dict(zip(macro[0] or (), node.parts[1:]))
            for inner in found[0].walk():
                if inner.kind == "cast":
                    inner.value = re.sub(r"\w+", lambda word: given[word[0]].value if word[0] in given
                                         and given[word[0]].kind == "name" else word[0], inner.value)
        return found

    def worked(self, node):
        if node.kind == "name" and node.value not in self.names and self.types.is_place(node.value):
            return Value(False, 0, 0xFFFF)
        return super().worked(node)

    def binary(self, mark, place, relation, beside, read):
        if mark in ("<<", ">>") and place == 1 and relation.equal:
            return True                         # (what a value is shifted by has no part in the result's type)
        if mark in ("==", "!=") and relation.bits == 32:
            return True                         # (two numbers of 32 bits are equal where their bits are, whatever their signs)
        if mark == ">>" and relation.new.signed and not relation.old.signed and relation.new.low < 0:
            self.why = "a negative number shifted right"
            return False
        result = super().binary(mark, place, relation, beside, read)
        if result is False:
            self.why = self.reason(mark, place, relation, self.value(beside))
        return result

    @staticmethod
    def reason(mark, place, relation, other):
        if other is None:
            return "beside what has no known value"
        if mark in COMPARES:
            return "a comparison that goes around 0"
        return {"<<": "a shift that reaches the top bit"}.get(mark, "a sum or product an int may not have" if mark in "+-*"
                                                                   else f"\"{mark}\" of what may be negative")

    def reaches(self, statement, way, number):
        """True if the number at the end of the way does the same without its "u" """
        self.why = "no use casts.py knows"
        if number > MOST:
            self.why = "more than an int has"
            return False
        if statement[0].kind == "case":
            return True                         # (it takes the type of what the switch is of)
        return self.same(statement, way, Relation(32, True, Value(False, number, number), Value(True, number, number)))


def ways(top):
    """(a node of an expression, the way to it)"""
    waiting = [(top, [])]
    while waiting:
        node, way = waiting.pop()
        yield node, way
        waiting += [(part, way + [(node, at)]) for at, part in enumerate(node.parts)]


class Written:
    """Declarations as they were, their named numbers as they are now: 'plain' {name: (what it stood for, what it does)}"""

    def __init__(self, declarations, plain):
        self.declarations, self.plain = declarations, plain

    def __call__(self):
        return ["\n".join(map(self.line, text.split("\n"))) for text in self.declarations()]

    def line(self, line):
        found = DEFINED.match(line)
        return line.replace(*self.plain[found[1]], 1) if found and found[1] in self.plain else line


def value_of(text):
    return int(text.rstrip("uU"), 0)


class Suffixes:
    def __init__(self, bodies, types):
        self.bodies, self.types = bodies, types
        self.left, self.places = Counter(), []

    # ---- the named numbers ----

    def named(self, lines):
        """{a named number of the lines: (what it stands for, the same without the "u" no use of it needs)}"""
        macros = self.types.macros
        names = {found[1]: macros[found[1]][1] for found in map(DEFINED.match, lines)
                 if found and NUMBER.search(found[2]) and found[1] in macros and macros[found[1]][1] == found[2]
                 and not self.types.is_place(found[1])}

        def said_with(name, seen):              # (all it stands for, however far)
            for word in re.findall(r"\w+", macros[name][1]):
                if word in macros and word not in seen:
                    seen.add(word)
                    said_with(word, seen)
            return seen
        behind = {name: said_with(name, {name}) & set(names) for name in macros}
        uses = defaultdict(list)                # {a named number: the places of the C that have it, or what is said with it}
        for body in self.bodies:
            for statement, top, at in body.tops():
                for node, way in ways(top):
                    if node.kind == "name" and node.value in behind and node.value not in body.names:
                        for name in behind[node.value]:
                            uses[name].append((body, (statement, at), way, node))
        again = True
        while again:
            again = False
            for name in names:
                for number in range(len(NUMBER.findall(macros[name][1])) - 1, -1, -1):
                    if self.unneeded(name, number, uses[name]):
                        params, text = macros[name]
                        end = list(NUMBER.finditer(text))[number].end()
                        macros[name] = params, text[:end - 1] + text[end:]
                        self.types.trees.clear()
                        for body, *_ in uses[name]:
                            body.values, body.expanded = {}, {}
                        again = True
        return {name: (text, macros[name][1]) for name, text in names.items() if macros[name][1] != text}

    def unneeded(self, name, number, uses):
        """True if no use of a named number changes without the 'number'th "u" of what it stands for"""
        for body, statement, way, node in uses:
            if way and way[-1][0].kind == "call" and way[-1][1] == 0:
                node, way = way[-1][0], way[:-1]
            for inner, literal in self.inside(body, node, name, number):
                if literal is None or not body.reaches(statement, way + inner, value_of(literal.value)):
                    return False
        return True

    def inside(self, body, node, name, number):
        """The ways from what a named number stands for, at 'node', down to the 'number'th "u" of 'name' in it"""
        found = body.expand(node)
        if not found:
            called = node.value if node.kind == "name" else node.parts[0].value
            if called == name or name in re.findall(r"\w+", self.types.macros[called][1]):
                yield [], None                  # (what it stands for is no expression)
            return
        if (node.value if node.kind == "name" else node.parts[0].value) == name:
            given = {id(part) for part in node.parts[1:]}
            literals = [(way, one) for one, way in ways(found[0]) if one.kind == "number" and "u" in one.value.lower()
                        and not any(id(outer) in given for outer, _ in way) and id(one) not in given]
            literals.sort(key=lambda one: one[1].start)
            yield literals[number]
            return
        for one, way in ways(found[0]):
            if one.kind == "name" and one.value in self.types.macros:
                if way and way[-1][0].kind == "call" and way[-1][1] == 0:
                    one, way = way[-1][0], way[:-1]
                for inner, literal in self.inside(body, one, name, number):
                    yield way + inner, literal

    # ---- the functions' ----

    def plain(self, body):
        """The numbers of a function that need no "u" without it (and those of one digit as the others are)"""
        for _, top, _ in body.tops():
            for node in top.walk():
                if node.kind == "number" and re.match(r"0[xX]\d(?![0-9A-Fa-f])", node.value):
                    node.value = node.value[2:]
                    body.unit.changed = True
        waiting = [((statement, at), way, node) for statement, top, at in body.tops() for node, way in ways(top)
                   if node.kind == "number" and "u" in node.value]
        while waiting:
            kept = []
            for statement, way, node in waiting:
                if body.reaches(statement, way, value_of(node.value)):
                    node.value = node.value.rstrip("uU")
                    for outer in [node, *(outer for outer, _ in way)]:
                        body.values.pop(id(outer), None)
                    if any(outer.kind == "call" for outer, _ in way):
                        body.values = {}        # (what a macro stands for has the number too)
                    body.unit.changed = True
                else:
                    kept.append((statement, way, node, body.why))
            if len(kept) == len(waiting):
                self.left.update(why for *_, why in kept)
                self.places += [f"{body.unit.name}: {said(way[0][0] if way else node)}: {why}" for _, way, node, why in kept]
                return
            waiting = [one[:3] for one in kept]


# ---- tests of bits ----

def asked(statement, way):
    """True where only whether the value is 0 counts"""
    for node, at in reversed(way):
        if node.kind == "paren":
            continue
        return node.kind == "unary" and node.value == "!" or node.kind == "binary" and node.value in ("&&", "||") \
            or node.kind == "ternary" and at == 0
    return statement[0].kind in ("if", "while", "do") or statement[0].kind == "for" and statement[1] == 0


def become(node, other):
    """The node is another one, where it is"""
    node.kind, node.value, node.parts = other.kind, other.value, other.parts


def questions(body):
    count = 0
    for statement, top, at in body.tops():
        for node, way in list(ways(top)):
            if node.kind != "binary" or node.value not in ("==", "!=") or not asked((statement, at), way):
                continue
            left, right = (bare(part) for part in node.parts)
            if left.kind != "binary" or left.value not in ("&", "|") or right.kind != "number" or value_of(right.value):
                continue
            bits = Expression(left.kind, left.value, left.parts, 0, 0)
            become(node, bits if node.value == "!=" else
                   Expression("unary", "!", [Expression("paren", None, [bits], 0, 0)], 0, 0))
            count += 1
    if count:
        body.values, body.expanded, body.unit.changed = {}, {}, True
    return count


def shorter(body):
    """Two tests of one variable that one says, "z < 0 || z < 0u" and "x != 0 && x >= 0": tried with each of its values; how many"""
    count = 0
    for _, top, _ in body.tops():
        for node in list(top.walk()):
            if node.kind != "binary" or node.value not in ("&&", "||"):
                continue
            tests = [(bare(part), bare(part).kind == "binary" and bare(part).value in COMPARES) for part in node.parts]
            if not all(test for _, test in tests):
                continue
            tests = [(test.value, *map(bare, test.parts)) for test, _ in tests]
            variable, kind = tests[0][1], body.kind(tests[0][1])
            if any(limit.kind != "number" for *_, limit in tests) or any(inner.kind not in ("name", "member") for inner in variable.walk()) \
                    or said(variable) != said(tests[1][1]) or not kind or kind[0] != "int" or kind[1] > 16:
                continue
            values = of_type(kind)
            values = range(values.low, values.high + 1)
            limits = [body.value(limit) for *_, limit in tests]
            one, other = ([TESTS[mark](value if limit.signed else value % TOP, limit.low) for value in values]
                          for (mark, *_), limit in zip(tests, limits))
            wanted = [a and b if node.value == "&&" else a or b for a, b in zip(one, other)]
            for mark, limit in ((mark, limit) for limit in sorted({limit.low for limit in limits}) for mark in TESTS):
                if limit <= MOST and all(TESTS[mark](value, limit) == want for value, want in zip(values, wanted)):
                    become(node, Expression("binary", mark, [variable, Expression("number", number(limit), [], 0, 0)], 0, 0))
                    body.values, body.expanded, body.unit.changed = {}, {}, True
                    count += 1
                    break
    return count


def folded(body):
    """Two plain numbers as the one they make, "1 + 1", "0xFF & 0x7F"; how many"""
    count = 0
    for _, top, _ in body.tops():
        for node, _ in reversed(list(ways(top))):
            sides = [bare(part) for part in node.parts]
            if node.kind == "binary" and node.value in FOLDED and all(re.fullmatch(r"0[xX][0-9A-Fa-f]+|\d+", side.value or "")
                                                                      and side.kind == "number" for side in sides):
                value = FOLDED[node.value](*(value_of(side.value) for side in sides))
                if 0 <= value <= MOST:
                    become(node, Expression("number", number(value), [], 0, 0))
                    count += 1
    if count:
        body.values, body.expanded, body.unit.changed = {}, {}, True
    return count


def negated(body):
    """"0 - x" of an int is "-x"; how many"""
    count = 0
    for _, top, _ in body.tops():
        for node in list(top.walk()):
            if node.kind == "binary" and node.value == "-" and bare(node.parts[0]).kind == "number" \
                    and bare(node.parts[0]).value == "0" and bare(node.parts[1]).kind in ("name", "member", "call", "index"):
                become(node, Expression("unary", "-", [bare(node.parts[1])], 0, 0))
                body.unit.changed = True
                count += 1
    return count


# ---- parentheses ----

def needed(outer, at, inner):
    """True if an expression as a part of another is in parentheses: where C, or who reads it, needs them"""
    kind, mark = outer.kind, outer.value
    if inner.kind in ("binary", "ternary", "assign"):
        if kind in ("unary", "cast", "postfix", "member"):
            return True
        if kind in ("index", "call"):
            return at == 0
        if kind == "ternary":
            if inner.kind == "binary":
                return at == 0 and inner.value in BITS
            return inner.kind == "assign" or at < 2
        if kind != "binary":
            return False
        if inner.kind != "binary":
            return True
        mine, its = BINARY[inner.value], BINARY[mark]
        if mine < its or mine == its and at == 1:
            return not (mark == inner.value and mark in ("&&", "||"))
        if inner.value == mark:
            return mark in ("/", "%", "<<", ">>") or mark in COMPARES
        if inner.value in BITS or mark in BITS:
            return True
        if mine == its:
            return mark not in ("+", "-")       # ("(x / 8) * 8")
        return mark == "||"  and inner.value == "&&" or mark in COMPARES and inner.value in COMPARES
    if inner.kind in ("unary", "cast"):
        if kind in ("index", "call") and at == 0 or kind in ("member", "postfix"):
            return True
        return inner.kind == "unary" and inner.value in ("-", "+", "&") and (
            kind == "unary" and mark == inner.value or kind == "binary" and at == 1 and mark == inner.value)
    return False


def brackets(body):
    """The parentheses of a function; (how many go, how many come)"""
    gone = come = 0

    def visit(node, statement):
        nonlocal gone, come
        for at, part in enumerate(node.parts):
            inner = bare(part)
            visit(inner, statement)
            want, have = needed(node, at, inner), part.kind == "paren"
            if want != have or have and part.parts[0] is not inner:
                gone += have and not want
                come += want and not have
                node.parts[at] = Expression("paren", None, [inner], 0, 0) if want else inner
    for statement, top, at in list(body.tops()):
        inner = bare(top)
        visit(inner, statement)
        if inner is not top and not (inner.kind == "assign" and statement.kind != "expression"):
            become(top, inner)
            gone += 1
    if gone or come:
        body.values, body.expanded, body.unit.changed = {}, {}, True
    return gone, come


# ---- the program ----

def suffixes_in(texts, numbers):
    # (the places of the data are not this pass's: Declared.is_place)
    numbers = [re.sub(r"^[ \t]*#define \w+_ADDRESS[ \t].*$", "", text, flags=re.M) for text in numbers]
    plain = [re.sub(r"/\*.*?\*/|\"[^\"\n]*\"", " ", text, flags=re.S) for text in [*texts, *numbers]]
    return sum(len(NUMBER.findall(text)) for text in plain), sum(len(re.findall(r"[=!]= 0u?\b(?!x)", text)) for text in plain)


def tidy(texts, prototypes, parts, opened, rules):
    """The program's C and prototypes ({entry: text}), changed; see plainer.py"""
    headers = headers_of(parts, opened, prototypes, rules)
    types = Declared(headers, rules)
    for one, value in names_in(headers).items():
        types.macros.setdefault(one, (None, str(value)))
    before = suffixes_in(texts.values(), [*parts.numbers, *parts.layouts(), *opened.structure.declarations()])
    units = {key: Unit(text) for key, text in texts.items()}
    for unit in units.values():
        if not unit.same and unit.function.body:
            raise SystemExit(f"literals: {unit.name}: not written back as it was")
        types.add(unit.function)
    bodies = {key: Same(unit, types) for key, unit in units.items()}
    suffixes = Suffixes(bodies.values(), types)
    numbers, structure = parts.numbers, opened.structure
    plain = suffixes.named("\n".join([*numbers, *parts.layouts(), *structure.declarations()]).split("\n"))
    parts.numbers = Written(lambda: numbers, plain)()
    parts.layouts, structure.declarations = Written(parts.layouts, plain), Written(structure.declarations, plain)
    asks = pairs = casts = sums = minus = gone = come = 0
    for body in bodies.values():
        pairs += shorter(body)
        suffixes.plain(body)
        casts += sum(dropped(body).values())    # (what only the unsigned numbers beside it asked for)
        asks += questions(body)
        sums += folded(body)
        minus += negated(body)
        less, more = brackets(body)
        gone, come = gone + less, come + more
    texts = {key: bodies[key].unit.text() if bodies[key].unit.changed else text for key, text in texts.items()}
    after = suffixes_in(texts.values(), [*parts.numbers, *parts.layouts(), *opened.structure.declarations()])
    print(f"literals:   {before[0]} numbers with a \"u\" before, {after[0]} now; {before[1]} compared with 0 before, {after[1]} now: "
          f"{asks} tests of bits; {pairs} two in one; {casts} casts gone; {sums} of two numbers; {minus} negated; parentheses: {gone} gone, {come} put")
    print("literals:   those that stay: " + ", ".join(f"{count} {why}" for why, count in suffixes.left.most_common()))
    for one in suffixes.places:
        print(f"            {one}")
    return texts, prototypes
