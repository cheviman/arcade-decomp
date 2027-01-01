# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        flags.py
Description: what is only true or false is a bool
Version:     0.1.0
Created:     30-12-2026
Modified:    30-12-2026
Author:      Sebastian Toyos

A processor says yes or no with a bit of its status, and the C that comes from it with a number: "uint32_t found = 0;",
"if (found == 0u)", "return 1u;". Here what only ever is 0 or 1 is a bool, and is written as one:

  - Program.settle()  which variables, parameters, results and places a function is given to write only ever take 0 and 1: all
                      of them to begin with, and out goes each one that is written anything else, or that shares its type
                      with one that is out, until none is.
  - Program.kept()    the bytes of the program's state that are set and cleared, and only asked whether they are 0: they stay
                      the bytes they are, and are asked as a flag is ("if (ram.paused)").
  - Given             a flag a function is given that is always the same to all who read what comes of it is no parameter, and
                      one that nothing sets is what it is declared with: "remove(object, false)".
  - Plain             the C of a function with them: "!found" for "found == 0u", "true" for "1u", "(cell & 0x80u) != 0u" for
                      "cell >> 7", "a != b || c" for "(a ^ b) | c".
  - Folding           "if (a == b) return true; return false;" is "return a == b;"; the same of a flag set on both sides of an
                      if; an answer kept only to be asked right after is asked where it comes.
  - Turned            a flag that says what is not, and is mostly asked the other way ("!no_job"), says what is.

What the C cannot tell the game may ('said', plain_rules/flags.py): ANSWERS, the functions of the runtime that give 0 or 1;
NUMBERS, the bytes of the state that look like a flag and count something; FLAGS, those that are one though they are given
other numbers too; TURNED, {a flag's name: (the name of its opposite, the functions that answer it)}; HEADERS, RANGES and
CALM as casts.py and loops.py have them.
"""
import re
from collections import Counter, defaultdict

from . import casts, loops
from .c_text import Expression, Statement
from .casts import INTS, placed, places_of, without_parens
from .copies import bare, number_of, said as written
from .leftovers import Unit, write_back

BOOL = ("bool",)
NUMBERS = {INTS[name] for name in ("uint8_t", "int8_t", "uint16_t", "int16_t", "uint32_t", "int32_t")}
TYPE_OF = {kind: name for name, kind in INTS.items() if name.endswith("_t") and name != "size_t"}
FLIPPED = {"==": "!=", "!=": "==", "<": ">=", ">=": "<", ">": "<=", "<=": ">"}
LOGICAL = {"|": "||", "&": "&&", "^": "!="}
STEPS = ("++", "--")


def node_of(kind, value, *parts):
    return Expression(kind, value, list(parts), 0, 0)


def number(value):
    return node_of("number", value)


def name(value):
    return node_of("name", value)


def binary(mark, left, right):
    made = node_of("binary", mark, None, None)
    made.parts = [placed(made, 0, bare(left)), placed(made, 1, bare(right))]
    return made


def no(node):
    """"!node" """
    made = node_of("unary", "!", None)
    made.parts = [placed(made, 0, bare(node))]
    return made


def does(node):
    """Whether working an expression out does something, or may"""
    return any(one.kind in ("call", "assign") or one.kind in ("unary", "postfix") and one.value in STEPS for one in node.walk())


def steps(node):
    return node.kind in ("unary", "postfix") and node.value in STEPS


# ---- the whole program ----

class Program:
    """What each function's variables, parameters and results are ever given"""

    def __init__(self, texts, prototypes, headers, said):
        self.types = casts.Types(headers, said)
        self.said, self.prototypes = said, list(prototypes)
        self.answers = set(said.get("ANSWERS", ()))
        missing = self.answers - set(self.types.functions)
        if missing:
            raise SystemExit(f"flags: ANSWERS has {sorted(missing)[0]}, and the program has none")
        self.keys, self.bodies = {}, {}
        for key, text in texts.items():
            unit = Unit(text)
            if not unit.same and unit.function.body:
                raise SystemExit(f"flags: {unit.name}: not written back as it was")
            self.keys[key] = unit.name
            self.bodies[unit.name] = casts.Body(unit, self.types)
        self.lines = {}
        for at, line in enumerate(self.prototypes):
            found = re.search(r"(\w+)\([^()]*\);", line)
            if found:
                self.lines[found[1]] = at
        self.flags, self.state = set(), set()
        self.written_only = {}

    def look(self):
        """What is written where: 'written' {what: [(function, expression, or a word for what is no value)]}"""
        self.places = {name: casts.Places(body) for name, body in self.bodies.items()}
        self.written, self.ties = defaultdict(list), []
        called, named = set(), set()
        for own, body in self.bodies.items():
            places = self.places[own]
            self.ties += places.pairs
            for key in places.loose:
                self.written[key].append((own, "handed on"))
            for statement, top, at in body.tops():
                if statement.kind == "return":
                    self.written["result", own].append((own, top))
                for node, way in places_of(top):
                    if node.kind == "call" and node.parts[0].kind == "name" and node.parts[0].value in self.bodies:
                        other = node.parts[0].value
                        called.add(other)
                        for param, given in zip(self.types.params[other], node.parts[1:]):
                            self.written["local", other, param].append((own, given))
                    elif node.kind == "name" and node.value in self.bodies and node.value not in body.names \
                            and not (way and way[-1][0].kind == "call" and way[-1][1] == 0):
                        named.add(node.value)
                    if node.kind == "assign" or steps(node):
                        key = places.keys.get(id(node.parts[0])) or places.keys.get(id(bare(node.parts[0])))
                        if key:
                            plain = node.kind == "assign" and node.value in ("=", "|=", "&=", "^=")
                            self.written[key].append((own, node.parts[1] if plain else node))
            for statement in body.statements():
                for one, stars, value in statement.names if statement.kind == "declare" else ():
                    self.written["local", own, one].append((own, value if value is not None else "not set"))
        for own, body in self.bodies.items():
            for _, _, param, *_ in body.function.params:
                if own not in called or own in named:
                    self.written["local", own, param].append((own, "called from outside"))

    def kind(self, key):
        """The type of the number a key is of, or None"""
        what, owner, *rest = key
        if what == "result":
            return self.types.functions[owner][0] if owner in self.types.functions else None
        if what == "field":
            return self.types.records.get(owner, {}).get(rest[0])
        kind = self.bodies[owner].names.get(rest[0]) if owner in self.bodies else None
        return kind[1] if what == "to" and kind and kind[0] == "pointer" else kind

    def yes_or_no(self, own, node):
        """Whether an expression of a function is 0 or 1 whatever happens, if what is in 'flags' is"""
        node = bare(node)
        if node.kind == "ternary":
            return all(self.yes_or_no(own, part) for part in node.parts[1:])
        if node.kind == "binary" and node.value in LOGICAL:
            sides = [self.yes_or_no(own, part) for part in node.parts]
            if all(sides) or node.value == "&" and any(sides):
                return True
        if node.kind == "assign" and node.value == "=":
            return self.yes_or_no(own, node.parts[1])
        if node.kind == "call" and node.parts[0].kind == "name" and node.parts[0].value in self.answers:
            return True
        key = self.places[own].keys.get(id(node))
        if key is not None and key in self.flags:
            return True
        value = self.bodies[own].value(node)
        return value is not None and value.low >= 0 and value.high <= 1

    def settle(self):
        """'flags': what only ever is 0 or 1"""
        self.look()
        flags = self.flags = set()
        for own, body in self.bodies.items():
            for one, kind in body.names.items():
                if kind in NUMBERS or kind == BOOL:
                    flags.add(("local", own, one))
                elif kind and kind[0] == "pointer" and kind[1] in NUMBERS | {BOOL} and one not in self.types.constant[own]:
                    flags.add(("to", own, one))
            if self.types.functions[own][0] in NUMBERS | {BOOL}:
                flags.add(("result", own))
        while True:
            out = {key for key in flags for own, node in self.written.get(key, ())
                   if isinstance(node, str) or steps(node) or not self.yes_or_no(own, node)}
            out |= {one for pair in self.ties for one, other in (pair, pair[::-1]) if one in flags and other not in flags}
            if not out:
                break
            flags -= out
        # (a number that happens to be 0 or 1, a colour or an index: what is done with it says so, not what it is given)
        while True:
            out = {key for key in flags if self.kind(key) != INTS["uint32_t"] and self.kind(key) != BOOL and self.counts(key)}
            out |= {one for pair in self.ties for one, other in (pair, pair[::-1]) if one in flags and other not in flags}
            if not out:
                return
            flags -= out

    def counts(self, key):
        """Whether something reads 'key' as a number, not as a yes or a no; or nothing asks it"""
        asked = False
        for own, places in self.places.items():
            if key[0] in ("local", "to") and own != key[1]:
                continue
            body = self.bodies[own]
            for statement, at, way, node in places.found.get(key, ()):
                way = without_parens(way)
                parent, part = way[-1] if way else (None, 0)
                if parent is not None and part == 0 and (parent.kind == "assign" or steps(parent)):
                    continue
                into = self.goes(body, statement, at, way)
                if into == "test" or into in self.flags or into and into[0] != "field" and self.kind(into) == BOOL:
                    asked = True
                elif into is None and parent is None and statement.kind == "expression":
                    continue
                else:
                    return True
        return not asked

    def goes(self, body, statement, at, way):
        """Where the value of a place goes: "test", what is asked whether it is 0; the key of what takes it; or None"""
        way = without_parens(way)
        if not way:
            if statement.kind in ("if", "while", "do") or statement.kind == "for" and at == 0 and len(statement.expressions) == 2:
                return "test"
            if statement.kind == "return":
                return "result", body.unit.name
            if statement.kind == "declare":
                return "local", body.unit.name, [one for one in statement.names if one[2] is not None][at][0]
            return None
        parent, part = way[-1]
        if parent.kind == "binary" and parent.value in ("==", "!=") and part == 0 and number_of(parent.parts[1]) == 0 \
                or parent.kind == "unary" and parent.value == "!" or parent.kind == "binary" and parent.value in ("&&", "||") \
                or parent.kind == "ternary" and part == 0:
            return "test"
        if parent.kind == "ternary":
            return self.goes(body, statement, at, way[:-1])
        if parent.kind == "assign" and parent.value == "=" and part == 1:
            left = bare(parent.parts[0])
            return self.places[body.unit.name].keys.get(id(parent.parts[0])) or self.places[body.unit.name].keys.get(id(left)) \
                or self.key(body, left)
        if parent.kind == "call" and part and parent.parts[0].kind == "name":
            params = self.types.params.get(parent.parts[0].value, ())
            return ("local", parent.parts[0].value, params[part - 1]) if part <= len(params) else None
        return None

    def key(self, body, node):
        """What a place is, by a key as those of casts.Places"""
        node = bare(node)
        if node.kind == "unary" and node.value == "*" and bare(node.parts[0]).kind == "name":
            kind = body.names.get(bare(node.parts[0]).value)
            return ("to", body.unit.name, bare(node.parts[0]).value) if kind and kind[0] == "pointer" else None
        if node.kind == "name":
            return ("local", body.unit.name, node.value) if node.value in body.names else None
        if node.kind == "call" and node.parts[0].kind == "name":
            return "result", node.parts[0].value
        if node.kind == "member":
            base = body.kind(node.parts[0])
            base = base[1] if base and base[0] == "pointer" else base
            return ("field", base[1], node.value.lstrip("->.")) if base and base[0] == "struct" else None
        return None

    def kept(self):
        """'state': the fields that are only set, cleared and asked; 'only', those that never are but 0 and 1"""
        writes, others, asked = defaultdict(list), set(), set()
        for own, body in self.bodies.items():
            places = self.places[own]
            others |= {key for key in places.loose if key[0] == "field"}
            others |= {key for pair in places.pairs for key in pair if key[0] == "field"}
            for key, found in places.found.items():
                if key[0] != "field":
                    continue
                for statement, at, way, node in found:
                    way = without_parens(way)
                    parent, part = way[-1] if way else (None, 0)
                    if parent is not None and part == 0 and (parent.kind == "assign" or steps(parent)):
                        writes[key].append((own, parent))
                        if len(way) == 1 and statement.kind == "expression":
                            continue
                        others.add(key)
                    elif self.goes(body, statement, at, way) == "test":
                        asked.add(key)
                    else:
                        others.add(key)
        only, yes, no_ = set(), set(self.said.get("FLAGS", ())), set(self.said.get("NUMBERS", ()))
        for key in asked - others:
            if self.kind(key) not in NUMBERS:
                continue
            if f"{key[1]}.{key[2]}" in yes:
                yes.discard(f"{key[1]}.{key[2]}")
                self.state.add(key)
                continue
            if not writes[key]:
                continue
            marks = {parent.value if parent.kind != "assign" else parent.value if parent.value != "=" else
                     "0/1" if self.yes_or_no(own, parent.parts[1]) else
                     "all" if number_of(parent.parts[1]) in (0xFF, 0xFFFF) or written(bare(parent.parts[1])) == "-1" else "number"
                     for own, parent in writes[key]}
            if marks <= {"0/1", "all", "++"}:
                self.state.add(key)
                if marks == {"0/1"}:
                    only.add(key)
        counted = {key for key in self.state if f"{key[1]}.{key[2]}" in no_}
        for what, wrong in (("FLAGS", yes), ("NUMBERS", no_ - {f"{key[1]}.{key[2]}" for key in counted})):
            if wrong:
                raise SystemExit(f"flags: {what} has {sorted(wrong)[0]}, which is not a byte that is only asked whether it is 0")
        self.state -= counted
        self.only = only & self.state

    def only_written(self, event):
        """Whether "&found", handed to a call ('event', see copies.Way), is only written there: every way out of the function has
        written the result back, and nothing reads what it was"""
        if event[0] != "both" or len(event) < 5 or event[3].parts[0].kind != "name":
            return False
        own, at = event[3].parts[0].value, event[4]
        if (own, at) not in self.written_only:
            self.written_only[own, at] = own in self.bodies and self.always_written(self.bodies[own], at)
        return self.written_only[own, at]

    @staticmethod
    def always_written(body, at):
        pointer = body.function.params[at][2]
        backs = {id(statement) for statement in body.statements() if write_back(statement, pointer) is not None}
        named = sum(node.kind == "name" and node.value == pointer for _, top, _ in body.tops() for node in top.walk())
        way = body.unit.look().way
        ends = {atom.index for atom in way.ends}
        seen, pending = set(), [way.entry]
        while pending:
            atom = pending.pop()
            if atom.index in seen or atom.statement is not None and id(atom.statement) in backs:
                continue
            if atom.index in ends:
                return False
            seen.add(atom.index)
            pending += atom.after
        return named == len(backs) > 0

    def halved(self):
        """A variable that is 0 or FF, and only asked which, is 0 or 1"""
        self.look()
        for own, body in self.bodies.items():
            for one, kind in body.names.items():
                key = "local", own, one
                writes = [node for _, node in self.written.get(key, ())]
                if kind != INTS["uint8_t"] or any(isinstance(node, str) for node in writes) \
                        or not {number_of(node) for node in writes} <= {0, 0xFF} or key in {one for pair in self.ties for one in pair} \
                        or 0xFF not in {number_of(node) for node in writes}:
                    continue
                asks = []
                for statement, at, way, node in self.places[own].found[key]:
                    way = without_parens(way)
                    parent, part = way[-1] if way else (None, 0)
                    if parent is not None and parent.kind == "assign" and part == 0:
                        continue
                    if parent is not None and parent.kind == "unary" and parent.value == "~" and len(way) > 2 \
                            and way[-2][0].kind == "cast" and way[-2][0].value == "uint8_t" \
                            and way[-3][0].kind == "binary" and way[-3][0].value in ("==", "!=") and number_of(way[-3][0].parts[1]) == 0:
                        asks.append((way[-3][0], node))
                    elif self.goes(body, statement, at, way) != "test":
                        break
                else:
                    for test, node in asks:
                        test.value, test.parts[0] = FLIPPED[test.value], node
                    for node in writes:
                        if number_of(node):
                            bare(node).value = "1u"
                    body.unit.changed = True
                    body.settle()

    def one_bit(self):
        """A variable that keeps one bit of a number, and is only asked whether it is there, is that question's answer:
        "facing_left = (object->flags & FACES_LEFT) != 0u;" """
        self.look()
        tied = {one for pair in self.ties for one in pair}
        for own, body in self.bodies.items():
            changed = False
            for one, kind in body.names.items():
                key = "local", own, one
                writes = [bare(node) if not isinstance(node, str) else node for _, node in self.written.get(key, ())]
                masks = [node for node in writes if not isinstance(node, str) and self.masked(body, node)]
                if kind not in NUMBERS or key in tied or not masks \
                        or any(isinstance(node, str) or node not in masks and number_of(node) != 0 for node in writes):
                    continue
                if any(self.goes(body, statement, at, way) != "test" for statement, at, way, _ in self.places[own].found[key]
                       if not (without_parens(way) and without_parens(way)[-1][0].kind == "assign" and without_parens(way)[-1][1] == 0)):
                    continue
                for node in masks:
                    kept = Expression(node.kind, node.value, node.parts, node.start, node.end)
                    node.value, node.parts = "!=", [node_of("paren", None, kept), number("0u")]
                changed = True
            if changed:
                body.unit.changed = True
                body.settle()

    @staticmethod
    def masked(body, node):
        """Whether it is "x & N", N one bit"""
        if node.kind != "binary" or node.value != "&":
            return False
        value = body.value(node.parts[1])
        return value is not None and value.low == value.high and bin(value.low).count("1") == 1

    # ---- the types ----

    def retype(self):
        """Each of 'flags' a bool; {what it was: how many}"""
        count, locals_ = Counter(), defaultdict(set)
        for key in sorted(self.flags):
            what, owner, *rest = key
            old = self.kind(key)
            if old == BOOL:
                continue
            old = TYPE_OF[old]
            body, one = self.bodies[owner], rest[0] if rest else None
            function = body.function
            params = [param[2] for param in function.params]
            body.unit.changed = True
            if what == "result":
                count["results"] += 1
                self.types.functions[owner] = BOOL, self.types.functions[owner][1]
                function.type = "bool"
                self.head(body.unit, rf"^(\W*){old} (?={owner}\()", r"\1bool ")
            elif one in params:
                count["parameters" + " by address" * (what == "to")] += 1
                at = params.index(one)
                stars = function.params[at][1]
                self.types.functions[owner][1][at] = ("pointer", BOOL) if stars else BOOL
                function.params[at] = ("bool", *function.params[at][1:])
                self.head(body.unit, rf"\b{old} (?={re.escape('*' * stars)}{one}\b)", "bool ")
            else:
                count["variables"] += 1
                locals_[owner].add(one)
        for own, names in locals_.items():
            redeclared(self.bodies[own].function.body, names)
        for own, body in self.bodies.items():
            body.settle()
        return count

    def head(self, unit, old, new):
        """The function's first line, and its prototype"""
        before, line = unit.head.rstrip("\n").rpartition("\n")[::2]
        place = self.lines[unit.name]
        made, count = re.subn(old, new, line)
        if count != 1 or line + ";" not in self.prototypes[place]:
            raise SystemExit(f"flags: {unit.name}: its first line is not as its prototype: {line}")
        unit.head = unit.head.replace(line + "\n", made + "\n")
        self.prototypes[place] = self.prototypes[place].replace(line + ";", made + ";")


def redeclared(statements, names):
    """The variables of 'names' declared as flags, together and in the order they had: after the declaration the first is in"""
    for statement in statements:
        redeclared(statement.body, names)
        redeclared(statement.other, names)
    found = [(at, one) for at, statement in enumerate(statements) if statement.kind == "declare"
             for one in statement.names if one[0] in names or statement.type == "bool" and casts.plain(one[2])]
    if not any(one[0] in names for _, one in found):
        return
    plain = [one for _, one in found if casts.plain(one[2])]
    done, together = [], None
    for statement in statements:
        if statement.kind != "declare" or not any(one in statement.names for _, one in found):
            done.append(statement)
            continue
        rest = [one for one in statement.names if not any(one is other for _, other in found)]
        own = [one for one in statement.names if not any(one is other for other in [*rest, *plain])]
        if rest:
            done.append(declaration(statement.type, rest))
        if plain and together is None:
            together = declaration("bool", plain)
            done.append(together)
        done += [declaration("bool", [one]) for one in own]
    statements[:] = done


def declaration(kind, names):
    made = Statement("declare", 0)
    made.type, made.names = kind, names
    made.expressions = [one[2] for one in names if one[2] is not None]
    return made


# ---- how a function says it ----

class Plain:
    """A function's tests and values of what is a flag, as one writes them"""

    def __init__(self, program, body):
        self.program, self.body, self.count = program, body, Counter()

    # ---- what an expression is ----

    def flag(self, node):
        """Whether an expression is a yes or a no: 0 or 1, and nothing else"""
        node = bare(node)
        if node.kind == "binary":
            if node.value in casts.COMPARES or node.value in ("&&", "||"):
                return True
            return node.value in LOGICAL and all(self.flag(part) for part in node.parts)
        if node.kind == "unary" and node.value == "!":
            return True
        if node.kind == "ternary":
            return all(self.flag(part) for part in node.parts[1:])
        if node.kind == "name" and node.value in ("true", "false"):
            return True
        if node.kind in ("name", "call"):
            own = node.value if node.kind == "name" else node.parts[0].value if node.parts[0].kind == "name" else None
            if own in self.program.answers:
                return True
            if own in self.program.types.macros and own not in self.body.names and own not in casts.MACROS:
                found = self.body.expand(node)
                return bool(found) and self.flag(found[0])
        return self.body.kind(node) == BOOL

    def state(self, node):
        """Whether it is a byte of the state that is a flag"""
        node = bare(node)
        return node.kind == "member" and self.program.key(self.body, node) in self.program.state

    def context(self, statement, at, way):
        """What is wanted of a place: "test", whether it is 0; "flag", a yes or a no; None, its number"""
        goes = self.program.goes(self.body, statement, at, way)
        if goes == "test":
            parent, _ = without_parens(way)[-1] if without_parens(way) else (None, 0)
            return None if parent is not None and parent.kind == "binary" and parent.value in ("==", "!=") else "test"
        if goes is None:
            return None
        if goes[0] == "field":
            return "byte" if goes in self.program.only else None
        kind = self.program.kind(goes) if goes[1] in self.program.bodies else None
        if kind is None and goes[0] == "local":
            params = self.program.types.params.get(goes[1], ())
            kind = self.program.types.functions[goes[1]][1][params.index(goes[2])] if goes[2] in params else None
        return "flag" if kind == BOOL else None

    # ---- the opposite ----

    def opposite(self, node):
        """What is true where 'node' is not"""
        node = bare(node)
        if node.kind == "binary" and node.value in FLIPPED:
            by = number_of(node.parts[1])
            if node.value in ("==", "!=") and by == 0 and (self.flag(node.parts[0]) or self.state(node.parts[0])):
                return bare(node.parts[0]) if node.value == "==" else self.opposite(node.parts[0])
            return node_of("binary", FLIPPED[node.value], *node.parts)
        if node.kind == "binary" and node.value in ("&&", "||"):
            return binary("||" if node.value == "&&" else "&&", *(self.opposite(part) for part in node.parts))
        if node.kind == "unary" and node.value == "!":
            return bare(node.parts[0])
        if node.kind == "name" and node.value in ("true", "false"):
            return name("false" if node.value == "true" else "true")
        if self.flag(node) or self.state(node):
            return no(node)
        return binary("==", node, number("0u"))

    def truth(self, node):
        """A test as a value that is yes or no"""
        node = bare(node)
        if self.flag(node):
            return node
        if self.state(node):
            return node
        known = number_of(node)
        if known is not None:
            return name("true" if known else "false")
        return binary("!=", self.bit(node), number("0u"))

    def bit(self, node):
        """"cell >> 7" of a byte and "(flags >> 3) & 1u", of which only being 0 counts, as the bit of the number they ask"""
        by, inner = None, node
        if node.kind == "binary" and node.value == "&" and number_of(node.parts[1]) == 1:
            inner = bare(node.parts[0])
        one = inner is not node
        if inner.kind == "binary" and inner.value == ">>":
            by, what = number_of(inner.parts[1]), bare(inner.parts[0])
            kind = self.body.kind(what)
            if by and kind and kind[0] == "int" and not kind[2] and (one and by < kind[1] or by == kind[1] - 1):
                return binary("&", what, number(f"0x{1 << by:X}u" if by > 3 else f"{1 << by}u"))
        return node

    # ---- one place ----

    def plainer(self, statement, at, node, way):
        """Another way to say a node there, or None"""
        kind, wanted = node.kind, self.context(statement, at, way)
        if kind == "binary" and node.value in ("==", "!="):
            left, by = bare(node.parts[0]), number_of(node.parts[1])
            if by in (0, 1) and self.flag(left):
                return left if (node.value == "!=") == (by == 0) else self.opposite(left)
            if by == 0 and self.state(left):
                if node.value == "==":
                    return no(left)
                return left if wanted is not None else None
            if by == 0 and node.value == "!=" and wanted == "test" and left.kind == "unary" and left.value == "!":
                return left
            right = bare(node.parts[1])
            if right.kind == "name" and right.value in ("true", "false") and self.flag(left):
                return left if (node.value == "==") == (right.value == "true") else self.opposite(left)
        if kind == "binary" and node.value in LOGICAL and wanted is not None and all(self.flag(part) for part in node.parts):
            if node.value == "^" and number_of(node.parts[1]) == 1:
                return self.opposite(node.parts[0])
            if node.value == "^" or not does(node.parts[1]):
                return binary(LOGICAL[node.value], *node.parts)
        if kind == "binary" and node.value == "^" and number_of(node.parts[1]) == 1 and wanted is not None and self.flag(node.parts[0]):
            return self.opposite(node.parts[0])
        if kind == "unary" and node.value == "!":
            inner = bare(node.parts[0])
            if inner.kind == "binary" and (inner.value in FLIPPED or inner.value in ("&&", "||")) \
                    or inner.kind == "unary" and inner.value == "!" and (wanted is not None or self.flag(inner.parts[0])):
                return self.opposite(inner)
        if kind == "ternary" and wanted is not None and wanted != "byte":
            test, one, other = (bare(part) for part in node.parts)
            ends = [number_of(part) if part.kind == "number" else {"true": 1, "false": 0}.get(part.value) if part.kind == "name"
                    else None for part in (one, other)]
            if ends == [1, 0]:
                return test if wanted == "test" else self.truth(test)
            if ends == [0, 1]:
                return self.opposite(test)
            if ends[1] == 0 and (self.flag(one) or wanted == "test"):
                return binary("&&", test, one)
            if ends[0] == 1 and (self.flag(other) or wanted == "test"):
                return binary("||", test, other)
        if wanted in ("flag", "byte"):
            known = number_of(node)
            if kind == "number" and known in (0, 1):
                return name("true" if known else "false")
            if wanted == "flag" and kind in ("binary", "cast", "index", "member", "call", "name", "unary") \
                    and not self.flag(node) and not self.state(node) and self.body.kind(node) != BOOL:
                return self.truth(node.parts[0] if kind == "cast" and self.body.value(node.parts[0]) is not None
                                  and self.body.value(node.parts[0]).high <= 1 else node)
        return None

    def run(self):
        """Every place of the function; how many changed"""
        body = self.body
        for statement, top, at in list(body.tops()):
            if statement.kind == "case":
                continue
            again = True
            while again:
                again = False
                for node, way in places_of(statement.expressions[at]):
                    if node.kind == "paren":
                        continue
                    made = self.plainer(statement, at, node, way)
                    if made is not None:
                        body.put((statement, at), without_parens(way), made)
                        self.count["places"] += 1
                        again = True
                        break
        return self.count


# ---- a flag that is always given the same ----

class Given:
    """A flag a function is given that every caller who reads what comes of it gives the same is no parameter"""

    def __init__(self, program):
        self.program = program

    def run(self):
        """How many are none any more"""
        named = {node.value for body in self.program.bodies.values() for _, top, _ in body.tops() for node, way in places_of(top)
                 if node.kind == "name" and node.value in self.program.bodies and not (way and way[-1][0].kind == "call" and way[-1][1] == 0)}
        count, again = 0, True
        while again:
            again = False
            self.sites = defaultdict(list)
            for own, body in self.program.bodies.items():
                for statement, top, at in body.tops():
                    for node, way in places_of(top):
                        if node.kind == "call" and node.parts[0].kind == "name" and node.parts[0].value in self.program.bodies:
                            self.sites[node.parts[0].value].append((own, statement, node, without_parens(way)))
            for own, body in self.program.bodies.items():
                for at, param in enumerate(body.function.params):
                    if ("local", own, param[2]) in self.program.flags and not param[1] and self.sites[own] and own not in named:
                        value = self.value(own, at)
                        if value is not None:
                            self.take_out(own, at, value)
                            count, again = count + 1, True
                            break
                if again:
                    break
        return count

    def never_set(self):
        """A flag that keeps what it is declared with is that; how many"""
        count = 0
        for own, body in self.program.bodies.items():
            params = {param[2] for param in body.function.params}
            starts = {one: number_of(value) if value.kind == "number" else {"true": 1, "false": 0}.get(value.value)
                      for statement in body.statements() if statement.kind == "declare" and statement.type == "bool"
                      for one, stars, value in statement.names if not stars and value is not None and one not in params}
            reads = defaultdict(list)
            for statement, top, _ in body.tops():
                for node, way in places_of(top):
                    if node.kind != "name" or node.value not in starts:
                        continue
                    parent, part = without_parens(way)[-1] if without_parens(way) else (None, 0)
                    if parent is not None and (parent.kind == "assign" and part == 0 or steps(parent) or parent.kind == "unary" and parent.value == "&"):
                        starts.pop(node.value)
                    else:
                        reads[node.value].append(node)
            gone = [one for one in reads if starts.get(one) is not None]
            for one in gone:
                for node in reads[one]:
                    node.value = "true" if starts[one] else "false"
            if gone:
                body.unit.tidy()
                body.settle()
                count += len(gone)
        return count

    def value(self, own, at):
        """What it always is, or None"""
        body = self.program.bodies[own]
        look, one = body.unit.look(), body.function.params[at][2]
        first = next(number_ for number_, (atom, place) in enumerate(look.reached.definitions)
                     if atom is look.way.entry and atom.events[place][1] == one)
        uses = [use.statement for use, _ in look.reached.uses.get(first, ())]
        # (what it is matters to who reads the answer alone, if all that is done with it is to answer it)
        answered = all(statement is not None and statement.kind == "return" and written(bare(statement.expressions[0])) == one
                       for statement in uses)
        given = {self.given(caller, call.parts[at + 1]) for caller, statement, call, way in self.sites[own]
                 if uses and not (answered and not way and statement.kind == "expression")}
        return (given or {False}).pop() if len(given) < 2 and None not in given else None

    def given(self, own, node):
        """True or false, if that is all an argument ever is"""
        node, body = bare(node), self.program.bodies[own]
        if node.kind != "name":
            return {0: False, 1: True}.get(number_of(node))
        writes = self.program.written.get(("local", own, node.value), ())
        if ("local", own, node.value) not in self.program.flags or node.value in [param[2] for param in body.function.params]:
            return None
        values = {number_of(value) if not isinstance(value, str) else None for _, value in writes}
        return False if values == {0} else True if values == {1} else None

    def take_out(self, own, at, value):
        """The parameter is a variable of the function's, with that in it"""
        program, body = self.program, self.program.bodies[own]
        one = body.function.params.pop(at)[2]
        program.types.functions[own][1].pop(at)
        program.types.params[own].pop(at)
        program.head(body.unit, rf"(?:, bool {one}\b|\bbool {one}, |\bbool {one}(?=\)))", "" if body.function.params else "void")
        if any(node.kind == "name" and node.value == one for _, top, _ in body.tops() for node in top.walk()):
            made = Statement("declare", 0)
            made.type, made.names, made.expressions = "bool", [(one, 0, name("true" if value else "false"))], []
            body.function.body.insert(0, made)
        for caller in {caller for caller, *_ in self.sites[own]} | {own}:
            for site, _, call, _ in self.sites[own]:
                if site == caller:
                    call.parts.pop(at + 1)
            self.program.bodies[caller].unit.tidy()
            self.program.bodies[caller].settle()


class Turned:
    """A flag, with the parameters by address and the answers it comes from, as its opposite"""

    def __init__(self, program, old, new, functions):
        self.program, self.old, self.new = program, old, new
        self.names = {old: new, f"p_{old}": f"p_{new}"}
        self.keys = {key for key in program.flags if key[0] != "result" and key[2] in self.names}
        self.keys |= {("result", one) for one in functions if ("result", one) in program.flags
                      and not any(key[1] == one and key[0] == "to" for key in self.keys)}
        if not self.keys:
            raise SystemExit(f"flags: TURNED has {old}, and no flag is called so")
        for pair in program.ties:
            for one, other in (pair, pair[::-1]):
                if one in self.keys and other not in self.keys:
                    raise SystemExit(f"flags: TURNED: {'.'.join(one[1:])} is given to {'.'.join(other[1:])}, of another name")

    def run(self):
        program = self.program
        # (what a variable is declared with is asked of every function as it was)
        self.unasked = {key for key in self.keys if key[0] == "local" and self.unread(program.bodies[key[1]], key[2])}
        for own in sorted({key[1] for key in self.keys} | {own for own, body in program.bodies.items() if any(
                node.kind == "call" and ("result", written(node.parts[0])) in self.keys
                for _, top, _ in body.tops() for node in top.walk())}):
            self.turn(program.bodies[own])
        for own in {key[1] for key in self.keys if key[0] != "result"}:
            body = program.bodies[own]
            for at, param in enumerate(body.function.params):
                if param[2] in self.names:
                    body.function.params[at] = (*param[:2], self.names[param[2]], *param[3:])
                    program.types.params[own][at] = self.names[param[2]]
                    program.head(body.unit, rf"\b{param[2]}\b", self.names[param[2]])
        for own in {key[1] for key in self.keys}:
            self.program.bodies[own].settle()
        program.flags = {(*key[:2], self.names[key[2]]) if key in self.keys and key[0] != "result" else key for key in program.flags}

    def turn(self, body):
        """What a function gives them, and what it makes of them, the other way round"""
        own, plain = body.unit.name, Plain(self.program, body)
        ours = {key for key in self.keys if key[1] == own}
        body.unit.changed = True
        given, read = [], []
        for statement, top, at in body.tops():
            if statement.kind == "return" and ("result", own) in ours:
                given.append((statement, at, [], top))
            if statement.kind == "declare":
                one = [name for name in statement.names if name[2] is not None][at][0]
                if ("local", own, one) in ours - self.unasked:
                    given.append((statement, at, [], top))
            for node, way in places_of(top):
                if node.kind == "assign" and self.program.key(body, node.parts[0]) in ours:
                    if node.value != "=":
                        raise SystemExit(f"flags: TURNED: {own}: {written(node)}")
                    given.append((statement, at, way + [(node, 1)], node.parts[1]))
                key = self.program.key(body, node) if node.kind in ("name", "call", "unary") else None
                if key not in self.keys or key[0] != "result" and key not in ours or key[0] == "to" and node.kind == "name":
                    continue
                outer = without_parens(way)
                parent, part = outer[-1] if outer else (None, 0)
                if parent is not None and (parent.kind == "assign" and part == 0 or parent.kind == "unary" and parent.value == "&"):
                    continue
                read.append((statement, at, way, node))
        inside = {id(node) for *_, node in read}
        for statement, at, way, node in read:
            if any(bare(value) is node for *_, value in given) or not way and statement.kind == "expression":
                continue
            body.put((statement, at), without_parens(way), no(node))
        for statement, at, way, value in given:
            if id(bare(value)) not in inside:
                body.put((statement, at), without_parens(way), plain.opposite(value))
        for statement in body.statements():
            for top in statement.expressions:
                for node in top.walk():
                    if node.kind == "name" and node.value in self.names:
                        node.value = self.names[node.value]
            if statement.kind == "declare":
                statement.names = [(self.names.get(name, name), stars, value) for name, stars, value in statement.names]
        body.settle()

    def unread(self, body, one):
        """Whether nothing reads what a variable is declared with: every function that is handed it writes it on every way"""
        look = body.unit.look()
        for number_, (atom, place) in enumerate(look.reached.definitions):
            if atom.statement is None or atom.statement.kind != "declare" or atom.events[place][1] != one:
                continue
            for use, there in look.reached.uses.get(number_, ()):
                if not self.program.only_written(use.events[there]):
                    return False
        return True


# ---- the statements ----

class Folding(loops.Tidier):
    """The statements a flag took that need none"""

    def __init__(self, program, body, facts, effects):
        super().__init__(body.unit, facts, effects)
        self.program, self.body = program, body
        self.plain = Plain(program, body)

    def run(self):
        for _ in range(2000):
            self.look()
            if self.inlined():
                pass
            elif any(self.sides(statements) or self.asked(statements) for statements in list(self.bodies(self.unit.function.body))):
                self.count["answers without an if"] += 1
                self.unit.changed = True
            else:
                break
            self.body.settle()
            self.plain.run()
        for statement in self.body.statements():
            if statement.kind == "if":
                statement.body, statement.other = self.bare_branch(statement.body), self.bare_branch(statement.other)
        return self.count

    @staticmethod
    def bare_branch(branch):
        """A branch's statements, without braces around a simple one alone"""
        inner = branch[0].body if len(branch) == 1 and branch[0].kind == "block" else ()
        return inner if len(inner) == 1 and inner[0].kind in ("expression", "return", "jump") else branch

    def definitions(self):
        """Those of loops.Tidier of a flag; a call that only writes the variable does not read it"""
        for order, (atom, place) in enumerate(self.reached.definitions):
            pair = self.look_at.assigned(atom, place)
            if pair is None or atom.index not in self.reached.live or self.types.names.get(pair[0]) != ("bool", 0):
                continue
            uses = [(one, at) for one, at in self.reached.uses.get(order, []) if not self.program.only_written(one.events[at])]
            if uses and all(self.reached.reaching[one.index, at] == 1 and one.events[at][0] == "use" for one, at in uses):
                yield atom, pair[0], pair[1], [(one, one.events[at][2]) for one, at in uses]

    def constant(self, node):
        """true or false of an expression that is one of them, or None"""
        node = bare(node)
        return {"true": True, "false": False}.get(node.value) if node.kind == "name" else None

    def sides(self, statements):
        """"if (a) return true; return false;" and "if (a) found = true; else found = false;", as what they say; whether there was one"""
        for at, statement in enumerate(statements):
            if statement.kind != "if" or len(statement.body) != 1:
                continue
            one = self.lone(statement.body[0])
            other = self.lone(statement.other[0]) if len(statement.other) == 1 else None
            after = statements[at + 1] if at + 1 < len(statements) and not statement.other else None
            if after is not None and after.kind == "return":
                other = after
            if one is None or other is None or one.kind != other.kind:
                continue
            if one.kind == "return" and one.expressions and other.expressions and self.unit.function.type == "bool":
                values = one.expressions[0], other.expressions[0]
            elif one.kind == "expression" and other is not after and all(
                    side.expressions[0].kind == "assign" and side.expressions[0].value == "=" for side in (one, other)) \
                    and written(one.expressions[0].parts[0]) == written(other.expressions[0].parts[0]) \
                    and self.body.kind(one.expressions[0].parts[0]) == BOOL and not does(one.expressions[0].parts[0]):
                values = one.expressions[0].parts[1], other.expressions[0].parts[1]
            else:
                continue
            ends = self.constant(values[0]), self.constant(values[1])
            if None in ends or ends[0] == ends[1]:
                continue
            test = statement.expressions[0]
            value = self.plain.truth(test) if ends[0] else self.plain.opposite(test)
            made = Statement(one.kind, 0)
            made.expressions = [bare(value) if one.kind == "return" else node_of("assign", "=", one.expressions[0].parts[0], bare(value))]
            statements[at:at + 1 + (other is after)] = [made]
            return True
        return False

    def asked(self, statements):
        """"if (!found) return found;", as "return false;", and "found = a; if (found) found = b;", as "found = a && b;"; whether there
        was one"""
        for at, statement in enumerate(statements):
            if statement.kind == "if" and at and self.said_before(statement, statements[at - 1]):
                return True
            if statement.kind != "if" or len(statement.body) != 1 or statement.other:
                continue
            test, inside = bare(statement.expressions[0]), self.lone(statement.body[0])
            holds = not (test.kind == "unary" and test.value == "!")
            found = test if holds else bare(test.parts[0])
            if inside is None or found.kind != "name" or self.types.names.get(found.value) != ("bool", 0):
                continue
            if inside.kind == "return" and inside.expressions and written(bare(inside.expressions[0])) == found.value:
                inside.expressions = [name("true" if holds else "false")]
                return True
            before = statements[at - 1] if at else None
            if before is not None and self.sets(before, found.value) and self.sets(inside, found.value):
                values = before.expressions[0].parts[1], inside.expressions[0].parts[1]
                if any(node.kind == "name" and node.value == found.value for node in values[1].walk()):
                    continue
                before.expressions[0].parts[1] = binary("&&" if holds else "||", *values)
                del statements[at]
                return True
        return False

    def said_before(self, statement, before):
        """"found = a < b; if (a >= b) { found = false; ... }", as "found = a < b; if (!found) { ... }"; whether it was so"""
        found = before.expressions[0].parts[0] if before.kind == "expression" and before.expressions[0].kind == "assign" else None
        if found is None or found.kind != "name" or self.types.names.get(found.value) != ("bool", 0) or not self.sets(before, found.value):
            return False
        value, test, changed = bare(before.expressions[0].parts[1]), bare(statement.expressions[0]), False
        if value.kind == "binary" and not self.effects.does(value) and not any(node.kind == "name" and node.value == found.value for node in value.walk()):
            for said, made in ((value, name(found.value)), (bare(self.plain.opposite(value)), no(name(found.value)))):
                if written(said) == written(test):
                    statement.expressions, changed = [made], True
        holds = {found.value: "true", f"!{found.value}": "false"}.get(written(bare(statement.expressions[0])))
        inside = statement.body[0].body if len(statement.body) == 1 and statement.body[0].kind == "block" else statement.body
        if holds and len(inside) > 1 and self.sets(inside[0], found.value) and written(bare(inside[0].expressions[0].parts[1])) == holds:
            del inside[0]
            changed = True
        return changed

    @staticmethod
    def sets(statement, name):
        """Whether it is "name = value;" """
        node = statement.expressions[0] if statement.kind == "expression" else None
        return node is not None and node.kind == "assign" and node.value == "=" and written(node.parts[0]) == name

    @staticmethod
    def lone(statement):
        """The only statement of a branch, or None"""
        while statement.kind == "block" and len(statement.body) == 1:
            statement = statement.body[0]
        return statement if statement.kind in ("return", "expression") else None


# ---- the program ----

WHEN = r"(?=(?:when|once|if|while|where|past)\b)"
SPOKEN = ((rf"\bcarry(\s+)clear\s+{WHEN}", r"false\1"), (rf"\bcarry(\s+)set\s+{WHEN}", r"true\1"), (rf"\bcarry(\s+){WHEN}", r"true\1"),
          (rf"\bCarry(\s+)(?:set\s+)?{WHEN}", r"True\1"), (r"(?<=\()carry(?:\s+set)?(?=[:)])", "true"),
          (r"\bcarry(?=\s+and\s+\w+\s+when\b)", "true"), (r"(?<=: )carry set(?=,)", "true"))


def spoken(head):
    """A function's comment, which says "carry" where the C says true or false now"""
    for what, new in SPOKEN:
        head = re.sub(what, new, head)
    return re.sub(r"(\b[Ww]hether\b[^.;]*?)\s+\(true\)", r"\1", head)


def tidy(texts, prototypes, parts, opened, said):
    """The program's C and prototypes ({entry: text}), changed; see plainer.py"""
    return flagged(texts, prototypes, casts.headers_of(parts, opened, prototypes, said), said,
                   lambda lines: loops.Facts(lines, parts, opened))


def flagged(texts, prototypes, headers, said, facts_of, report=print):
    """'headers': what declares what the C names, as text; 'facts_of': loops.Facts of the prototypes it is given"""
    program = Program(texts, prototypes, headers, said)
    count = Counter()
    program.halved()
    program.one_bit()
    program.settle()
    program.kept()
    count.update(program.retype())
    count["parameters that were always the same"] = Given(program).run()
    count["variables that were always the same"] = Given(program).never_set()
    for body in program.bodies.values():
        count.update(Plain(program, body).run())
    for old, (new, functions) in said.get("TURNED", {}).items():
        Turned(program, old, new, functions).run()
        count["flags the other way round"] += 1
    for body in program.bodies.values():
        if body.unit.changed:
            Plain(program, body).run()
    facts = facts_of(program.prototypes)
    effects = loops.Effects({own: body.unit for own, body in program.bodies.items()}, facts, said)
    for own, body in program.bodies.items():
        if body.unit.changed:
            count.update(Folding(program, body, facts, effects).run())
        if program.types.functions[own][0] == BOOL or ("pointer", BOOL) in program.types.functions[own][1]:
            made = spoken(body.unit.head)
            count["comments"] += made != body.unit.head
            body.unit.head = made
    report("flags:      " + ", ".join(f"{number} {what}" for what, number in count.most_common())
           + f"; {len(program.state)} bytes of the state asked as flags")
    return {key: program.bodies[own].unit.text() if program.bodies[own].unit.changed else texts[key]
            for key, own in program.keys.items()}, program.prototypes
