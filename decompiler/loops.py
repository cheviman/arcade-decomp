# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        loops.py
Description: loops and steps as a person writes them: no counter saved to be compared, no variable used once for nothing
Version:     0.1.0
Created:     30-12-2026
Modified:    30-12-2026
Author:      Sebastian Toyos

A processor changes memory through a register, and the C keeps the register as a variable: "timer = object->timer;
object->timer = timer - 1u; if (timer == 1u)". This pass writes what it does:

  - counted()   a variable that holds what a place of the memory had before a step: the step is the place's own, and what
                was asked of the old value is asked of the new one: "object->timer--; if (object->timer == 0u)".
  - stored()    a value worked out in a variable, put in a place and read again: worked out into the place, and read there.
  - in_place()  a place read into a variable, stepped there and put back, with nothing else looking: stepped where it is;
                and one whose value the branches of an if put in a variable first: put in the place by each.
  - inlined()   a variable given a value once and read once, a little later: the value where it is read.
  - answered()  "if (a == b) x = 1u; else x = 0u;" is "x = a == b;".
  - turned()    a do whose counter goes from a number to a number is a for.
  - tested()    "object->timer--; if (object->timer == 0u)" is "if (--object->timer == 0u)".

Each is done where it can be told that nothing changes: no step on any way from where a value was read to where it is read
now writes there. What a step writes is known by its place: a field of a structure (Place: which structure, from which byte
to which), a variable of the work RAM, or, for a call, what the function it calls and those that one calls write (Effects);
what the pass does not know of writes anywhere. Two pointers to one structure point at the same record or at two that do
not overlap: two fields of it are never the same byte. Widths count: a value goes without its variable only where the
variable's type changed nothing (Types, kept()).

The game's file says ('said'): CALM, the functions of the runtime that write nothing of the game's memory; BANKS, those of
its macros that read the data through the bank chosen.
"""
import copy
import re
from collections import Counter

from . import copies, pointers
from .c_text import BINARY, Expression, Statement, parse
from .copies import bare, number_of, opposite, said as written
from .leftovers import Unit

ANY = ("any", 0, 0)                 # any byte of the game's memory
BANK = ("bank", 0, 1)               # what bank of the data is there
OUT = ("out", 0, 1)                 # a variable of a caller's, through a pointer
WIDTH = 118                         # a line's columns, a tab being 4
LEFT = re.compile(r"(?:^|_)(?:left|to_go|remaining)(?:_|$)")    # (a counter that goes down by its name)
KEPT = re.compile(r"(?:saved|kept|old|passed)_|_(?:copy|back|before|was|again)$")
INTEGER = re.compile(r"(u?)int(\d+)_t$")
COMPARES = ("==", "!=", "<", ">", "<=", ">=")
ADDITIVE = ("+", "-")
TRUTHS = COMPARES + ("&&", "||")


def width(kind):
    """The bits of a type, or 0 where it is no integer's of a known width"""
    found = INTEGER.match(kind[0]) if kind and not kind[1] else None
    return int(found[2]) if found else 0


def signed(kind):
    return not kind[0].startswith("u")


def number(value):
    return Expression("number", f"{value}u" if value < 10 else f"0x{value:X}u", [], 0, 0)


def macro(name):
    return name.upper() == name and not name.startswith("_")


# the macros that write a record's fields (every other one only says a value or a place): board.py writes them
FIELD_WRITERS = ("CLEAR_FIELDS", "COPY_FIELDS")


def called(node):
    return node.parts[0].value if node.kind == "call" and node.parts[0].kind == "name" else None


# ---- what the program's names are ----

class Facts:
    """The structures' fields, the work RAM's variables, the tables and what each function takes and gives"""

    def __init__(self, prototypes, parts, opened):
        self.structs = {}
        self.read_structs("\n".join(parts.layouts()))
        self.ram, self.arrays = {}, {}
        for name, field in opened.structure.fields.items():
            kind = f"struct {field.record}" if field.record else f"{'' if field.signed else 'u'}int{field.bits}_t"
            self.ram[name] = field.address, field.size, kind, bool(field.count)
            if field.record:
                self.arrays[kind] = name
        self.macros = {}
        for struct in pointers.STRUCTS:
            self.macros[struct.upper()] = ("const " if struct in pointers.ROM_STRUCTS else "") + f"struct {struct}"
        self.tables = {name: f"const struct {struct}" for name, struct in pointers.RECORD_TABLES.values()}
        for item in parts.named.tables.values():
            if item.indexed:
                self.tables[item.name] = f"const {'' if item.signed else 'u'}int{item.bits}_t"
        self.tables.update({name: "const struct" for name in getattr(parts, "records", ()) if name not in self.tables})
        self.gives, self.takes = {}, {}
        self.links = {re.search(r"(\w+)\(", line)[1] for line in getattr(parts, "links", ())}    # (ram.h's, by links.py)
        text = re.sub(r"/\*.*?\*/", "", "\n".join([*prototypes, *getattr(parts, "links", ())]), flags=re.S)
        for line in re.findall(r"^[a-z].*;$", text, re.M):
            function, = parse(line)
            self.gives[function.name] = function.type, function.stars
            self.takes[function.name] = [(kind, stars) for kind, stars, *_ in function.params]

    def read_structs(self, text):
        lines = iter(line.strip() for line in re.sub(r"/\*.*?\*/", "", text, flags=re.S).split("\n"))
        for line in lines:
            found = re.fullmatch(r"struct (\w+)", line)
            if found:
                next(lines)
                self.structs[found[0]] = self.members(lines, False)[0]

    def members(self, lines, union):
        """({field: (its first byte, its bytes, its type, its own fields)}, the bytes of all), up to the closing brace"""
        found, at, most = {}, 0, 0
        for line in lines:
            if line.startswith("}"):
                self.closing = line
                return found, most if union else at
            one = re.fullmatch(r"(struct \w+|\w+) (\w+)(?:\[(\w+)\])?;", line)
            if line in ("struct", "union"):
                next(lines)
                inner, size = self.members(lines, line == "union")
                name = re.fullmatch(r"\} ?(\w*);", self.closing)[1]
                if name:
                    found[name] = at, size, None, inner
                else:
                    found.update({field: (at + start, *rest) for field, (start, *rest) in inner.items()})
            elif one:
                bits = INTEGER.match(one[1])
                inner = None if bits else self.structs[one[1]]
                size = int(bits[2]) // 8 if bits else max(start + long for start, long, *_ in inner.values())
                size *= int(one[3], 0) if one[3] else 1
                found[one[2]] = at, size, None if one[3] else one[1], inner
            else:
                continue
            most = max(most, size)
            at += 0 if union else size
        raise copies.Unreadable("a structure with no end")


class Types:
    """The type of an expression of one function, (its words, its stars), and the places it reads"""

    def __init__(self, facts, function):
        self.facts = facts
        self.names = {name: (kind, stars) for kind, stars, name, *_ in function.params}
        self.outs = {name for kind, stars, name, *_ in function.params
                     if stars and not kind.startswith(("const", "struct")) or stars > 1}
        for statement in function.body:
            for name, stars, _ in statement.names if statement.kind == "declare" else ():
                self.names[name] = statement.type, stars

    def place(self, node):
        """((structure, first byte, bytes), type) of what a "->", a ".", a "*" or an index names; None of what is no place"""
        node = bare(node)
        if node.kind == "member":
            found = self.field(node)
            return None if found is None else (found[0], (found[1], 0) if found[1] else None)
        if node.kind == "index":
            table = self.type(node.parts[0])
            if table and table[1] and table[0].startswith("const"):
                return ("data", 0, 1), (table[0][6:], table[1] - 1)
            field = self.field(bare(node.parts[0])) if bare(node.parts[0]).kind == "member" else None
            return (field[0] if field else ANY), None
        if node.kind == "unary" and node.value == "*":
            target = self.type(node.parts[0])
            if target is None:
                return ANY, None
            if target[0].startswith("const") and target[1] == 1:
                return ("data", 0, 1), (target[0][6:], 0)
            if bare(node.parts[0]).kind == "name" and bare(node.parts[0]).value in self.outs:
                return OUT, (target[0], target[1] - 1)
            return ANY, (target[0], target[1] - 1)
        if called(node) in ("ELEMENT", "ACROSS16"):
            field = self.field(bare(node.parts[1])) if bare(node.parts[1]).kind == "member" else None
            kind = "uint16_t" if called(node) == "ACROSS16" else field[2] if field else None
            return ANY, (kind, 0) if kind else None
        return None

    def field(self, node):
        """((structure, first byte, bytes), its type, its elements'), of a chain of fields"""
        path, fields = [], None
        while node.kind == "member" and node.value.startswith("."):
            path.insert(0, node.value[1:])
            node = bare(node.parts[0])
        if node.kind == "name" and node.value == "ram" and path:
            if path[0] not in self.facts.ram:
                return None
            name = path.pop(0)
            first, size, kind, many = self.facts.ram[name]
            space, element = ("any" if name in self.facts.arrays.values() else "ram"), kind
            kind, fields = None if many else kind, self.facts.structs.get(kind)
        elif node.kind == "member":
            path.insert(0, node.value[2:])
            base = self.type(node.parts[0])
            if base is None or base[1] != 1:
                return None
            space = base[0].replace("const ", "")
            fields = self.facts.structs.get(space)
            if fields is None:
                return None
            space = "data" if base[0].startswith("const") else f"array {space}" if space in self.facts.arrays else space
            first, size, kind, element = 0, 0, None, None
        else:
            return None
        for name in path:
            if fields is None or name not in fields:
                return None
            start, size, kind, fields = fields[name]
            first += start
        return (space, first, size), kind, element

    def type(self, node):
        node = bare(node)
        kind = node.kind
        if kind == "name":
            if node.value in self.names:
                return self.names[node.value]
            table = self.facts.tables.get(node.value)
            return (table, 1) if table else None
        if kind == "number":
            return ("uint32_t", 0) if node.value[-1] in "uU" else ("int", 0)
        if kind == "cast":
            words = node.value.replace("*", "").strip()
            return words, node.value.count("*")
        if kind in ("member", "index") or kind == "unary" and node.value == "*":
            found = self.place(node)
            return found[1] if found else None
        if kind == "call":
            name = called(node)
            if name == "AFTER":
                return self.type(node.parts[1])
            if name in ("DATA_LIST", "DATA_AT"):
                return "const " + node.parts[1].value, 1
            if name == "OBJECT_NUMBER" or name and name.endswith("_NUMBER") and name[:-7] in self.facts.macros:
                return self.facts.macros[name[:-7]], 1
            if name in self.facts.macros:
                return self.facts.macros[name], 1
            if name in ("ELEMENT", "ACROSS16"):
                return self.place(node)[1]
            return self.facts.gives.get(name)
        if kind == "binary" and node.value in ADDITIVE:
            left = self.type(node.parts[0])
            return left if left and left[1] else None
        if kind == "binary" and node.value in TRUTHS or kind == "unary" and node.value == "!":
            return "int", 0
        return None

    def most(self, node):
        """The greatest value of an expression that is never negative, or None where it may be or may not be told"""
        node = bare(node)
        kind = node.kind
        if kind == "number":
            return number_of(node)
        if kind == "binary":
            if node.value in TRUTHS:
                return 1
            left, right = (self.most(part) for part in node.parts)
            if node.value == "&":
                known = [one for one in (left, right) if one is not None]
                return min(known) if known else None
            if left is None or right is None:
                return None
            if node.value in ("|", "^"):
                return (1 << max(left.bit_length(), right.bit_length())) - 1
            if node.value == ">>" and number_of(node.parts[1]) is not None:
                return left >> right
            found = {"+": left + right, "*": left * right, "<<": left << right if right < 32 else None}.get(node.value)
            return found if found is not None and found < 1 << 31 else None
        if kind == "unary" and node.value == "!":
            return 1
        if kind == "cast":
            inner, bits = self.most(node.parts[0]), width((node.value, 0))
            if not bits or signed((node.value, 0)):
                return inner if inner is not None and bits and inner < 1 << bits - 1 else None
            return (1 << bits) - 1 if inner is None else min(inner, (1 << bits) - 1)
        if kind == "ternary":
            one, other = self.most(node.parts[1]), self.most(node.parts[2])
            return None if one is None or other is None else max(one, other)
        known = self.type(node)
        if known == ("bool", 0):
            return 1
        return (1 << width(known)) - 1 if known and width(known) in (8, 16) and not signed(known) else None


# ---- what is read and written ----

def meet(one, other):
    """True if two places may have a byte in common"""
    if "data" in (one[0], other[0]):
        return False
    if "bank" in (one[0], other[0]) or "out" in (one[0], other[0]):
        return one[0] == other[0]
    if "any" in (one[0], other[0]) or one[0] != other[0]:
        # (the records of an array of the work RAM's are none of its variables)
        return not ("ram" in (one[0], other[0]) and (one[0] + other[0]).replace("ram", "", 1).startswith("array "))
    return one[1] < other[1] + other[2] and other[1] < one[1] + one[2]


class Effects:
    """What each function of the program writes, itself and through what it calls"""

    def __init__(self, units, facts, said):
        self.facts, self.units = facts, units
        self.calm, self.banks = set(said.get("CALM", ())), set(said.get("BANKS", ()))
        self.writes = {name: set() for name in units}
        callers, own = {}, {}
        for name, unit in units.items():
            types, calls = Types(facts, unit.function), set()
            found = self.writes[name]
            for statement in unit.statements():
                for node in self.expressions(statement):
                    for inner in node.walk():
                        target = self.target(inner)
                        if target is not None:
                            place = types.place(target)
                            if place is not None:
                                found.add(place[0])
                            elif bare(target).kind != "name":
                                found.add(ANY)
                        elif inner.kind == "call":
                            calls.add(called(inner))
            own[name] = calls
            for one in calls:
                if one in units:
                    callers.setdefault(one, set()).add(name)
                else:
                    found |= self.outside(one)
        pending = set(units)
        while pending:
            name = pending.pop()
            for caller in callers.get(name, ()):
                if not self.writes[name] <= self.writes[caller]:
                    self.writes[caller] |= self.writes[name]
                    pending.add(caller)

    @staticmethod
    def expressions(statement):
        if statement.kind == "declare":
            return [value for _, _, value in statement.names if value is not None]
        return statement.expressions

    @staticmethod
    def target(node):
        """What an expression writes to, itself, or None"""
        return node.parts[0] if node.kind == "assign" or node.kind in ("postfix", "unary") and node.value in ("++", "--") \
            else None

    def outside(self, name):
        """What a function that is not the program's writes"""
        if name in FIELD_WRITERS:    # (which fields is in their names, not places the analysis knows: any)
            return {ANY}
        if name is not None and (macro(name) or name in self.calm):
            return set()
        if name in self.facts.links:     # (one that follows a link writes nothing, one that sets it a field)
            return set() if self.facts.gives[name] != ("void", 0) else {ANY}
        return {ANY, BANK, OUT}

    def of_call(self, node):
        name = called(node)
        found = self.writes[name] if name in self.writes else self.outside(name)
        return found - {OUT}

    def does(self, node):
        """True if working an expression out does something: a call that is no macro nor a calm function, a step"""
        return any(self.target(one) is not None or one.kind == "call" and self.outside(called(one)) for one in node.walk())

    def written(self, node, types, but=()):
        """(the places, the function's own variables) an expression writes; without the calls of 'but'"""
        places, names = set(), set()
        for one in node.walk():
            target = self.target(one)
            if target is not None:
                target = bare(target)
                if target.kind == "name":
                    names.add(target.value)
                else:
                    place = types.place(target)
                    places.add(place[0] if place else ANY)
            elif one.kind == "call":
                if not any(one is each for each in but):
                    places |= self.of_call(one)
                for part in one.parts[1:]:
                    part = bare(part)
                    if part.kind == "unary" and part.value == "&" and bare(part.parts[0]).kind == "name":
                        names.add(bare(part.parts[0]).value)
                    elif part.kind == "name" and part.value in types.outs and not macro(called(one) or "x"):
                        places.add(OUT)
        return places, names

    def read(self, node, types):
        """(the places, the function's own variables) an expression reads"""
        places, names = set(), set()

        def visit(node, whole=False):
            if node.kind == "name":
                if node.value in types.names:
                    names.add(node.value)
                return
            if node.kind == "unary" and node.value == "&":
                inner = bare(node.parts[0])
                if inner.kind == "member":
                    visit(inner, True)
                    return
            place = None if whole else types.place(node) if node.kind != "paren" else None
            if place is not None:
                places.add(place[0])
            elif node.kind in ("member", "index") and not whole:
                places.add(ANY)
            if node.kind == "member":
                inner = node
                while inner.kind == "member" and inner.value.startswith("."):
                    inner = bare(inner.parts[0])
                if inner.kind == "member":
                    visit(inner.parts[0])
                elif inner.kind != "name":
                    visit(inner)
                return
            if node.kind == "call":
                name = called(node)
                if name is None or not macro(name) and name not in self.calm:
                    places.update((ANY, BANK, OUT))
                elif name in FIELD_WRITERS:    # (COPY_FIELDS reads the other record's fields)
                    places.add(ANY)
                elif name in self.banks or self.facts.macros.get(name, "").startswith("const"):
                    places.update((ANY, BANK))
                elif name in self.calm:
                    places.add(ANY)
                for part in node.parts[1:]:
                    visit(part, name == "ELEMENT")
                return
            for part in node.parts:
                visit(part)
        visit(node)
        return places, names


# ---- a function ----

def wrapped(node, outer, place):
    """'node' as the part number 'place' of 'outer', in parentheses where C or the decompiler's way wants them"""
    if node.kind not in ("binary", "ternary", "assign", "cast", "unary"):
        return node
    if isinstance(outer, Statement) or outer.kind in ("paren", "call", "ternary") or outer.kind == "assign" and place == 1 \
            or outer.kind == "index" and place == 1:
        return node
    if outer.kind == "binary" and node.kind in ("cast", "unary"):
        return node
    if outer.kind in ("cast", "unary") and node.kind in ("cast", "unary") and not (outer.value == node.value):
        return node
    if outer.kind == "binary" and node.kind == "binary":
        one, other = BINARY[node.value], BINARY[outer.value]
        if one > other and outer.value in TRUTHS and node.value not in ("&&",) \
                or place == 0 and node.value in ADDITIVE and outer.value in ADDITIVE \
                or node.value == "*" and outer.value in ADDITIVE or node.value == outer.value == "|" and place == 0:
            return node
    return Expression("paren", None, [node], 0, 0)


def operations(node):
    return sum(1 for one in node.walk() if one.kind in ("binary", "ternary", "cast", "unary"))


class Tidier:
    """One function, looked at again after each change"""

    def __init__(self, unit, facts, effects):
        self.unit, self.facts, self.effects = unit, facts, effects
        self.count = Counter()

    def look(self):
        self.look_at = look = self.unit.look()
        self.types = Types(self.facts, self.unit.function)
        self.atoms, self.reached = look.way.atoms, look.reached
        self.ends = {atom.index for atom in look.way.ends}
        self.lists = look.lists()
        self.loops, self.depth = {}, {}

        def visit(statements, loops, depth):
            for statement in statements:
                inner = loops + (id(statement),) if statement.kind in ("do", "while", "for") else loops
                self.loops[id(statement)], self.depth[id(statement)] = inner, depth
                under = depth + (statement.kind != "block")
                visit(statement.body, inner, under + (statement.kind == "switch"))
                visit(statement.other if statement.kind != "for" else [], inner, under)
        visit(self.unit.function.body, (), 1)

    def run(self):
        for _ in range(2000):
            self.look()
            if not (self.counted() or self.in_place() or self.stored() or self.inlined()):
                break
        self.shorter()
        self.answered(self.unit.function.body)
        self.turned(self.unit.function.body)
        self.tested(self.unit.function.body)
        return self.count

    # ---- the way ----

    @staticmethod
    def expression_of(atom):
        """The expression a step works out, or None"""
        statement = atom.statement
        if statement is None:
            after = atom.after[0].statement if atom.after else None
            first = after.other[0] if after is not None and after.kind == "for" and after.other else None
            return first.expressions[0] if first is not None and first.kind == "expression" else None
        if statement.kind == "declare" or not statement.expressions:
            return None
        return statement.expressions[atom.number]

    def effect(self, atom, but=()):
        statement = atom.statement
        if statement is not None and statement.kind == "declare":    # (what the values it declares with write)
            places, names = set(), set()
            for _, _, value in statement.names:
                if value is not None:
                    more = self.effects.written(value, self.types, but)
                    places, names = places | more[0], names | more[1]
            return places, names
        node = self.expression_of(atom)
        return self.effects.written(node, self.types, but) if node is not None else (set(), set())

    def clear(self, start, name, uses, read, last=()):
        """True if nothing on any way from the step 'start' to a read of 'name' ('uses': [(step, slot)]) writes what 'read'
        ((places, variables)) has. What a call is given is worked out before it runs"""
        places, names = read
        wanted = {}
        for atom, slot in uses:
            wanted.setdefault(atom.index, []).append(slot)
        seen, pending = set(), [(after, False) for after in start.after]
        while pending:
            atom, changed = pending.pop()
            if (atom.index, changed) in seen:
                continue
            seen.add((atom.index, changed))
            if atom.index in wanted:
                if changed:
                    return False
                for slot in wanted[atom.index]:
                    around = [node for node in slot.path if isinstance(node, Expression)]
                    root = self.expression_of(atom)
                    if around and around[0].kind == "assign":
                        root = around[0].parts[1] if any(one is slot.node for one in around[0].parts[1].walk()) else root
                        inner = [one for one in around[0].walk() if one.kind == "call"]
                        written_ = set(), set()
                        for one in inner:
                            if not any(one is each for each in around):
                                found = self.effects.written(one, self.types)
                                written_[0].update(found[0])
                                written_[1].update(found[1])
                    else:
                        written_ = self.effects.written(root, self.types, [one for one in around if one.kind == "call"])
                        written_ = written_[0], {one for one in written_[1] if not self.given(slot, one)}
                    if self.hit(written_, places, names):
                        return False
            if any(event[0] != "use" and event[1] == name for event in atom.events):
                continue
            changed = changed or self.hit(self.effect(atom), places, names) \
                or atom.statement is not None and atom.statement.kind == "declare" \
                and any(one in names for one, _, _ in atom.statement.names)
            pending += [(after, changed) for after in atom.after]
        return True

    @staticmethod
    def given(slot, name):
        """True if 'name' is only written by the call the slot is an argument of, which runs after it is worked out"""
        call = next((node for node in reversed(slot.path) if isinstance(node, Expression) and node.kind == "call"), None)
        return call is not None and any(bare(part).kind == "unary" and bare(part).value == "&"
                                        and bare(bare(part).parts[0]).value == name for part in call.parts[1:])

    @staticmethod
    def hit(effect, places, names):
        return bool(effect[1] & names) or any(meet(one, other) for one in effect[0] for other in places)

    def without(self, start, stop, name):
        """True if some way from 'start' reads 'name' before it goes through the step 'stop'"""
        seen, pending = set(), list(start.after)
        while pending:
            atom = pending.pop()
            if atom is stop or atom.index in seen:
                continue
            seen.add(atom.index)
            if any(event[0] in ("use", "both") and event[1] == name for event in atom.events):
                return True
            if any(event[0] == "def" and event[1] == name for event in atom.events):
                continue
            pending += atom.after
        return False

    def around(self, atom, slot):
        return slot.path[-1] if slot.path else None

    # ---- the types ----

    def kept(self, slot, kind, value):
        """True if 'value' gives there what a variable of the type 'kind' with it in gives"""
        now = self.types.type(value)
        bits, most = width(kind), self.types.most(value)
        if now == kind:
            return True
        plain = bare(value).kind not in ("binary", "unary", "ternary", "number")
        if now and plain and width(now) and width(now) < bits <= 16 and (not signed(now) or signed(kind)):
            return True
        if kind == ("bool", 0):
            bits = 0 if most != 1 else 1
        if not bits:
            return False
        fits = most is not None and most < 1 << (bits - (signed(kind) and kind != ("bool", 0)))
        node = slot.node
        for at in range(len(slot.path) - 1, -1, -1):
            outer = slot.path[at]
            if isinstance(outer, Statement):
                if outer.kind == "return":
                    given = self.unit.function.type, self.unit.function.stars
                    return given == ("bool", 0) and fits or 0 < width(given) <= bits
                return fits and outer.kind in ("if", "while", "do")
            if outer.kind == "paren":
                pass
            elif outer.kind == "cast":
                return 0 < width((outer.value, 0)) <= bits
            elif outer.kind == "assign":
                if outer.parts[1] is not node:
                    return False
                target = self.types.type(outer.parts[0])
                if target == ("bool", 0):
                    return fits
                return target is not None and 0 < width(target) <= bits and (outer.value in copies.SUMS or fits
                                                                            and outer.value in ("*=", "<<="))
            elif outer.kind == "call":
                takes = self.facts.takes.get(called(outer))
                at_ = next(number for number, part in enumerate(outer.parts) if part is node) - 1
                if takes is None or at_ < 0 or at_ >= len(takes):
                    return fits and called(outer) is not None and not macro(called(outer))
                return 0 < width(takes[at_]) <= bits or fits and takes[at_] == ("bool", 0)
            elif outer.kind == "unary" and outer.value == "!":
                return fits
            elif outer.kind == "unary" and outer.value in ("-", "~"):
                pass
            elif outer.kind == "binary" and outer.value in ("&&", "||"):
                return fits
            elif outer.kind == "binary" and outer.value in COMPARES:
                other = outer.parts[outer.parts[0] is node]
                return fits and node is slot.node and self.types.most(other) is not None
            elif outer.kind == "binary" and outer.value in copies.SAME_BITS:
                other = outer.parts[outer.parts[0] is node]
                if outer.value == "&" and number_of(other) is not None and number_of(other) >> bits == 0 and not signed(kind):
                    return True
                if outer.value == "&" and fits and self.types.most(other) is not None:
                    return True
            elif outer.kind == "binary" and outer.value == "<<" and outer.parts[0] is node:
                pass
            elif outer.kind == "binary" and outer.value == ">>" and outer.parts[0] is node and fits \
                    and number_of(outer.parts[1]) is not None:
                return True
            else:
                return False
            node = outer
        return False

    # ---- the places ----

    def store(self, atom):
        """(the place, what is put in it) of the step "object->x = value;", or None"""
        statement = atom.statement
        if statement is None or statement.kind != "expression":
            return None
        node = statement.expressions[0]
        if node.kind != "assign" or node.value != "=" or not self.is_place(node.parts[0]):
            return None
        return node.parts[0], node.parts[1]

    def is_place(self, node):
        """True for a field or a variable of the memory, whose name does nothing"""
        return node.kind == "member" and self.types.place(node) is not None and self.types.type(node) is not None \
            and not self.effects.does(node)

    def look_up(self, node):
        """What finding and reading a place reads"""
        return self.effects.read(node, self.types)

    def definitions(self):
        """(step, its number, name, value, [(step, slot)] what reads it) of each plain "name = value;" all of whose reads are
        only of it"""
        for order, (atom, place) in enumerate(self.reached.definitions):
            pair = self.look_at.assigned(atom, place)
            if pair is None or atom.index not in self.reached.live:
                continue
            uses = self.reached.uses.get(order, [])
            if not uses or any(self.reached.reaching[one.index, at] != 1 or one.events[at][0] != "use" for one, at in uses):
                continue
            yield atom, pair[0], pair[1], [(one, one.events[at][2]) for one, at in uses]

    def put(self, slot, value):
        """'value' where a slot's variable is"""
        outer = slot.path[-1] if slot.path else None
        value = copy.deepcopy(value)
        while value.kind == "paren":
            value = value.parts[0]
        if outer is None:
            raise copies.Unreadable("a variable alone")
        if isinstance(outer, Statement):
            outer.expressions = [value if node is slot.node else node for node in outer.expressions]
        else:
            at = next(at for at, node in enumerate(outer.parts) if node is slot.node)
            outer.parts[at] = wrapped(value, outer, at)

    def done(self, what, *gone):
        self.count[what] += 1
        self.unit.tidy([id(atom.statement) for atom in gone])
        return True

    def columns(self, statement):
        """The longest line of a statement's own"""
        head = {"if": 4, "while": 7, "do": 11, "switch": 8, "return": 7}.get(statement.kind, 0)
        return self.depth[id(statement)] * 4 + head + max(len(written(node)) for node in statement.expressions) + 1

    # ---- the steps ----

    def counted(self):
        """"left = ram.left; ram.left = left - 1u; ... if (left == 1u)" is "ram.left--; ... if (ram.left == 0u)" """
        for atom, name, value, uses in self.definitions():
            place = bare(value)
            if len(uses) > 4 or not self.is_place(place) or width(self.types.type(place)) not in (8, 16):
                continue
            kind = self.types.names[name]
            step = next((one for one, slot in uses if self.steps(one, place, name)), None)
            if step is None:
                continue
            mark, count = self.steps(step, place, name)
            bits = width(self.types.type(place))
            if kind != self.types.type(place) or not self.clear(atom, name, [(one, slot) for one, slot in uses if one is step],
                                                                self.look_up(place)):
                continue
            before = [(one, slot) for one, slot in uses if one is not step and self.comes_first(atom, step, one)]
            after = [(one, slot) for one, slot in uses if one is not step and not self.comes_first(atom, step, one)]
            tests = [self.moved(slot, mark, count, bits, step, one) for one, slot in after]
            if None in tests or not self.clear(atom, name, before, self.look_up(place)) \
                    or not self.clear(step, name, after, self.look_up(place)):
                continue
            if any(not self.kept(slot, kind, place) for _, slot in before + after):
                continue
            node = step.statement.expressions[0]
            for (_, slot), test in zip(after, tests):
                if test == "back":
                    self.put(slot, Expression("postfix", mark * 2, [place], 0, 0))
                    continue
                slot.path[-1].parts[1] = number(test)
                self.put(slot, place)
            for _, slot in before:
                self.put(slot, place)
            if "back" in tests:
                return self.done("counted", atom, step)
            step.statement.expressions[0] = Expression("postfix", mark * 2, [node.parts[0]], 0, 0) if count == 1 \
                else Expression("assign", mark + "=", [node.parts[0], number(count)], 0, 0)
            return self.done("counted", atom)
        return False

    def steps(self, atom, place, name):
        """(mark, count) of the step "place = name - count;", or None"""
        found = self.store(atom)
        if found is None or written(found[0]) != written(place):
            return None
        value = bare(found[1])
        if value.kind != "binary" or value.value not in ADDITIVE or bare(value.parts[0]).kind != "name" \
                or bare(value.parts[0]).value != name or not number_of(value.parts[1]):
            return None
        return value.value, number_of(value.parts[1])

    def comes_first(self, start, stop, one):
        """True if a way goes from 'start' to 'one' without going through 'stop'"""
        seen, pending = {stop.index}, list(start.after)
        while pending:
            atom = pending.pop()
            if atom.index in seen:
                continue
            if atom is one:
                return True
            seen.add(atom.index)
            pending += atom.after
        return False

    def moved(self, slot, mark, count, bits, step, test):
        """What an "old == N" compares with once the place has stepped; "back" where only "place-- == 0u" says it; or None"""
        outer = slot.path[-1] if slot.path else None
        if isinstance(outer, Statement):
            return None
        if outer.kind != "binary" or outer.value not in ("==", "!=") or outer.parts[0] is not slot.node:
            return None
        against = number_of(outer.parts[1])
        if against is None:
            return None
        now = against + count if mark == "+" else against - count
        if 0 <= now < 1 << bits:
            return now
        if count == 1 and against == 0 and step.after == [test] and test.statement.kind == "if" \
                and self.leftmost(test.statement.expressions[0]) is slot.node \
                and sum(one.kind == "name" and one.value == slot.node.value
                        for one in test.statement.expressions[0].walk()) == 1:
            return "back"
        return None

    # ---- a value put in a place ----

    def stored(self):
        """"height = object->z + 4u; object->z = height; if (height > 0x40u)": worked out into the place, and read there"""
        for atom, name, value, uses in self.definitions():
            if len(uses) < 2 or self.effects.does(value) and len(atom.after) != 1:
                continue
            kind = self.types.names[name]
            stores = [one for one, slot in uses if self.store(one) and bare(self.store(one)[1]) is slot.node]
            step = next((one for one in stores if not self.without(atom, one, name)), None)
            if step is None:
                continue
            place = self.store(step)[0]
            rest = [(one, slot) for one, slot in uses if one is not step]
            first = [(one, slot) for one, slot in uses if one is step]
            own = any(written(one) == written(place) for one in value.walk())
            if len(first) != 1 or len(rest) > (3 if own else 2) or len(written(place)) > 44 and len(rest) > 1:
                continue
            # (a place narrower than the variable has only the low bits of it, unless there are no others)
            room, most = width(self.types.type(place)), self.types.most(value)
            if room < width(kind) and (most is None or most >> room):
                continue
            if bare(value).kind == "number" or not self.kept(first[0][1], kind, value) \
                    or any(not self.kept(slot, kind, place) for _, slot in rest):
                continue
            if self.effects.does(value):
                if atom.after != [step] or not self.quiet_store(value, place):
                    continue
            elif not self.clear(atom, name, first, self.look_up(value)):
                continue
            if not self.clear(step, name, rest, self.look_up(place)) or self.reads_itself(step, place):
                continue
            if any(self.too_long(one, slot, place) for one, slot in rest) or self.too_long(step, first[0][1], value):
                continue
            for _, slot in rest:
                self.put(slot, place)
            self.put(first[0][1], value)
            return self.done("stored", atom)
        return False

    def reads_itself(self, step, place):
        """True if putting a value in the place changes what finds the place"""
        return self.hit(({self.types.place(place)[0]}, set()), {one for part in self.finders(place)
                                                                for one in self.look_up(part)[0]}, set())

    def finders(self, place):
        while place.kind == "member":
            if place.value.startswith("->"):
                return [place.parts[0]]
            place = bare(place.parts[0])
        return []

    def quiet_store(self, value, place):
        """True if a call may run before or after the place it is stored in is found"""
        found = self.effects.written(value, self.types)
        return all(not self.hit(found, *self.look_up(part)) for part in self.finders(place))

    def too_long(self, atom, slot, value):
        """True if the line with 'value' for the variable goes on too far"""
        statement = slot.path[0] if isinstance(slot.path[0], Statement) else atom.statement
        columns = self.columns(statement)
        return columns + len(written(value)) - len(slot.node.value) > max(WIDTH, 0)

    # ---- a place worked out in a variable ----

    def in_place(self):
        """"delay = ram.delay; if (delay != 0u) delay--; ram.delay = delay;" is "if (ram.delay != 0u) ram.delay--;", and
        "if (far) speed = 8u; else speed = 4u; object->speed = speed;" gives the field its value in each branch: every way
        from what sets the variable goes to the step that puts it in the place, and nothing on it looks at the place"""
        defined = {}
        for order, (atom, at) in enumerate(self.reached.definitions):
            for use, spot in self.reached.uses.get(order, []) if atom.index in self.reached.live else ():
                defined.setdefault((use.index, spot), []).append((order, atom, at))
        for stop in self.atoms:
            found = self.store(stop)
            if found is None or bare(found[1]).kind != "name" or stop.index not in self.reached.live:
                continue
            place, name = found[0], bare(found[1]).value
            spot = next((at for at, event in enumerate(stop.events) if event[1] == name), None)
            if name not in self.look_at.variables or spot is None or len(written(place)) > 44 \
                    or self.types.names[name] != self.types.type(place):
                continue
            web = self.web(defined, stop, spot)
            if web is not None and self.spread(stop, place, name, *web):
                return True
        return False

    def web(self, defined, stop, spot):
        """([step] that set, [(step, slot)] that read) what a variable has at the step 'stop', and what goes with it"""
        sets, reads, orders, pending = [], {}, set(), list(defined.get((stop.index, spot), ()))
        while pending:
            order, atom, at = pending.pop()
            if order in orders:
                continue
            orders.add(order)
            event = atom.events[at]
            if atom.statement is None or atom.statement.kind != "expression" or len(event) > 3 or len(orders) > 6:
                return None
            sets.append(atom)
            for use, where in self.reached.uses.get(order, []):
                if use.events[where][0] == "use":
                    reads[use.index, where] = use, use.events[where][2]
                else:                # (a step of it, or a call given it to change: what it leaves is of it too)
                    pending.append((self.reached.number[use.index, where], use, where))
                pending += defined[use.index, where]
            if event[0] == "both":
                pending += defined.get((atom.index, at), ())
        return sets, [reads[key] for key in sorted(reads)]

    def spread(self, stop, place, name, sets, reads):
        spot, look = self.types.place(place)[0], self.look_up(place)
        within, seen = {}, set()
        pending = [after for atom in sets for after in atom.after]
        if any(atom.index in self.ends for atom in sets):
            return False
        while pending:
            atom = pending.pop()
            if atom is stop or atom.index in seen:
                continue
            seen.add(atom.index)
            node = self.expression_of(atom)
            if not atom.after or atom.index in self.ends or len(seen) > 14 or atom.statement is not None and node is None:
                return False
            if node is not None:
                within[atom.index] = node
                effect = self.effect(atom)
                if any(one.kind == "call" and self.effects.does(one) for one in node.walk()) \
                        or self.hit((effect[0], effect[1] - {name}), *look) \
                        or any(meet(spot, other) for other in self.effects.read(node, self.types)[0]):
                    return False
            pending += atom.after
        if self.reads_itself(stop, place):
            return False
        # (what comes into the middle from somewhere else has something else in the variable)
        ours = {atom.index for atom in sets}
        if any(after.index in seen and one.index not in seen and one.index not in ours
               and any(event[1] == name for later in self.atoms if later.index in seen for event in later.events)
               and one.statement is not None and not self.dominated(one, ours) for one in self.atoms for after in one.after):
            return False
        before = [(atom, slot) for atom, slot in reads if atom.index in seen or atom.index in ours]
        later = [(atom, slot) for atom, slot in reads if atom is not stop and (atom, slot) not in before]
        copied = [atom for atom in sets if self.copies(atom, name, place)]
        steps = sum(any(event[0] == "both" and event[1] == name for event in atom.events) for atom in sets)
        inner = [one for one in before if one[0] not in sets]
        if len(inner) + steps > 3 or len(later) > 1 or len(before) + len(later) + len(sets) > 6:
            return False
        kind = self.types.names[name]
        if any(not self.kept(slot, kind, place) for _, slot in before + later) \
                or later and not self.clear(stop, name, later, look) \
                or any(self.too_long(atom, slot, place) for atom, slot in before + later):
            return False
        for atom in sets:
            pair = self.look_at.assignment(atom)
            if pair is not None and self.effects.does(pair[1]) and not self.quiet_store(pair[1], place):
                return False
        for atom, slot in before + later:
            self.put(slot, place)
        for atom in sets:
            if atom not in copied:
                atom.statement.expressions[0].parts[0] = copy.deepcopy(place)
        return self.done("in place", stop, *copied)

    def dominated(self, atom, ours):
        """True if the function cannot come to a step but through one of 'ours'"""
        seen, pending = set(ours), [self.atoms[0]]
        while pending:
            one = pending.pop()
            if one is atom:
                return False
            if one.index not in seen:
                seen.add(one.index)
                pending += one.after
        return True

    def copies(self, atom, name, place):
        """True for the step "name = place;" """
        pair = self.look_at.assignment(atom)
        return pair is not None and written(bare(pair[1])) == written(place)

    # ---- a variable read once ----

    def inlined(self):
        for atom, name, value, uses in self.definitions():
            if len(uses) != 1:
                continue
            (use, slot), = uses
            statement = slot.path[0] if isinstance(slot.path[0], Statement) else use.statement
            if statement is None or id(statement) not in self.loops or statement.kind == "for" \
                    or self.loops[id(statement)] != self.loops[id(atom.statement)]:
                continue
            kind, whole = self.types.names[name], bare(value)
            direct = statement.kind == "expression" and len(slot.path) == 1 and statement.expressions[0].kind == "assign" \
                and statement.expressions[0].value == "="
            back = statement.kind == "return" and len(slot.path) == 1
            if whole.kind == "number" or not self.fine(atom, name, whole, statement, slot, direct or back) \
                    or not self.kept(slot, kind, whole):
                continue
            if self.effects.does(value):
                if atom.after != [use] or not self.first(slot, statement, value):
                    continue
            elif not self.clear(atom, name, uses, self.look_up(value)):
                continue
            if self.too_long(use, slot, whole):
                continue
            outer = slot.path[-1]
            if whole.kind == "binary" and whole.value in COMPARES and isinstance(outer, Expression) \
                    and outer.kind == "binary" and outer.value in ("==", "!=") and number_of(outer.parts[1]) == 0:
                turned = whole if outer.value == "!=" else opposite(whole)
                outer.kind, outer.value, outer.parts = "paren", None, [turned]
                if len(slot.path) > 1 and isinstance(slot.path[-2], Statement):
                    slot.path[-2].expressions = [turned if node is outer else node for node in slot.path[-2].expressions]
            else:
                self.put(slot, whole)
            return self.done("inlined", atom)
        return False

    def fine(self, atom, name, value, statement, slot, direct):
        """True if the C reads better without the variable"""
        around, at = self.lists[id(atom.statement)]
        top = next((place for place in range(at + 1, len(around))
                    if any(inner is statement for inner in around[place].walk())), None)
        if top is None:
            return False
        if KEPT.search(name) and not operations(value):
            return True
        if top - at > (4 if direct else 3) or not direct and around[top] is not statement:
            return False
        if direct:
            return True
        own = operations(value)
        if any(isinstance(node, Expression) and node.kind == "call" and macro(called(node) or "x")
               and self.effects.does(value) for node in slot.path):
            return False
        return own <= 1 and own + sum(operations(node) for node in statement.expressions) <= 4

    def first(self, slot, statement, value):
        """True if a call can run where the variable is read: nothing else there reads what it writes, or may not run it"""
        inner = slot.node
        for outer in reversed(slot.path):
            if isinstance(outer, Statement):
                break
            if outer.kind == "ternary" and outer.parts[0] is not inner \
                    or outer.kind == "binary" and outer.value in ("&&", "||") and outer.parts[0] is not inner \
                    or outer.kind == "call" and macro(called(outer) or "x"):
                return False
            inner = outer
        effect = self.effects.written(value, self.types)
        node = statement.expressions[0]
        if statement.kind not in ("expression", "return", "if", "switch"):
            return False
        if node.kind == "assign" and node.value == "=" and any(one is slot.node for one in node.parts[1].walk()):
            target, node = node.parts[0], node.parts[1]
            if target.kind != "name" and not self.quiet_store(value, target) or target.kind not in ("name", "member"):
                return False
        elif node.kind == "assign":
            return False
        if any(one.kind == "call" and self.effects.does(one) and not any(one is outer for outer in slot.path)
               for one in node.walk()):
            return False
        places, names = self.effects.read(self.other(node, slot), self.types)
        return not self.hit(effect, places, names - {slot.node.value})

    @staticmethod
    def other(node, slot):
        """An expression that reads what 'node' reads besides the slot, and calls nothing around it"""
        rest = []

        def visit(node):
            if node is slot.node:
                return
            if any(node is one for one in slot.path):
                for part in node.parts[node.kind == "call":]:
                    visit(part)
            else:
                rest.append(node)
        visit(node)
        return Expression("call", None, [Expression("name", "ADDRESS", [], 0, 0)] + rest, 0, 0)

    # ---- the way it is written ----

    def shorter(self):
        """"object->x = object->x + 4u;" is "object->x += 4u;" """
        for statement in self.unit.statements():
            node = statement.expressions[0] if statement.kind == "expression" else None
            if node is None or node.kind != "assign" or node.value != "=" \
                    or not self.is_place(node.parts[0]) and node.parts[0].kind != "name":
                continue
            place, value = node.parts[0], bare(node.parts[1])
            if value.kind != "binary" or value.value not in ("+", "-", "&", "|", "^", ">>", "<<") \
                    or self.effects.does(value) or not width(self.types.type(place)):
                continue
            left, right = value.parts
            if value.value in ("+", "&", "|", "^") and written(right) == written(place) != written(left):
                left, right = right, left
            if written(left) != written(place) or any(written(one) == written(place) for one in right.walk()):
                continue
            if value.value == ">>" and signed(self.types.type(place)):
                continue
            if value.value in ADDITIVE and number_of(right) == 1:
                statement.expressions[0] = Expression("postfix", value.value * 2, [place], 0, 0)
            else:
                statement.expressions[0] = Expression("assign", value.value + "=", [place, bare(right)], 0, 0)
            self.count["shorter"] += 1
            self.unit.changed = True

    def bodies(self, statements):
        """Every list of statements, the innermost first"""
        for statement in statements:
            yield from self.bodies(statement.body)
            if statement.kind != "for":
                yield from self.bodies(statement.other)
        yield statements

    def answered(self, body):
        for statements in list(self.bodies(body)):
            for at, statement in enumerate(statements):
                if statement.kind != "if" or len(statement.body) != 1 or len(statement.other) != 1:
                    continue
                one, other = (inner.expressions[0] if inner.kind == "expression" else None
                              for inner in (statement.body[0], statement.other[0]))
                test = bare(statement.expressions[0])
                if one is None or other is None or one.kind != "assign" or other.kind != "assign" \
                        or one.value != "=" or other.value != "=" or written(one.parts[0]) != written(other.parts[0]) \
                        or {number_of(one.parts[1]), number_of(other.parts[1])} != {0, 1} \
                        or test.kind != "binary" or test.value not in TRUTHS or self.effects.does(one.parts[0]):
                    continue
                value = test if number_of(one.parts[1]) else opposite(test)
                if value.kind != "binary" or value.value not in TRUTHS:
                    continue
                new = Statement("expression", 0)
                new.expressions = [Expression("assign", "=", [one.parts[0], value], 0, 0)]
                statements[at] = new
                self.count["answered"] += 1
                self.unit.changed = True

    @staticmethod
    def leftmost(node):
        """What a condition works out first"""
        while node.kind in ("paren", "cast", "binary") or node.kind == "unary" and node.value in ("!", "-", "~"):
            node = node.parts[0]
        return node

    def ahead(self, step, holder):
        """The step "place--;" done where the condition of 'holder' reads the place first: True if it was"""
        node = step.expressions[0] if step.kind == "expression" else None
        if node is None or node.kind != "postfix" or not self.is_place(node.parts[0]):
            return False
        test, text = holder.expressions[0], written(node.parts[0])
        if sum(written(one) == text for one in test.walk()) != 1 or written(self.leftmost(test)) != text:
            return False
        first = self.leftmost(test)
        first.kind, first.value, first.parts = "unary", node.value, [node.parts[0]]
        self.count["tested"] += 1
        self.unit.changed = True
        return True

    def tested(self, body):
        """"object->timer--; if (object->timer == 0u)" is "if (--object->timer == 0u)" """
        for statements in list(self.bodies(body)):
            at = 0
            while at < len(statements):
                statement = statements[at]
                if statement.kind == "do" and statement.body[0].kind == "block" and len(statement.body[0].body) > 1 \
                        and not leaves(statement.body[0].body, ("continue",)) \
                        and self.ahead(statement.body[0].body[-1], statement):
                    statement.body[0].body.pop()
                if at + 1 < len(statements) and (statements[at + 1].kind == "if" or statements[at + 1].kind == "return"
                                                 and statements[at + 1].expressions) and self.ahead(statement, statements[at + 1]):
                    del statements[at]
                    continue
                at += 1

    # ---- the loops ----

    def turned(self, body):
        """"n = 0u; do { ...; n++; } while (n != 8u);" is "for (n = 0u; n < 8u; n++)", and "if (n != 0u) do ... while (n != 0u);"
        a while"""
        for statements in list(self.bodies(body)):
            at = 0
            while at < len(statements):
                found = self.for_of(statements, at) if statements[at].kind == "do" else self.while_of(statements, at) \
                    if statements[at].kind == "if" else None
                if found is not None:
                    first, new = found
                    statements[at] = new
                    if first is not None:
                        del statements[first]
                    self.count["turned"] += 1
                    self.unit.changed = True
                    continue
                at += 1

    @staticmethod
    def loop_statement(first, test, step, inside):
        """A for (or, with no step, a while)"""
        new = Statement("for" if step is not None else "while", 0)
        if first is not None:
            head = Statement("expression", 0)
            head.expressions = [first]
            new.other = [head]
        new.expressions = [test] + ([step] if step is not None else [])
        only = inside[0]
        new.body = [only] if len(inside) == 1 and only.kind in ("expression", "for", "if") and not only.other \
            or len(inside) == 1 and only.kind == "for" else [copies.block_of(inside)]
        return new

    def while_of(self, statements, at):
        """(what goes, the loop) of an if with nothing in it but a do that has the same test"""
        inner = statements[at].body
        inner = inner[0].body if len(inner) == 1 and inner[0].kind == "block" else inner
        if statements[at].other or len(inner) != 1 or inner[0].kind != "do" or inner[0].body[0].kind != "block":
            return None
        loop = inner[0]
        test, inside = loop.expressions[0], loop.body[0].body
        if written(test) != written(statements[at].expressions[0]) or self.effects.does(test):
            return None
        counter = self.leftmost(test)
        first = statements[at - 1].expressions[0] if at and statements[at - 1].kind == "expression" else None
        place = self.step_place(inside, counter)
        if place is None or not (first is not None and first.kind == "assign" and first.value == "="
                                 and written(first.parts[0]) == written(counter)):
            return None, self.loop_statement(None, test, None, inside)
        step = inside.pop(place)
        return at - 1, self.loop_statement(first, test, step.expressions[0], inside)

    def step_place(self, inside, counter):
        """Where in a loop's body the step of its counter is, with nothing after it that looks at the counter; or None"""
        if len(inside) < 2 or leaves(inside, ("continue",)):
            return None
        text = written(counter)
        for at in range(len(inside) - 1, max(-1, len(inside) - 4), -1):
            node = inside[at].expressions[0] if inside[at].kind == "expression" else None
            if node is None:
                return None
            if node.kind in ("postfix", "assign") and written(node.parts[0]) == text:
                return at if node.value != "=" or called(node.parts[1]) == "AFTER" \
                    and written(node.parts[1].parts[1]) == text and number_of(node.parts[1].parts[2]) else None
            if self.effects.does(node) and any(one.kind == "call" for one in node.walk() if self.effects.does(one)) \
                    or self.looks_at(node, counter):
                return None
        return None

    def looks_at(self, node, counter):
        """True if an expression reads or writes a loop's counter, or what finds it"""
        effect, read = self.effects.written(node, self.types), self.effects.read(node, self.types)
        if counter.kind == "name":
            return counter.value in effect[1] | read[1]
        place, (places, names) = {self.types.place(counter)[0]}, self.look_up(counter)
        return self.hit(effect, place | places, names) or self.hit((place, set()), *read)

    def for_of(self, statements, at):
        loop = statements[at]
        inside = loop.body[0].body if loop.body[0].kind == "block" else []
        test = bare(loop.expressions[0])
        if test.kind != "binary" or test.value not in ("!=", "<", ">="):
            return None
        counter = bare(test.parts[0])
        if called(counter) == "ADDRESS" and called(test.parts[1]) == "ADDRESS":
            counter = bare(counter.parts[1])
        text = written(counter)
        local = counter.kind == "name" and counter.value in self.types.names
        if not local and not self.is_place(counter):
            return None
        where = self.step_place(inside, counter)
        first = self.start_of(statements, at, counter)
        if where is None or first is None:
            return None
        start, end = self.count_of(statements[first].expressions[0].parts[1]), self.count_of(test.parts[1])
        if start is None or end is None or start[0] != end[0]:
            return None
        start, end = start[1], end[1]
        kind = self.types.type(counter)
        if not kind[1] and (not width(kind) or signed(kind) or (start | end) >> width(kind)):
            return None
        # (the first turn is always done)
        if not {"!=": start != end, "<": start < end, ">=": start >= end}[test.value]:
            return None
        step = inside[where].expressions[0]
        by = None
        if not kind[1]:
            by = 1 if step.kind == "postfix" else number_of(step.parts[1]) if step.value in ("+=", "-=") else None
            if by is None:
                return None
            by = -by if step.value in ("--", "-=") else by
        rest = inside[:where] + inside[where + 1:]
        within = [node for one in rest for inner in one.walk() for node in Effects.expressions(inner)]
        own = not any(self.touches(node, counter, local) for node in within)
        uses = sum(written(one) == text for node in within for one in node.walk())
        begins, sign, ends = statements[first].expressions[0].parts[1], test.value, test.parts[1]
        if by == -1 and end == 0 and local and own and not uses and sign == "!=" and not LEFT.search(text) \
                and not self.others(text, loop):
            begins, ends, sign, step = number(0), number(start), "<", Expression("postfix", "++", [counter], 0, 0)
        elif sign == "!=" and own and by and by > 0 and start < end and (end - start) % by == 0:
            sign = "<"
        if sign != test.value:
            test = Expression("binary", sign, [copy.deepcopy(counter), ends], 0, 0)
        return first, self.loop_statement(Expression("assign", "=", [copy.deepcopy(counter), begins], 0, 0), test,
                                          copy.deepcopy(step), rest)

    @staticmethod
    def count_of(node):
        """(of what, how many) of a number, or of the record of an array by its number; None of what is neither"""
        node = bare(node)
        if called(node) == "ADDRESS":
            node = bare(node.parts[1])
        name = called(node)
        if name and name.endswith("_NUMBER") and len(node.parts) == 2 and number_of(node.parts[1]) is not None:
            return name, number_of(node.parts[1])
        return None if number_of(node) is None else ("", number_of(node))

    def start_of(self, statements, at, counter):
        """The place of the "counter = ...;" before the loop, with nothing from there to the loop that looks at the counter"""
        for first in range(at - 1, -1, -1):
            node = statements[first].expressions[0] if statements[first].kind == "expression" else None
            if node is None:
                return None
            if node.kind == "assign" and node.value == "=" and written(node.parts[0]) == written(counter):
                return first
            if self.looks_at(node, counter) or counter.kind != "name" and any(
                    one.kind == "call" and self.effects.does(one) for one in node.walk()):
                return None
        return None

    def touches(self, node, counter, local):
        """True if an expression may write the counter"""
        effect = self.effects.written(node, self.types)
        if local:
            return counter.value in effect[1]
        return self.hit(effect, {self.types.place(counter)[0]} | self.look_up(counter)[0], self.look_up(counter)[1])

    def others(self, name, loop):
        """True if something may read the counter after the loop"""
        look = self.unit.look()
        for atom in look.way.atoms:
            if atom.statement is loop:
                seen, pending = set(), [one for one in atom.when.get(False, ())] if atom.when else list(atom.after)
                while pending:
                    one = pending.pop()
                    if one.index in seen:
                        continue
                    seen.add(one.index)
                    events = [event[0] for event in one.events if event[1] == name]
                    if events and events[0] != "def":
                        return True
                    if not events:
                        pending += one.after
                return False
        return True


def leaves(statements, how):
    """True if a statement of the list goes on with the loop around it (a "continue" of its own)"""
    for statement in statements:
        if statement.kind == "jump" and statement.value in how:
            return True
        if statement.kind not in ("do", "while", "for") and leaves(statement.body + statement.other, how):
            return True
    return False


def tidy(texts, prototypes, parts, opened, said, report=print):
    """The program's C and prototypes ({entry: text}), changed; see plainer.py"""
    return tidied(texts, Facts(prototypes, parts, opened), said, report), prototypes


def tidied(texts, facts, said, report=print):
    units, left = {}, Counter()
    keys = {}
    for key, text in texts.items():
        unit = Unit(text)
        units[unit.name], keys[key] = unit, unit.name
    called_here = set(re.findall(r"\w+(?=\()", "".join(texts.values())))
    unused = [name for name in said.get("CALM", ()) if name not in called_here]
    if unused:
        raise SystemExit("CALM: nothing calls " + ", ".join(unused))
    effects = Effects(units, facts, said)
    total, done, count = Counter(), dict(texts), 0
    for key, name in keys.items():
        unit = units[name]
        if not unit.same:
            left["not written back as it was"] += bool(unit.function.body)
            continue
        try:
            total.update(Tidier(unit, facts, effects).run())
        except copies.Unreadable as problem:
            left[f"{problem}: {name}"] += 1
            continue
        if unit.changed:
            done[key] = unit.text()
            count += done[key] != texts[key]
    report(f"loops:      {total['counted']} counters stepped where they are, {total['stored']} values worked out into their "
           f"place, {total['in place']} places worked out in a variable, {total['inlined']} variables read once, "
           f"{total['tested']} steps in the test after them, {total['turned']} loops with their counter, "
           f"{total['answered']} answers without an if; {count} functions")
    if sum(left.values()):
        report("            as they were: " + ", ".join(why for why, many in left.most_common() if many))
    return done
