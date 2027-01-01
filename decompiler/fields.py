# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        fields.py
Description: two byte fields read, written or copied as one word, each by its own name
Version:     0.1.0
Created:     30-12-2026
Modified:    30-12-2026
Author:      Sebastian Toyos

A CPU that loads two registers of a byte at once moves two fields that are side by side as one word, and the C says so:
"word = box->damage_attack; object->damage = (uint8_t)(word >> 8); object->attack = (uint8_t)word;". Here each is itself:
"object->damage = box->damage; object->attack = box->attack;".

  - Function  a word (a variable) every read of which takes one of its two bytes, and every value of which is two bytes
              put together (a number, "(a << 8) | b", a word with names for its bytes, any of them with a mask), is gone:
              each read is the byte itself. Where something between the word's setting and the read may change what the
              byte is read from, the byte is kept in a variable there. What does not prove itself so stays.
  - Splits    a word of the program's data (a field of its structures, an entry of a table of words) that the whole program
              reads a byte at a time is two fields, of the type and with the name of what they are copied to.
  - Pairs     a word of the memory that has names for its two bytes and that nobody reads whole is written by those names:
              "ram.state_and_timer = 0x464u;" is "ram.state = 4u; ram.timer = 0x64u;".
  - Alike     two fields the game's file says hold the same number in a function, stepped and compared as one word there
              ("((x << 8) | y) + 0x101u", "< 0x4040u"), are one number stepped and compared once, and written to both.

What can change a value in between: a call of a function of the program, any place of the memory; a write to a structure,
the same bytes of another of its kind (an array's records do not run into each other); nothing, the program's data.

The game's file of rules: NAMES {"structure.field" or "table": (high byte's name, low byte's name)} where the copies do not
say it, KEEP {the same: why it stays a word}, STRUCTURES {(name, name): the structure of a table's two bytes}, ALIKE
{function: (the field of the high byte, of the low one, the name of the number)}.
"""
import copy
import re
from collections import Counter

from . import copies, pointers
from .board_calls import LOOSE
from .c_text import Expression, Statement
from .copies import bare, block_of, number_of, said
from .leftovers import Copied, Unit, quiet

BYTES = {"uint8_t": 1, "int8_t": 1, "uint16_t": 2, "int16_t": 2, "uint32_t": 4, "int32_t": 4}
WORDS = ("uint16_t", "int16_t", "uint32_t")
WIDER = ("uint16_t", "int16_t", "uint32_t", "int32_t", "int")
HIGH, LOW = "__high", "__low"           # (the bytes of a word of the data, until the whole program has said their names)
PLACES = {"OBJECT", "AFTER", "ADDRESS", "OBJECT_NUMBER", "ELEMENT"}    # (they work out a place, and read nothing)


# ---- nodes ----

def number(value):
    return Expression("number", f"0x{value:X}u" if value > 9 else f"{value}u", [], 0, 0)


def closed(node):
    """'node' as an operand"""
    return Expression("paren", None, [node], 0, 0) if node.kind in LOOSE else node


def binary(mark, one, other):
    return Expression("binary", mark, [closed(one), closed(other)], 0, 0)


def cast(kind, node):
    return Expression("cast", kind, [closed(node)], 0, 0)


def member(node, name, mark="->"):
    return Expression("member", mark + name, [copy.deepcopy(node)], 0, 0)


def combined(mark, one, other):
    """"one | other", "one & other" or "one ^ other" of two bytes, with what a number settles worked out"""
    left, right = number_of(one), number_of(other)
    if left is not None and right is not None:
        return number({"|": left | right, "&": left & right, "^": left ^ right}[mark])
    if left is not None:
        one, other, right = other, one, left
    if right is not None:
        if right == 0:
            return number(0) if mark == "&" else one
        if right == 0xFF and mark != "^":
            return one if mark == "&" else number(0xFF)
    if one.kind == "binary" and one.value == mark:
        return Expression("binary", mark, [one, closed(other)], 0, 0)
    return binary(mark, one, other)


def put(target, new, outer):
    """'new' where 'target' is, a node inside 'outer' (a node, or a statement)"""
    inside = not isinstance(outer, Statement) and not (
        outer.kind == "paren" or outer.kind == "assign" and outer.parts[1] is target
        or outer.kind == "call" or outer.kind == "index" and outer.parts[1] is target)
    if inside and new.kind in LOOSE:
        new = closed(new)
    if not isinstance(outer, Statement) and outer.kind == "paren" and new.kind not in LOOSE:
        target = outer
    target.kind, target.value, target.parts = new.kind, new.value, new.parts


# ---- the structures ----

class Shapes:
    """The fields of the structures of a text of declarations: {structure: {path: (place, bytes, type, many)}}, the places
    a little-endian computer's"""

    def __init__(self, declarations):
        self.fields = {}
        for found in re.finditer(r"^struct (\w+)\n\{\n(.*?)^\};", declarations, re.S | re.M):
            body = found[2]
            if "#else" in body:
                body = body.split("#else\n", 1)[1].split("#endif", 1)[0]
            self.fields[found[1]] = self.read(re.sub(r"/\*.*?\*/", "", body, flags=re.S))
        self.at = {struct: {} for struct in self.fields}
        for struct, fields in self.fields.items():
            for path, (place, size, _, many) in fields.items():
                if size == 1 and not many and not path.rpartition(".")[2].startswith("pad_"):
                    self.at[struct].setdefault(place, []).append(path)

    def read(self, body):
        lines = [line.strip() for line in body.split("\n") if line.strip()]
        found, at = {}, 0

        def group(union, start):
            """The members up to the '}': (where they end, the paths and places)"""
            nonlocal at
            place, end, fields = start, start, {}
            while at < len(lines) and not lines[at].startswith("}"):
                line = lines[at]
                at += 1
                if line in ("union", "struct"):
                    at += 1              # (its "{")
                    last, inner = group(line == "union", place)
                    name = re.match(r"\} ?(\w*);", lines[at])[1]
                    at += 1
                    fields.update({f"{name}.{path}" if name else path: one for path, one in inner.items()})
                else:
                    kind, name, many = re.fullmatch(r"((?:struct )?\w+) (\w+)(?:\[(\w+)\])?;", line).groups()
                    size = BYTES.get(kind) or pointers.STRUCTS[kind[7:]]
                    fields[name] = place, size, kind, many is not None
                    last = place + size * (int(many, 0) if many else 1)
                end = max(end, last)
                place = start if union else last
            return end, fields
        while at < len(lines):
            found.update(group(False, 0)[1])
        return found

    def halves(self, struct, path):
        """The names of the high and the low byte of a word that has them as fields of their own, or None"""
        place, size, _, many = self.fields[struct][path]
        if size != 2 or many:
            return None
        view = path.rpartition(".")[0]
        names = []
        for one in (place + 1, place):
            there = [path for path in self.at[struct].get(one, ()) if path.rpartition(".")[0] == view]
            if len(there) != 1:
                return None
            names.append(there[0].rpartition(".")[2])
        return tuple(names)


class Program:
    """What the functions are looked at with"""

    def __init__(self, units, shapes, tables, records):
        self.shapes, self.tables, self.records = shapes, tables, records
        self.macros = {struct.upper(): struct for struct in shapes.fields}
        self.results, self.params = {}, {}
        for unit in units:
            function = unit.function
            self.results[unit.name] = function.type.replace("const ", ""), function.stars
            self.params[unit.name] = [(kind.replace("const ", ""), stars) for kind, stars, *_ in function.params]
        self.split = set()               # ("structure", "field") or table: the words of the data that are two bytes
        self.bytes = {}                  # the mark a byte of one goes by -> (the word, which)
        self.names, self.kinds = {}, {}  # the mark -> the byte's name and type, once they are known
        self.count = Counter()

    def data(self, struct):
        return struct in pointers.ROM_STRUCTS

    def take(self, split, names=None, kinds=None):
        """The words of the data that are two bytes, and the names and types of the bytes ({mark: ...})"""
        self.split, self.names, self.kinds = split, names or {}, kinds or {}
        self.bytes = {mark: (word, which) for word in split for which, mark in enumerate(marks(word))}
        for word in split:
            if isinstance(word, tuple):
                fields = self.shapes.fields[word[0]]
                for place, mark in zip((1, 0), marks(word)):
                    fields[mark] = fields[word[1]][0] + place, 1, self.kinds.get(mark, "uint8_t"), False


def marks(word):
    """What the two bytes of a word of the data go by until the whole program is written"""
    text = word if isinstance(word, str) else "__".join(word)
    return text + HIGH, text + LOW


# ---- one function ----

class Function:
    def __init__(self, program, unit):
        self.program, self.unit = program, unit
        self.mine = set()                # the variables the bytes are kept in
        self.votes = []                  # (a word of the data, its byte, the field it is copied to, the field's type)

    def look(self):
        self.view = self.unit.look()
        self.reached = self.view.reached
        self.types = {}
        for kind, stars, name, *_ in self.unit.function.params:
            self.types[name] = kind.replace("const ", ""), stars
        for statement in self.unit.function.body:
            if statement.kind == "declare":
                for name, stars, _ in statement.names:
                    self.types[name] = statement.type.replace("const ", ""), stars
        self.definition = {}             # id of a node that reads a variable -> the definitions that reach it
        self.atom_of = {}
        spots = {}
        for definition, uses in self.reached.uses.items():
            for atom, place in uses:
                spots.setdefault((atom.index, place), set()).add(definition)
        for atom in self.view.way.atoms:
            for place, event in enumerate(atom.events):
                if event[0] == "use":
                    self.definition[id(event[2].node)] = spots.get((atom.index, place), set())
                    self.atom_of[id(event[2].node)] = atom

    # -- types --

    def type_of(self, node):
        """(the type of an expression, its stars), or None where it is not plain"""
        node = bare(node)
        kind = node.kind
        if self.of_table(node):
            return self.program.kinds.get(node.value[1:], "uint8_t"), 0
        if kind == "name":
            if node.value in self.types:
                return self.types[node.value]
            if node.value in self.program.records:
                return self.program.records[node.value], 1
            if node.value in self.program.tables:
                return self.program.tables[node.value], 1
            return ("struct work_ram", 0) if node.value == "ram" else None
        if kind == "member":
            found = self.field(node)
            if found is None:
                return None
            struct, path = found
            _, _, type_, many = self.program.shapes.fields[struct][path]
            return type_, int(many)
        if kind in ("index", "unary") and (kind == "index" or node.value == "*"):
            found = self.type_of(node.parts[0])
            return (found[0], found[1] - 1) if found and found[1] else None
        if kind == "unary" and node.value == "&":
            found = self.type_of(node.parts[0])
            return (found[0], found[1] + 1) if found else None
        if kind == "binary" and node.value in ("+", "-"):
            found = self.type_of(node.parts[0])
            return found if found and found[1] else None
        if kind == "cast":
            stars = node.value.count("*")
            return node.value.replace("const ", "").replace("*", "").strip(), stars
        if kind == "call" and node.parts[0].kind == "name":
            name = node.parts[0].value
            if name == "AFTER":
                return self.type_of(node.parts[1])
            if name == "OBJECT_NUMBER":
                return "struct object", 1
            if name == "ELEMENT":
                found = self.type_of(node.parts[1])
                return (found[0], 0) if found else None
            if name in self.program.macros:
                return f"struct {self.program.macros[name]}", 1
            return self.program.results.get(name)
        return None

    def of_table(self, node):
        """True for a byte of an entry of a table of words that are two each"""
        return node.kind == "member" and node.parts[0].kind == "index" and node.parts[0].parts[0].kind == "name" \
            and node.parts[0].parts[0].value in self.program.split

    def field(self, node):
        """(structure, path) of the field a member is, or None (a view of a structure is no field)"""
        names = []
        while node.kind == "member":
            names.append(node.value.lstrip("->."))
            base = bare(node.parts[0])
            if base.kind != "member" or node.value.startswith("->"):
                break
            node = base
        found = self.type_of(base)
        if found is None or not found[0].startswith("struct "):
            return None
        struct, path = found[0][7:], ".".join(reversed(names))
        return (struct, path) if path in self.program.shapes.fields.get(struct, ()) else None

    def is_byte(self, node):
        """True if the value is 0-FF whatever happens"""
        node = bare(node)
        if node.kind == "number":
            return number_of(node) <= 0xFF
        if node.kind == "binary":
            if node.value == "&":
                return any(self.is_byte(part) for part in node.parts)
            if node.value in ("|", "^"):
                return all(self.is_byte(part) for part in node.parts)
            return node.value == ">>" and self.is_byte(node.parts[0]) or node.value in ("==", "!=", "<", ">", "<=", ">=")
        return self.type_of(node) == ("uint8_t", 0)

    def byte(self, node):
        """The low byte of an expression"""
        node = bare(node)
        if number_of(node) is not None:
            return number(number_of(node) & 0xFF)
        if self.is_byte(node):
            return copy.deepcopy(node)
        if node.kind == "cast" and node.value in BYTES and self.type_of(node.parts[0]) != ("int8_t", 0):
            return self.byte(node.parts[0])
        if node.kind == "binary" and node.value in ("|", "&", "^") and any(number_of(part) is not None
                                                                           for part in node.parts):
            return combined(node.value, *(self.byte(part) for part in node.parts))
        return cast("uint8_t", copy.deepcopy(node))

    # -- the two bytes of a value --

    def split(self, node, atom, loose=False):
        """(the high byte, the low byte) of an expression worked out at 'atom', or None. 'loose': a variable that is not
        two bytes put together may be cut here, "(uint8_t)(word >> 8)\""""
        node = bare(node)
        value = number_of(node)
        if value is not None:
            return (number(value >> 8), number(value & 0xFF)) if value <= 0xFFFF else None
        if self.is_byte(node):
            return number(0), copy.deepcopy(node)
        if node.kind == "unary" and node.value == "~" and number_of(node.parts[0]) is not None:
            value = ~number_of(node.parts[0])
            return number(value >> 8 & 0xFF), number(value & 0xFF)
        if node.kind == "call" and said(node.parts[0]) == "data_word" and self.type_of(node.parts[1]) == ("uint8_t", 1):
            return tuple(Expression("index", None, [closed(copy.deepcopy(node.parts[1])),
                                                    Expression("number", str(place), [], 0, 0)], 0, 0) for place in (0, 1))
        if node.kind == "cast" and node.value in ("uint16_t", "uint32_t"):
            return self.split(node.parts[0], atom)
        if node.kind == "binary":
            if node.value == "<<" and number_of(node.parts[1]) == 8:
                return self.byte(node.parts[0]), number(0)
            if node.value in ("|", "&", "^"):
                loose = any(number_of(one) is not None or one.kind == "unary" and one.value == "~"
                            and number_of(one.parts[0]) is not None for one in map(bare, node.parts))
                parts = [self.split(part, atom, loose) for part in node.parts]
                if None in parts:
                    return None
                return tuple(combined(node.value, one, other) for one, other in zip(*parts))
            return None
        if node.kind == "member":
            found = self.field(node)
            if found is None:
                return None
            names = marks(found) if found in self.program.split else self.program.shapes.halves(*found)
            if names is None:
                return None
            return tuple(member(node.parts[0], name, "->" if node.value.startswith("->") else ".") for name in names)
        if node.kind == "index" and node.parts[0].kind == "name" and node.parts[0].value in self.program.split:
            return tuple(member(node, one, ".") for one in marks(node.parts[0].value))
        if node.kind == "name" and node.value in self.view.variables:
            return self.through(node, atom) or (
                (cast("uint8_t", binary(">>", node, Expression("number", "8", [], 0, 0))), cast("uint8_t", node))
                if loose and self.view.variables[node.value].type == "uint16_t" else None)
        return None

    def through(self, node, atom):
        """The two bytes of what a variable was set to, where they are still that at 'atom'"""
        reaching = self.definition.get(id(node), ())
        if len(reaching) != 1:
            return None
        before = self.reached.definitions[next(iter(reaching))][0]
        pair = self.view.assignment(before)
        if pair is None or before is atom:
            return None
        halves = self.split(pair[1], before, bare(pair[1]).kind == "name")
        if not halves or not all(self.stands(half, before, atom, None) for half in halves):
            return None
        self.passed.append(before.statement)
        return halves

    # -- what may change in between --

    def read(self, node):
        """(the variables an expression reads, the places of the memory: (structure, first byte, end) or None for any,
        whether it reads the data by the bank chosen)"""
        names, places, bank = set(), [], False

        def visit(node):
            nonlocal bank
            if node.kind == "name":
                if node.value in self.types:
                    names.add(node.value)
                return
            if self.of_table(node):
                visit(node.parts[0].parts[1])
                return
            if node.kind == "member":
                found = self.field(node)
                if found is None or not self.program.data(found[0]):
                    places.append(self.place(node))
                inner = node
                while inner.kind == "member" and not inner.value.startswith("->"):
                    inner = bare(inner.parts[0])
                visit(inner.parts[0] if inner.kind == "member" else inner)
                return
            if node.kind == "call":
                name = node.parts[0].value if node.parts[0].kind == "name" else None
                if self.program.data(self.program.macros.get(name)):
                    bank = True
                elif name == "ELEMENT":
                    places.append(None)
                elif name not in PLACES:
                    places.append(None)
                for part in node.parts[1:]:
                    visit(part)
                return
            if node.kind == "unary" and node.value == "&":
                inner = bare(node.parts[0])
                for part in inner.parts if inner.kind in ("index", "member") else (inner,):
                    visit(part)
                return
            if node.kind == "unary" and node.value == "*" or node.kind == "index" and not (
                    node.parts[0].kind == "name" and (node.parts[0].value in self.program.tables
                                                      or node.parts[0].value in self.program.records)):
                kind = self.type_of(node.parts[0])
                if kind is None or not self.program.data(kind[0][7:]):
                    places.append(None)
            for part in node.parts:
                visit(part)
        visit(node)
        return names, places, bank

    def place(self, node):
        node = bare(node)
        found = self.field(node) if node.kind == "member" else None
        if found is None:
            return None
        place, size, _, many = self.program.shapes.fields[found[0]][found[1]]
        return None if many else (found[0], place, place + size)

    @staticmethod
    def apart(one, other):
        """True if two places of the memory have no byte in common, whatever record of its kind each is of"""
        if one is None or other is None:
            return False
        if one[0] == other[0]:
            return one[2] <= other[1] or other[2] <= one[1]
        return {one[0], other[0]} == {"object", "work_ram"}    # (a variable's own place, and an object's)

    @staticmethod
    def expressions(statement):
        found = list(statement.expressions)
        if statement.kind == "for" and statement.other:
            found += statement.other[0].expressions
        return found

    def changes(self, atom, names, places, bank, but=None):
        """True if the step may change what an expression reads (read()'s answer). 'but': a node of it whose own
        reading comes first: the call it is given to, and the write of its assignment, are after it"""
        statement = atom.statement
        if statement is None:
            return False
        if statement.kind == "declare":
            return any(name in names for name, _, _ in statement.names) or any(
                self.does(node, names, places, bank, None) for node in statement.expressions)
        return any(self.does(node, names, places, bank, but) for node in self.expressions(statement))

    def does(self, node, names, places, bank, but):
        holds = but is not None and any(part is but for part in node.walk())
        if node.kind == "assign" or node.kind in ("postfix", "unary") and node.value in ("++", "--"):
            target = bare(node.parts[0])
            if not holds and (target.value in names if target.kind == "name" else
                              any(not self.apart(self.place(target), place) for place in places)
                              or bank and "window_bank" in said(target)):
                return True
        elif node.kind == "unary" and node.value == "&" and bare(node.parts[0]).kind == "name":
            return not holds and bare(node.parts[0]).value in names
        elif node.kind == "call" and node.parts[0].kind == "name" and node.parts[0].value.upper() != node.parts[0].value:
            if not holds and (places or bank):
                return True
        return any(self.does(part, names, places, bank, but) for part in node.parts)

    def stands(self, half, before, atom, node):
        """True if 'half', worked out at the step 'before', is still that where 'node' is read, at 'atom'"""
        names, places, bank = self.read(half)
        if not names and not places and not bank:
            return True
        seen, pending = set(), [(after, False) for after in before.after]
        while pending:
            one, changed = pending.pop()
            if (one.index, changed) in seen:
                continue
            seen.add((one.index, changed))
            if one is atom:
                if changed or node is not None and self.changes(one, names, places, bank, node):
                    return False
            if one is before:
                continue
            changed = changed or self.changes(one, names, places, bank)
            pending += [(after, changed) for after in one.after]
        return True

    # -- what a read takes --

    def taken(self, slot, wide):
        """How a read of a word takes one of its bytes: (which, the node the byte takes the place of, what that is in, how
        it is written there: a function of the byte, or None as it is), or None. 'wide': the word may have more than 16
        bits"""
        node, target, summed = slot.node, None, False
        path = list(slot.path)
        inner = path[-1] if path else slot.statement

        def outer_of(place):
            return path[place - 1] if place else slot.statement
        at = len(path) - 1
        while at >= 0 and not isinstance(path[at], Statement):
            outer = path[at]
            kind = outer.kind
            if kind == "paren":
                pass
            elif kind == "binary" and outer.value == ">>" and outer.parts[0] is node and number_of(outer.parts[1]) == 8 \
                    and not summed:
                place, cut = at, False
                while place > 0 and not isinstance(path[place - 1], Statement):
                    up = path[place - 1]
                    if up.kind == "paren":
                        place -= 1
                    elif up.kind == "cast" and up.value == "uint8_t" \
                            or up.kind == "binary" and up.value == "&" and number_of(up.parts[1]) == 0xFF:
                        place, cut = place - 1, True
                        at = place
                    else:
                        cut = cut or up.kind == "cast" and up.value == "int8_t" \
                            or up.kind == "binary" and up.value == "&" and (number_of(up.parts[1]) or 256) <= 0xFF \
                            or up.kind == "assign" and up.parts[1] is path[place] \
                            and self.type_of(up.parts[0]) in (("uint8_t", 0), ("int8_t", 0))
                        break
                if wide and not cut:
                    return None
                return 0, path[at], outer_of(at), None
            elif kind == "cast" and outer.value == "uint8_t":
                return (1, target, inner, None) if summed else (1, outer, outer_of(at), None)
            elif kind == "cast" and outer.value == "int8_t":
                return 1, target or node, inner if target else outer, None
            elif kind == "cast" and outer.value == "int16_t" and not summed:
                up = outer_of(at)
                if not isinstance(up, Statement) and up.kind == "binary" and up.value in ("<", ">=") \
                        and up.parts[0] is outer and number_of(up.parts[1]) == 0:
                    return 0, outer, up, lambda half: cast("int8_t", half)
                return None
            elif kind == "cast" and outer.value in WIDER and outer.value.startswith("u"):
                pass
            elif kind == "binary" and outer.value == "&" and (number_of(outer.parts[1]) or 0x10000) <= 0xFF:
                if number_of(outer.parts[1]) == 0xFF and not summed:
                    return 1, outer, outer_of(at), None
                return 1, target or node, inner if target else outer, None
            elif kind == "binary" and outer.value == "&" and not summed and number_of(outer.parts[1]) is not None \
                    and number_of(outer.parts[1]) & 0xFF == 0 and number_of(outer.parts[1]) <= 0xFF00 \
                    and self.asked(path, at):
                mask = number_of(outer.parts[1]) >> 8
                return 0, outer, outer_of(at), lambda half: combined("&", half, number(mask))
            elif kind == "binary" and outer.value in ("|", "&", "^", "+", "-"):
                if not summed:
                    summed, target, inner = True, slot.node, slot.path[-1]
            elif kind == "assign":
                if outer.parts[1] is not node or outer.value not in copies.SUMS \
                        or self.type_of(outer.parts[0]) not in (("uint8_t", 0), ("int8_t", 0)):
                    return None
                return 1, target or node, inner if target else outer, None
            elif kind == "call" and outer.parts[0].kind == "name":
                params = self.program.params.get(outer.parts[0].value)
                place = next(place for place, part in enumerate(outer.parts) if part is node) - 1
                if params is None or place < 0 or params[place] != ("uint8_t", 0):
                    return None
                return 1, target or node, inner if target else outer, None
            else:
                return None
            node = outer
            at -= 1
        if slot.statement.kind == "return" and self.program.results[self.unit.name] == ("uint8_t", 0):
            return 1, target or node, inner if target else slot.statement, None
        return None

    def asked(self, path, at):
        """True if what is at 'at' is only asked whether it is 0"""
        at -= 1
        while at >= 0 and not isinstance(path[at], Statement) and path[at].kind == "paren":
            at -= 1
        if at < 0 or isinstance(path[at], Statement):
            return at >= 0 and path[at].kind in ("if", "while", "do")
        up = path[at]
        return up.kind == "binary" and (up.value in ("==", "!=") and number_of(up.parts[1]) == 0 or up.value in ("&&", "||"))

    # -- the words --

    def web(self, first):
        """The definitions of a word that meet at a read, and those reads: ({definition}, [(atom, place)])"""
        definitions, uses, pending = {first}, {}, [first]
        while pending:
            for atom, place in self.reached.uses.get(pending.pop(), ()):
                if (atom.index, place) in uses:
                    continue
                uses[atom.index, place] = atom, place
                event = atom.events[place]
                if event[0] != "use":
                    return None, None
                for definition in self.definition[id(event[2].node)]:
                    if definition not in definitions:
                        definitions.add(definition)
                        pending.append(definition)
        return definitions, [uses[key] for key in sorted(uses)]

    def word(self, first):
        """One word taken apart; True if it was"""
        definitions, uses = self.web(first)
        if not uses:
            return False
        name = self.reached.definitions[first][0].events[self.reached.definitions[first][1]][1]
        wide = BYTES[self.view.variables[name].type] > 2
        taken = [(atom, atom.events[place][2], self.taken(atom.events[place][2], wide)) for atom, place in uses]
        if any(how is None for _, _, how in taken):
            return False
        values, self.passed = {}, []
        for definition in sorted(definitions):
            atom = self.reached.definitions[definition][0]
            if atom.statement is None:
                return False
            if atom.statement.kind == "declare":
                value = next(value for one, _, value in atom.statement.names if one == name)
                if value is not None and number_of(value) != 0:
                    return False
                continue
            pair = self.view.assignment(atom)
            if pair is None:
                return False
            values[definition] = self.split(pair[1], atom, bare(pair[1]).kind == "name"
                                            and self.view.variables.get(bare(pair[1]).value) is not None)
            if values[definition] is None:
                return False
        if not values:
            return False
        wanted = {how[0] for _, _, how in taken}
        if 0 not in wanted and all(number_of(high) == 0 for high, _ in values.values()):
            return False                 # (a byte in a wide variable, or a flag: no two of anything)
        kept = {}
        if len(definitions) == 1:
            (definition, halves), = values.items()
            atom = self.reached.definitions[definition][0]
            for which in wanted:
                reads = [(at, slot) for at, slot, how in taken if how[0] == which]
                costly = len(reads) > 1 and any(part.kind in ("index", "call") for part in halves[which].walk()
                                                if not (part.kind == "call" and said(part.parts[0]) in PLACES))
                if costly or not all(self.stands(halves[which], atom, at, slot.node) for at, slot in reads):
                    kept[which] = None
        else:                            # (a byte that is the same number every time needs no variable)
            kept = {which: None for which in wanted
                    if len({number_of(halves[which]) for halves in values.values()}) > 1
                    or number_of(next(iter(values.values()))[which]) is None}
        for which in sorted(kept):
            kept[which] = self.name_for(which, taken, values, kept)
            if kept[which] is None:
                return False
        if kept:
            self.keep(values, kept)
        for _, slot, (which, target, outer, how) in taken:
            half = Expression("name", kept[which], [], 0, 0) if which in kept \
                else copy.deepcopy(next(iter(values.values()))[which])
            half = how(half) if how else half
            self.place_byte(target, half, outer)
        gone = [id(self.reached.definitions[definition][0].statement) for definition in values]
        for name in kept.values():
            self.declare(name)
            self.mine.add(name)
        self.unit.tidy(gone)
        self.unread({id(statement) for statement in self.passed})
        if kept:                         # ("players_needed = players;", of a byte the C had a variable for)
            Copied(self.unit.function).run()
        self.program.count["words"] += 1
        self.program.count["kept"] += len(kept)
        return True

    def unread(self, passed):
        """The words the one taken apart was made from, where nothing reads them any more"""
        while passed:
            self.look()
            gone = [id(atom.statement) for definition, (atom, _) in enumerate(self.reached.definitions)
                    if atom.statement is not None and id(atom.statement) in passed
                    and not self.reached.uses.get(definition) and quiet(atom.statement.expressions[0].parts[1])]
            if not gone:
                return
            self.unit.tidy(gone)
            passed -= set(gone)

    def place_byte(self, target, half, outer):
        if not isinstance(outer, Statement):
            if outer.kind == "assign" and outer.parts[1] is target:
                half = self.written(outer.parts[0], half)
        put(target, half, outer)

    def written(self, target, half):
        """What is written to a byte: without a cast from a byte to the other kind of byte, a number as the field has it"""
        half, value = self.uncast(half), number_of(half)
        if value is not None and self.type_of(target) == ("int8_t", 0):
            value -= 0x100 if value >= 0x80 else 0
            text = f"0x{abs(value):X}" if abs(value) > 9 else str(abs(value))
            half = Expression("number", text, [], 0, 0)
            return half if value >= 0 else Expression("unary", "-", [half], 0, 0)
        return half

    def uncast(self, node):
        """What is written to a byte, without a cast from a byte to the other kind of byte"""
        if node.kind == "cast" and node.value in ("uint8_t", "int8_t") \
                and self.type_of(node.parts[0]) in (("uint8_t", 0), ("int8_t", 0)):
            return node.parts[0]
        return node

    def name_for(self, which, taken, values, kept):
        """The name of the variable a byte is kept in: the field's it goes to, or the one's it comes from"""
        names = []
        for _, _, (one, target, outer, _) in taken:
            if one == which and not isinstance(outer, Statement) and outer.kind == "assign":
                names.append(bare(outer.parts[0]))
        names += [bare(halves[which]) for halves in values.values()]
        for node in names:
            while node.kind in ("cast", "binary", "paren"):
                node = node.parts[0]
            if node.kind == "member":
                name = node.value.lstrip("->.")
                name = self.program.names.get(name, name)
            elif node.kind == "name" and node.value in self.view.variables:
                name = node.value
            else:
                continue
            used = {part.value for statement in self.unit.statements() for one in self.expressions(statement)
                    for part in one.walk() if part.kind == "name"} | set(self.types) | set(self.program.results)
            used |= set(kept.values()) | {"ram"}
            place, stem = 1, re.sub(r"_\d+$", "", name)
            name = stem
            while name in used:
                place += 1
                name = f"{stem}_{place}"
            return name
        return None

    def keep(self, values, kept):
        """The bytes in variables of their own where the word was set"""
        lists = self.view.lists()
        for definition, halves in values.items():
            statement = self.reached.definitions[definition][0].statement
            around, _ = lists[id(statement)]
            at = next(place for place, one in enumerate(around) if one is statement)
            made = []
            for which in sorted(kept):
                new = Statement("expression", 0)
                new.expressions = [Expression("assign", "=", [Expression("name", kept[which], [], 0, 0),
                                                              self.uncast(halves[which])], 0, 0)]
                made.append(new)
            lone = [one for one in self.unit.statements() if one.kind in ("if", "while", "do", "for")
                    and (one.body is around or one.other is around and one.kind == "if")]
            around[at:at] = made
            if lone:                     # (a lone statement of an if: the word's own goes with tidy())
                around[:] = [block_of(list(around))]

    def declare(self, name):
        body = self.unit.function.body
        first = next((one for one in body if one.kind == "declare" and one.type == "uint8_t"), None)
        if first is None:
            first = Statement("declare", 0)
            first.type = "uint8_t"
            body.insert(0, first)
        first.names = first.names + [(name, 0, Expression("number", "0", [], 0, 0))]
        first.expressions = [value for _, _, value in first.names if value is not None]

    def signed_by(self, node):
        """The field of a word whose high byte is taken as a number with a sign, "(int8_t)(object->z_speed >> 8)", or None"""
        inner = bare(node.parts[0]) if node.kind == "cast" and node.value == "int8_t" else None
        if inner is None or inner.kind != "binary" or inner.value != ">>" or number_of(inner.parts[1]) != 8:
            return None
        word = bare(inner.parts[0])
        return word if word.kind == "member" and self.type_of(word) in (("uint16_t", 0), ("int16_t", 0)) else None

    def direct(self):
        """"(uint8_t)(((a << 8) | b) >> 8)", and the byte of a word that has a name for it, where they are read"""
        done = 0

        def visit(node, outer):
            nonlocal done
            for part in node.parts:
                visit(part, node)
            which, inner = None, None
            if node.kind == "binary" and node.value in ("<", ">=") and number_of(node.parts[1]) == 0:
                word = self.signed_by(bare(node.parts[0]))   # ("(int8_t)(object->z_speed >> 8) < 0")
                if word is not None:
                    node.parts[0] = word if self.type_of(word) == ("int16_t", 0) else cast("int16_t", word)
                    self.program.count["signs"] += 1
                    done += 1
                return
            if node.kind == "binary" and node.value == ">>" and number_of(node.parts[1]) == 8:
                which, inner = 0, bare(node.parts[0])
                known = self.type_of(inner) in (("uint16_t", 0),)
                if inner.kind == "binary":
                    known = inner.value == "|" and any(bare(part).kind == "binary" and bare(part).value == "<<"
                                                       and self.is_byte(bare(part).parts[0]) for part in inner.parts)
                if not known:
                    return
            elif node.kind == "cast" and node.value == "uint8_t":
                which, inner = 1, bare(node.parts[0])
            if inner is None or inner.kind not in ("member", "index", "binary"):
                return
            if inner.kind == "binary" and not any(bare(part).kind == "binary" and bare(part).value == "<<"
                                                  for part in inner.parts):
                return
            halves = self.split(inner, None) if self.type_of(inner) != ("uint8_t", 0) else None
            if halves is not None:
                self.place_byte(node, halves[which], outer)
                self.program.count["direct"] += 1
                done += 1
        for statement in list(self.unit.statements()):
            if statement.kind != "declare":
                for node in self.expressions(statement):
                    visit(node, statement)
        if done:
            self.unit.tidy()
        return done

    def run(self):
        """The function's words taken apart: how many"""
        done = 0
        for _ in range(200):
            self.look()
            for number_, (atom, place) in enumerate(self.reached.definitions):
                name = atom.events[place][1]
                if name in self.view.variables and self.view.variables[name].type in WORDS \
                        and atom.index in self.reached.live and atom.statement is not None \
                        and atom.statement.kind == "expression" and self.word(number_):
                    done += 1
                    break
            else:
                break
        self.look()
        done += self.direct()
        self.look()
        if done:
            self.signs()
            self.free()
        self.uncut()
        return done

    def free(self):
        """"kind_2", where the word that had the name "kind" is gone, is kind"""
        for name in sorted(self.mine & set(self.types)):
            stem = re.sub(r"_\d+$", "", name)
            nodes = [node for statement in self.unit.statements() for one in self.expressions(statement)
                     for node in one.walk() if node.kind == "name"]
            if stem == name or stem in {node.value for node in nodes} | set(self.types) | set(self.program.results):
                continue
            for node in nodes:
                node.value = stem if node.value == name else node.value
            for statement in self.unit.function.body:
                if statement.kind == "declare":
                    statement.names = [(stem if one == name else one, *more) for one, *more in statement.names]
            self.look()

    def signs(self):
        """"(int8_t)(uint8_t)dx", of a dx that is an int8_t, is dx"""
        for statement in self.unit.statements():
            for whole in self.expressions(statement):
                for node in list(whole.walk()):
                    inner = bare(node.parts[0]) if node.kind == "cast" and node.value == "int8_t" else None
                    if inner is not None and inner.kind == "cast" and inner.value == "uint8_t" \
                            and self.type_of(inner.parts[0]) == ("int8_t", 0):
                        new = closed(bare(inner.parts[0]))
                        node.kind, node.value, node.parts = new.kind, new.value, new.parts

    # -- two fields written by one number, two fields that go together --

    def pair(self, node, places):
        """The two fields a word of the memory that nobody reads whole is written as, "ram.state_and_timer = 0x464u;\""""
        if node.kind != "assign" or node.value != "=" or bare(node.parts[0]).kind != "member" \
                or self.field(bare(node.parts[0])) not in places:
            return None
        target = bare(node.parts[0])
        halves = self.split(node.parts[1], None)
        if halves is None:
            return None
        names, made = self.program.shapes.halves(*self.field(target)), []
        for name, half in zip(names, halves):
            field = member(target.parts[0], name, "->" if target.value.startswith("->") else ".")
            made.append(Expression("assign", "=", [field, self.written(field, self.uncast(half))], 0, 0))
        reads, places_read, _ = self.read(made[1].parts[1])
        return None if places_read and not all(place and place[0] != self.field(target)[0] for place in places_read) \
            else made

    def only_written(self, places):
        """How the function uses the words of 'places': [((structure, field), True where it writes two bytes put together)],
        nothing for one whose address it takes"""
        self.look()
        self.passed, found = [], []

        def visit(node):
            place = self.field(node) if node.kind == "member" else None
            if place in places:
                found.append((place, False))
            if self.pair(node, places):
                found.append((self.field(bare(node.parts[0])), True))
                visit(node.parts[1])
                return
            if node.kind == "unary" and node.value == "&" and bare(node.parts[0]).kind == "member":
                node = bare(node.parts[0])
            for part in node.parts:
                visit(part)
        for statement in self.unit.statements():
            for node in self.expressions(statement):
                visit(node)
        return found

    def pairs(self, places):
        """Those writes, a field at a time: how many"""
        self.look()
        self.passed, done = [], 0
        for statement in list(self.unit.statements()):
            made = self.pair(statement.expressions[0], places) if statement.kind == "expression" else None
            if made:
                self.instead(statement, made)
                done += 1
        if done:
            self.unit.tidy()
        self.program.count["pairs"] += done
        return done

    def instead(self, statement, expressions):
        """'expressions', a statement each, where 'statement' is"""
        around, _ = self.view.lists()[id(statement)]
        at = next(place for place, one in enumerate(around) if one is statement)
        made = []
        for expression in expressions:
            made.append(Statement("expression", 0))
            made[-1].expressions = [expression]
        lone = any(one.kind in ("if", "while", "do", "for")
                   and (one.body is around or one.other is around and one.kind == "if") for one in self.unit.statements())
        around[at:at + 1] = made
        if lone and len(made) > 1:
            around[:] = [block_of(list(around))]

    def alike(self, high, low, stem):
        """"zoom_x = ((object->zoom_x << 8) | object->zoom_y) + 0x101u;", of two fields the game's file says hold the same
        there and no step takes past a byte, is "zoom = object->zoom_x + 1u;": the word is the same byte twice, and so is
        every number it is compared with"""
        self.look()
        words, handled = {}, set()

        def twice(node):
            value = number_of(node)
            return None if value is None or value > 0xFFFF or value >> 8 != value & 0xFF else number(value & 0xFF)

        def single(node):
            """The byte a word is twice, or None"""
            node = bare(node)
            if node.kind == "name" and node.value in words:
                handled.add(id(node))
                return Expression("name", node.value, [], 0, 0)
            if node.kind == "binary" and node.value in ("+", "-") and twice(node.parts[1]) is not None:
                inner = single(node.parts[0])
                return inner and binary(node.value, inner, twice(node.parts[1]))
            if node.kind == "binary" and node.value == "|":
                one, other = map(bare, node.parts)
                one = bare(one.parts[0]) if one.kind == "binary" and one.value == "<<" and number_of(one.parts[1]) == 8 \
                    else None
                if one is not None and one.kind == other.kind == "member" and said(one.parts[0]) == said(other.parts[0]) \
                        and (one.value.lstrip("->."), other.value.lstrip("->.")) == (high, low):
                    handled.update((id(one), id(other)))
                    return copy.deepcopy(one)
            return None
        sets = [(statement, statement.expressions[0]) for statement in self.unit.statements()
                if statement.kind == "expression" and statement.expressions[0].kind == "assign"
                and statement.expressions[0].value == "=" and statement.expressions[0].parts[0].kind == "name"
                and statement.expressions[0].parts[0].value in self.view.variables]
        while True:
            more = {node.parts[0].value for _, node in sets if single(node.parts[1])} - set(words)
            if not more:
                break
            words.update(dict.fromkeys(more))
        used = {part.value for statement in self.unit.statements() for one in self.expressions(statement)
                for part in one.walk() if part.kind == "name"} | set(self.types) | set(self.program.results) | {"ram"}
        for word in words:
            name = re.sub(r"_(?:halfword|\d+)$", "", word)
            name = stem if name in (high, stem) else name
            place, base = 1, name
            while name in used - {word} or name in words.values():
                place += 1
                name = f"{base}_{place}"
            words[word] = name
        for _, node in sets:
            if node.parts[0].value in words:
                value = single(node.parts[1])
                if value is None:
                    raise SystemExit(f"fields: ALIKE: {self.unit.name}: {node.parts[0].value} is set to something else too")
                node.parts[1] = value
                handled.update(id(part) for part in value.walk())
                handled.add(id(node.parts[0]))

        def visit(node):
            for part in node.parts:
                visit(part)
            if node.kind == "cast" and node.value == "uint8_t":
                inner = bare(node.parts[0])
                if inner.kind == "binary" and inner.value == ">>" and number_of(inner.parts[1]) == 8:
                    inner = bare(inner.parts[0])
                if inner.kind == "name" and inner.value in words:
                    node.kind, node.value, node.parts = "name", inner.value, []
                    handled.add(id(node))
            if node.kind == "binary" and node.value in ("<", "<=", ">", ">=", "==", "!=") \
                    and twice(node.parts[1]) is not None and single(node.parts[0]) is not None \
                    and single(node.parts[0]).kind != "binary":
                node.parts = [single(node.parts[0]), twice(node.parts[1])]
                handled.update(id(part) for part in node.parts[0].walk())
        for statement in self.unit.statements():
            if statement.kind != "declare":
                for node in self.expressions(statement):
                    visit(node)
        for statement in self.unit.statements():
            if statement.kind == "declare":
                continue
            for whole in self.expressions(statement):
                for node in whole.walk():
                    if node.kind == "name" and node.value in words:
                        if id(node) not in handled:
                            raise SystemExit(f"fields: ALIKE: {self.unit.name}: {node.value} is read as a word")
                        node.value = words[node.value]
        if not words:
            raise SystemExit(f"fields: ALIKE: {self.unit.name}: no word of {high} and {low}")
        for statement in self.unit.function.body:
            if statement.kind == "declare":
                statement.names = [one for one in statement.names if one[0] not in words]
                statement.expressions = [value for _, _, value in statement.names if value is not None]
        self.unit.function.body[:] = [one for one in self.unit.function.body if one.kind != "declare" or one.names]
        for name in words.values():
            self.declare(name)
        self.unit.tidy()
        Copied(self.unit.function).run()
        self.look()
        for statement in list(self.unit.statements()):   # ("zoom = object->zoom_x; bigger_zoom = zoom + 1u;")
            node = statement.expressions[0] if statement.kind == "expression" else None
            if node is None or node.kind != "assign" or node.parts[0].kind != "name" \
                    or node.parts[0].value not in words.values() or bare(node.parts[1]).kind != "member":
                continue
            around, place = self.view.lists()[id(statement)]
            after = around[place + 1].expressions[0] if place + 1 < len(around) \
                and around[place + 1].kind == "expression" else None
            reads = [part for one in self.unit.statements() if one.kind != "declare" for whole in self.expressions(one)
                     for part in whole.walk() if part.kind == "name" and part.value == node.parts[0].value
                     and part is not node.parts[0]]
            if after is not None and after.kind == "assign" and len(reads) == 1 \
                    and any(part is reads[0] for part in after.parts[1].walk()):
                new = bare(node.parts[1])
                reads[0].kind, reads[0].value, reads[0].parts = new.kind, new.value, new.parts
                self.unit.tidy([id(statement)])
                self.look()
        self.program.count["alike"] += 1

    def uncut(self):
        """The names of the fields the bytes of the data's words are copied to, straight or by a variable"""
        def source(node):
            while node.kind in ("paren", "cast") or node.kind == "binary" and node.value in ("|", "&") \
                    and number_of(node.parts[1]) is not None:
                node = node.parts[0]
            reaching = self.definition.get(id(node), ())
            if node.kind == "name" and len(reaching) == 1:
                pair = self.view.assignment(self.reached.definitions[next(iter(reaching))][0])
                return source(pair[1]) if pair and bare(pair[1]).kind != "name" else node
            return node

        for statement in self.unit.statements():
            for whole in self.expressions(statement):
                for node in whole.walk():
                    target = bare(node.parts[0]) if node.kind == "assign" else None
                    value = source(node.parts[1]) if node.kind == "assign" else None
                    if target is not None and target.kind == "member" and value.kind == "member" \
                            and value.value.lstrip("->.") in self.program.bytes:
                        kind = self.type_of(target)
                        self.votes.append((value.value.lstrip("->."), target.value.lstrip("->."), kind and kind[0]))

    def whole(self):
        """The words of the data taken as candidates that are still read whole, or by their table's name"""
        found = set()

        def visit(node):
            if self.of_table(node):
                visit(bare(node.parts[0]).parts[1])
                return
            if node.kind == "member" and self.field(node) in self.program.split:
                found.add(self.field(node))
            if node.kind == "name" and node.value.replace("_ADDRESS", "") in self.program.split:
                found.add(node.value.replace("_ADDRESS", ""))
            for part in node.parts:
                visit(part)
        for statement in self.unit.statements():
            for node in self.expressions(statement):
                visit(node)
        return found


# ---- the program ----

def names_of(split, votes, said_names, shapes):
    """{a word of the data: (the names of its two bytes, their types)}, by what they are copied to; and the ones nothing
    names: {word: why}"""
    found, left = {}, {}
    for word in sorted(split, key=str):
        text = word if isinstance(word, str) else ".".join(word)
        names, kinds = list(said_names.get(text, (None, None))), []
        for place, mark in enumerate(marks(word)):
            count = votes.get(mark, Counter())
            told = {name for name, _ in count}
            if names[place] is None and len(told) == 1:
                names[place] = next(iter(told))
            kinds.append("int8_t" if {kind for _, kind in count} == {"int8_t"} else "uint8_t")
        if None in names:
            left[word] = "copied to fields of several names, or to none"
        elif names[0] == names[1] or not isinstance(word, str) and any(
                name in shapes.fields[word[0]] and name != word[1] for name in names):
            left[word] = f"{names[0]} and {names[1]} are not two names of its own"
        else:
            found[word] = tuple(names), tuple(kinds)
    return found, left


def split_field(layouts, struct, field, names, kinds):
    offset = next(offset for offset, name in layouts.names[struct].items() if name == field)
    for place, name, kind in zip((offset, offset + 1), names, kinds):
        layouts.fields[struct][place], layouts.names[struct][place] = 8, name
        layouts.signed[struct][place] = kind == "int8_t"


def structure_for(layouts, names, kinds, said_structures):
    """The structure of the data with just these two bytes, one the program has or a new one"""
    for struct, fields in layouts.names.items():
        if struct in pointers.ROM_STRUCTS and pointers.STRUCTS[struct] == 2 and struct not in pointers.ELEMENTS \
                and (fields.get(0), fields.get(1)) == names:
            return struct
    struct = said_structures.get(names, "_and_".join(names))
    pointers.STRUCTS[struct] = 2
    pointers.ROM_STRUCTS.add(struct)
    layouts.fields[struct], layouts.names[struct], layouts.signed[struct] = {}, {}, {}
    layouts.fields[struct].update({0: 8, 1: 8})
    layouts.names[struct].update(dict(enumerate(names)))
    layouts.signed[struct].update({place: kind == "int8_t" for place, kind in enumerate(kinds)})
    return struct


def tidy(texts, prototypes, parts, opened, said_here, report=print):
    """The program's C and prototypes ({entry: text}), changed; see plainer.py"""
    layouts = parts.layouts.__self__
    shapes = Shapes("\n".join([*parts.layouts(), *opened.structure.declarations()]))
    named = {item.name: key for key, item in parts.named.tables.items() if item.indexed}
    tables = {item.name: f"{'' if item.signed else 'u'}int{item.bits}_t" for item in parts.named.tables.values()
              if item.indexed}
    records = {name: kind for name, (kind, _) in parts.records.items()}
    records.update({name: f"struct {struct}" for name, struct in pointers.RECORD_TABLES.values()})
    kept, names = said_here.get("KEEP", {}), said_here.get("NAMES", {})
    units = {key: Unit(text) for key, text in texts.items()}
    for key, unit in units.items():
        if not unit.same and unit.function.body:
            raise SystemExit(f"fields: {unit.name}: not written back as it was")
    words = [(struct, field) for struct, fields in shapes.fields.items() if struct in pointers.ROM_STRUCTS
             for field, (_, _, kind, many) in fields.items() if kind in ("uint16_t", "int16_t") and not many]
    words += [name for name, kind in tables.items() if kind == "uint16_t"]
    spelled = {word if isinstance(word, str) else ".".join(word): word for word in words}
    lost = sorted((set(kept) | set(names)) - set(spelled))
    if lost:
        raise SystemExit("fields: no word of the data: " + ", ".join(lost))
    split = {word for text, word in spelled.items() if text not in kept}
    mentions = {key: set(re.findall(r"[A-Za-z_]\w*", text)) for key, text in texts.items()}

    def concerns(word):
        name = word if isinstance(word, str) else word[1]
        return {key for key, found in mentions.items() if name in found or f"{name}_ADDRESS" in found}
    at = {word: concerns(word) for word in split}
    split = {word for word in split if any(" >> 8" in texts[key] for key in at[word])}

    def looked_at(keys, split, *known):
        """The functions of 'keys' as they are with 'split' in two: {key: (Function, its unit)}"""
        program.take(split, *known)
        found = {}
        for key in keys:
            unit = Unit(texts[key])
            function = Function(program, unit)
            try:
                function.done = 0
                if unit.name in alike:
                    function.alike(*alike[unit.name])
                    function.done = 1
                function.done += function.run()
            except copies.Unreadable as problem:
                program.count[f"as they were ({problem})"] += 1
                unit = Unit(texts[key])
                function = Function(program, unit)
                function.done = 0
                function.look()
            found[key] = function
        return found
    program = Program(units.values(), shapes, tables, records)
    alike = said_here.get("ALIKE", {})
    lost = sorted(set(alike) - {unit.name for unit in units.values()})
    if lost:
        raise SystemExit("fields: ALIKE of no function: " + ", ".join(lost))
    # the data's words first: those no function reads whole, a try after another until none is
    halved = {key for key, text in texts.items() if " >> 8" in text}
    tried = looked_at(sorted(set().union(*(at[word] for word in split)) & halved), split)
    split -= set().union(*(function.whole() for function in tried.values()))
    split &= {program.bytes[mark][0] for function in tried.values() for mark, _, _ in function.votes}
    tried = looked_at(sorted(set().union(*(at[word] for word in split))), split)
    reasons = {}
    while True:
        whole = set().union(*(function.whole() for function in tried.values()))
        votes = {}
        for function in tried.values():
            for mark, name, kind in function.votes:
                votes.setdefault(mark, Counter())[name, kind] += 1
        found, left = names_of(split - whole, votes, names, shapes)
        gone = whole | set(left)
        if not gone:
            break
        reasons.update(left)
        split -= gone
        tried.update(looked_at(sorted(set().union(*(at[word] for word in gone))), split))
    unused = sorted(set(names) - {word if isinstance(word, str) else ".".join(word) for word in found})
    if unused:
        raise SystemExit("fields: NAMES of words that are read whole: " + ", ".join(unused))
    program.count.clear()
    called = {mark: name for word, (two, _) in found.items() for mark, name in zip(marks(word), two)}
    done = looked_at([key for key, text in texts.items() if " >> 8" in text or " << 8" in text
                      or any(key in at[word] for word in found)], set(found), called,
                     {mark: kind for word, (_, two) in found.items() for mark, kind in zip(marks(word), two)})
    # the words of the memory that are only ever written, two fields at once
    places = {(struct, path) for struct in shapes.fields if struct not in pointers.ROM_STRUCTS
              for path in shapes.fields[struct] if shapes.halves(struct, path)}
    last = {path.rpartition(".")[2] for _, path in places}
    with_it = [key for key, found_there in mentions.items() if found_there & last]
    done.update(looked_at([key for key in with_it if key not in done], set(found), called, program.kinds))
    written_only = Counter()
    for key in with_it:
        written_only.update(done[key].only_written(places))
    places = {place for place in places if written_only[place, True] and not written_only[place, False]}
    for key in with_it:
        done[key].done += done[key].pairs(places)
    for word, (two, kinds) in found.items():
        if isinstance(word, tuple):
            split_field(layouts, *word, two, kinds)
            continue
        del parts.named.tables[named[word]]
        parts.data_labels[named[word]] = word
        parts.records[word] = f"struct {structure_for(layouts, two, kinds, said_here.get('STRUCTURES', {}))}", True
    report(f"fields:     {program.count['words']} words taken apart ({program.count['kept']} bytes kept in a variable of "
           f"their own), {program.count['direct']} bytes of a word read by their own name, "
           f"{program.count['signs']} words asked their sign whole, "
           f"{program.count['pairs']} words written as their two fields, {program.count['alike']} functions that step two "
           f"fields that hold the same; "
           f"{len(found)} words of the data are two fields")
    for word, (two, kinds) in sorted(found.items(), key=str):
        report(f"            {word if isinstance(word, str) else '.'.join(word)}: {', '.join(two)}")
    for word, why in sorted(reasons.items(), key=str):
        report(f"            {word if isinstance(word, str) else '.'.join(word)}: a word still, {why}")
    for problem, times in program.count.items():
        if problem.startswith("as they were"):
            report(f"            {times} functions {problem}")
    byte = re.compile(r"\b(?:" + "|".join(sorted(called, key=len, reverse=True)) + r")\b") if called else None

    def written(key, text):
        text = done[key].unit.text() if key in done and done[key].done else text
        return byte.sub(lambda mark: called[mark[0]], text) if byte else text
    return {key: written(key, text) for key, text in texts.items()}, prototypes
