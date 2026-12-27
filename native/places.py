"""
Name:        places.py
Description: every address of the program as what it is to C: a variable, a record's field, an element, a pointer
Version:     0.1.0
Created:     25-12-2026
Modified:    26-12-2026
Author:      Sebastian Toyos

The last part of the native stage. The values still have the numbers the original has for its addresses; memory.py's map says
what is at each. Types says which variables have one and to what; Places changes each read and write by address into one of a
cell (a leaf whose key is ("cell", root, steps): from a memory by its name, or "*" from the pointer that is its first kid);
MemoryWriter writes them, and the addresses that are values, as C.
"""
import collections
import os
import re

from . import tree, value as v
from .facts import calls_of, node_of
from .memory import WHOLE, Lost, Memory, is_code
from .program import change_values, statements, values
from .webs import own_names, rename_local


def over(value, size, _=None):
    """'value' (32 bits) by 'size', when it is that many whole times; or None"""
    if size == 1:
        return value
    kind = value[0]
    power = size.bit_length() - 1 if not size & (size - 1) else None
    if kind == "c":
        number = value[2] - (1 << 32) if value[2] >> 31 else value[2]
        return None if number % size else v.number(number // size, 32)
    if kind == "shl":
        for count in range(value[3], -1, -1):
            if size % (1 << count) == 0 and (inner := over(value[2], size >> count)) is not None:
                return v.shift("shl", inner, value[3] - count) if value[3] > count else inner
        return None
    if kind == "mul" and value[3][0] == "c":
        if value[3][2] % size == 0:
            return v.make("mul", value[2], v.number(value[3][2] // size, 32))
        return None
    if kind in ("add", "sub"):
        one, other = over(value[2], size), over(value[3], size)
        return None if one is None or other is None else v.make(kind, one, other)
    if kind == "neg":
        inner = over(value[2], size)
        return None if inner is None else v.make("neg", inner)
    if power and not v.bits_set(value) & (size - 1):
        if kind == "zext" or not v.bits_set(value) >> 31:
            return v.shift("shr", value, power)
        return v.shift("sar", value, power)
    return None


def whole_or_not(term, size, _=None):
    """'over', for what only asks what is there and not where"""
    return over(term, size) or term


def terms(value):
    return terms(value[2]) + terms(value[3]) if value[0] == "add" else [value]


def signed(number):
    return number - (1 << 32) if number >> 31 else number


def linked(value):
    """The 16 bits an address has for its low half, when the high one is another's: a link followed from where that is"""
    if value[0] == "or":
        for high, low in (value[2:4], value[3:1:-1]):
            if high[0] == "and" and high[3] == ("c", 32, 0xFFFF0000) and low[1] == 32:
                return v.trunc(low, 16)
    return None


def link_of(value):
    """The variable or the cell that has the address 'value' is: itself, or the 16 bits it keeps of it"""
    if value[0] == "sext" and value[2][1] == 16:
        value = value[2]
    elif value[0] == "or" and value[3] in (("c", 32, 0xC0000), ("c", 32, 0xFFFF0000)):
        value = value[2]
        value = value[2] if value[0] == "zext" and value[2][1] == 16 else value
    value = linked(value) or value
    return value if value[0] == "leaf" else None


class Unsaid(Exception):
    """What the C cannot say yet"""


class Kind:
    """What a variable that has an address points to: 'type', whether it is of the program's data, and how many bytes past
    its record's start the number is"""
    __slots__ = ("type", "constant", "bias", "kept")

    def __init__(self, kind, constant=False, bias=0, kept="*"):
        self.type, self.constant, self.bias, self.kept = kind, constant, bias, kept

    def __eq__(self, other):
        return type(other) is Kind and (self.type, self.constant, self.bias) == (other.type, other.constant, other.bias)

    def __hash__(self):
        return hash((self.type, self.constant, self.bias))

    def __repr__(self):
        return ("const " if self.constant else "") + c_type(self.type) + (f" + {self.bias}" if self.bias else "")


def c_type(kind):
    if kind[0] == "int":
        return {"bool": "bool", "letter": "char", "colour": "struct colour", "traits": "struct sprite_traits", "step": "uint16_t", "decimal": "uint32_t", "clock": "uint32_t"}[kind[3]] if kind[3:] else f"{'' if kind[2] else 'u'}int{kind[1]}_t"
    if kind[0] == "struct":
        return "struct " + WHOLE.get(kind[1], kind[1])
    if kind[0] == "code":
        return kind[1]
    if is_code(kind[1]):
        return kind[1][1]
    return ("const " if kind[2] else "") + c_type(kind[1]) + " *"


# ======== which variables have an address ========

HINT, CELL, RECORD, FIXED, ELEMENT = 10 ** 9, 10 ** 7, 10 ** 5, 10 ** 3, 1


# a build that checks what is assumed (NATIVE_CHECKED, the program's functions by hand): not where a stretch is by hand
CHECKED = set(re.findall(r"^@instead (\w+)", open(os.environ["NATIVE_CHECKED"], encoding="utf-8").read(), re.M)) if os.environ.get("NATIVE_CHECKED") else None


class Types:
    """found: {(function, variable): Kind}. 'told' is what the profile says of some, the same way, or None for a number"""

    def __init__(self, program, memory):
        self.program, self.memory = program, memory
        self.told = {one: said and Kind(*said) for one, said in memory.told.items()}
        self.symbols = program.symbols
        self.above, self.votes, self.derived = {}, collections.defaultdict(collections.Counter), []
        for function in program.functions.values():
            memory.function = function.name
            self.look(function)
        self.found = self.settle()
        first = self.votes
        for _ in range(3):
            # (what is some bytes past a pointer: what its record has there)
            self.votes = collections.defaultdict(collections.Counter, {one: collections.Counter(mine) for one, mine in first.items()})
            for to, base, count in self.derived:
                kind = self.found.get(base)
                if kind:
                    for one in self.past(kind, count):
                        self.vote(to, one, FIXED)
            before, self.found = self.found, self.settle()
            if before == self.found:
                break

    def root(self, one):
        self.above.setdefault(one, one)
        while self.above[one] != one:
            self.above[one] = self.above[self.above[one]]
            one = self.above[one]
        return one

    def join(self, a, b):
        if (a in self.told and self.told[a] is None) != (b in self.told and self.told[b] is None):
            return                              # (a number that is made an address there)
        a, b = self.root(a), self.root(b)
        if a != b:
            self.above[max(a, b)] = min(a, b)

    def variable(self, function, value):
        """The variable an address starts from"""
        leaf = link_of(value)
        if leaf is None:
            return None
        if leaf[3][0] in ("local", "deref"):
            return node_of(function, leaf)
        if leaf[3][0] == "call" and leaf[3][1] in self.program.functions:
            return leaf[3][1], "return"
        return None

    def cell_kind(self, value):
        """What a cell that keeps an address points to"""
        leaf = link_of(value)
        if leaf is None:
            return None
        try:
            kind = cell_type(self.memory, self.symbols, leaf)
        except Lost:
            return None
        return Kind(kind[1], kind[2]) if kind and kind[0] == "ptr" else None

    def offset_kind(self, value):
        """What an address points to that is a table's plus how far from it another place is, which the table says"""
        for term in terms(value):
            leaf = link_of(term)
            try:
                kind = leaf and cell_type(self.memory, self.symbols, leaf)
            except Lost:
                continue
            if kind and kind[0] == "ptr" and kind[3][0] == "-":
                return Kind(kind[1], kind[2])
        return None

    def split(self, function, value):
        """(the variable, the number added) of an address with no more than one of each"""
        base, count = None, 0
        for term in terms(value):
            if term[0] == "c":
                count += signed(term[2])
            elif base is None and (base := self.variable(function, term)):
                pass
            else:
                return None, 0
        return base, count

    def sum(self, function, value):
        """(the variable, the number added, whether there is more) of an address"""
        base, count, more = None, 0, False
        for term in terms(value):
            if term[0] == "c":
                count += signed(term[2])
            elif base is None and (base := self.variable(function, term)):
                pass
            else:
                more = True
        return base, count, more

    def is_place(self, count):
        """Whether a number that is added is the address itself, and the variable how far from it"""
        try:
            return abs(count) >= 0x400 and bool(self.memory.memory_at(count & 0xFFFFFFFF))
        except Lost:
            return False

    def past(self, kind, count):
        """What there is so many bytes past what a pointer is to"""
        found = []

        def stop(type_, inner, _):
            if not inner:
                found.append(Kind(type_, kind.constant))
            return False
        try:
            self.memory.index([], kind.type, kind.bias + count, [], stop)
        except Lost:
            pass
        return found

    def vote(self, one, kind, weight):
        self.votes[one][kind] += weight

    def gives(self, function, to, value):
        """'to' gets 'value'"""
        if value[0] == "select":
            self.gives(function, to, value[3])
            self.gives(function, to, value[4])
            return
        if value[0] == "xor" and value[3][0] == "c":    # (the other one of two)
            self.gives(function, to, value[2])
            return
        kind = self.cell_kind(value) or self.offset_kind(value)
        if kind:
            self.vote(to, kind, CELL)
            return
        if value[0] == "trunc" and value[1] == 16:
            value = value[2]
        base, count = self.split(function, value)
        if base and (not count or base == to):
            if base != to:
                self.join(base, to)
            return
        base, count, more = self.sum(function, value)
        if base and not self.is_place(count):
            if base != to:
                self.derived.append((to, base, count))
            return
        parts = [term for term in terms(value) if term[0] != "c"]
        if len(parts) == 1 and (kind := self.cell_kind(parts[0])):
            for one in self.past(kind, count):
                self.vote(to, one, FIXED)
            return
        if value[0] == "c" and value[1] == 32 and value[2]:
            for kind in self.at(value[2]):
                self.vote(to, kind, FIXED)
        elif (base or more) and value[1] == 32 and self.is_place(count):
            kind = self.link_at(value, count)
            if kind:
                self.vote(to, kind, CELL)

    def link_at(self, value, count):
        """The pointer there is at an address in a table of them, which is what has it is to"""
        record, place = self.memory.memory_at(count & 0xFFFFFFFF)
        rest = [term for term in terms(value) if term[0] != "c"]
        self.memory.over = whole_or_not
        try:
            path = self.memory.descend(record, place, rest, lambda kind, inner, left: kind[0] != "struct" and not inner)
        except Lost:
            return None
        finally:
            self.memory.over = over
        return Kind(path.type, record.constant) if path.type[0] == "ptr" and not path.rest and type(path.steps[-1]) is not str else None

    def at(self, address):
        """What there is at a fixed address, from the outside in"""
        try:
            record, place = self.memory.memory_at(address)
            found = []

            def stop(kind, inner, rest):
                if not inner:
                    found.append(Kind(kind, record.constant))
                return False
            self.memory.descend(record, place, [], stop)
        except Lost:
            pass
        return found if "found" in locals() else []

    def look(self, function):
        for statement in statements(function.body):
            for value in values(statement) + ([statement.place] if type(statement) is tree.Set else []):
                for part in v.walk(value):
                    if part[0] == "leaf" and part[3][0] in ("field", "element"):
                        self.used(function, part)
            if type(statement) is tree.Set:
                place = statement.place
                if place[3][0] in ("local", "deref"):
                    self.gives(function, node_of(function, place), statement.value)
                else:
                    kind = self.cell_kind(place)
                    if kind:
                        value = statement.value
                        base, count = self.split(function, value[2] if value[0] == "trunc" else value)
                        if base and not count:
                            self.vote(base, kind, CELL)
            if type(statement) is tree.Return and statement.value is not None:
                self.gives(function, (function.name, "return"), statement.value)
        for part in calls_of(self.program, function):
            called = self.program.functions[part[3][1]]
            for (kind, param), kid in zip(called.params, part[4]):
                if kind.stars:
                    self.join((called.name, "*" + param), (function.name, kid[3][1] if kid[3][0] == "ref" else "*" + kid[3][1]))
                else:
                    self.gives(function, (called.name, param), kid)

    def used(self, function, part):
        address, key = part[4][0], part[3]
        base, count, more = self.sum(function, address)
        if base is None or self.is_place(count):
            return
        symbol = self.symbols.names.get(key[1])
        if key[0] == "field":
            seen = self.memory.seen.get(symbol.struct)
            if seen and not more:
                size = self.memory.size(("struct", seen))
                self.vote(base, Kind(("struct", seen), symbol.constant, -count % size), RECORD)
        else:
            bits = part[1]
            self.vote(base, Kind(("int", bits, part[2]), bool(symbol and symbol.constant)), ELEMENT)

    def settle(self):
        votes = collections.defaultdict(collections.Counter)
        for one, mine in self.votes.items():
            votes[self.root(one)].update(mine)
        for one, kind in self.told.items():
            votes[self.root(one)][kind] += HINT
        kinds = {}
        for one, mine in votes.items():
            best = max(mine.items(), key=lambda pair: pair[1])[0]       # (of two as many, the first: from the outside in)
            if best is not None:
                kinds[one] = best
        found = {}
        for one in set(self.above) | set(self.votes) | set(self.told):
            kind = kinds.get(self.root(one))
            if kind and self.wide(one):
                found[one] = kind
        return found

    def wide(self, one):
        function = self.program.functions[one[0]]
        if one[1] == "return":
            return function.type.name in ("uint32_t", "uint16_t", "int32_t", "int16_t")
        return function.locals.get(one[1], (0, 0))[0] >= 16


# ======== every read and write by address, by its cell ========

def address_of(symbols, leaf):
    """(the address a leaf of the memory is at, how many bytes), or None if it is of none"""
    key, kids = leaf[3], leaf[4]
    kind, bits = key[0], leaf[1]
    symbol = symbols.names.get(key[1]) if len(key) > 1 else None
    if kind == "global":
        return (v.number(symbol.address, 32), bits // 8) if symbol.address is not None else None
    if kind in ("array", "table"):
        step = symbol.step or symbol.bits // 8
        return v.make("add", v.make("mul", kids[0], v.number(step, 32)), v.number(symbol.address, 32)), bits // 8
    if kind == "field":
        return v.make("add", kids[0], v.number(symbols.structs[symbol.struct].fields[key[2]].offset, 32)), bits // 8
    if kind == "element":
        return kids[0], bits // 8
    if kind == "inside":
        return v.make("add", kids[0], v.number(symbols.addresses[key[2] + "_ADDRESS"], 32)), bits // 8
    if kind == "part":
        inner = kids[0]
        while inner[0] != "leaf":
            inner = inner[2]
        found = address_of(symbols, inner)
        return found and (v.make("add", found[0], v.number(found[1] - key[2] - bits // 8, 32)), bits // 8)
    return None


def cell_type(memory, symbols, leaf):
    """The type of the cell a leaf reads whole, when it is of a record's or a memory's"""
    found = address_of(symbols, leaf)
    if found is None:
        return None
    record, place, rest = None, 0, []
    if leaf[3][0] == "field":
        name = symbols.names[leaf[3][1]].struct
        if name in memory.seen:
            field = symbols.structs[name].fields[leaf[3][2]]
            record, place = memory.records[memory.seen[name]], field.offset
            memory.view = name, leaf[3][2]
    if record is None:
        count = 0
        for term in terms(found[0]):
            if term[0] == "c":
                count += signed(term[2])
            else:
                rest.append(term)
        record, place = memory.memory_at(count & 0xFFFFFFFF)
    memory.over = whole_or_not
    try:
        path = memory.descend(record, place, rest, lambda kind, inner, _: kind[0] != "struct")
    except Lost:
        return None
    finally:
        memory.over, memory.view = over, ()
    return path.type if not path.inner and not path.rest and memory.size(path.type) == found[1] else None


# ======== the program with no addresses ========

def pointer_type(kind):
    return ("ptr", kind.type, kind.constant, "*")


class Places:
    """Changes every read and write by address of the program's into one of a cell, by its name. A cell is ("leaf", bits, signed, ("cell", root, steps, type), kids): 'root' is a
    memory's name, "" for the data, or "*" for what the first kid, a pointer, is to; a step is a cell's name, or None for an
    index, the next kid"""

    def __init__(self, program, memory):
        self.apart = {cell.name for one in memory.memories.values() for cell, _ in one.over}     # (variables of their own)
        self.program, self.memory, self.symbols = program, memory, program.symbols
        self.problems, self.assumed, self.count = [], [], 0
        self.whole_parts, self.kept_parts = {}, []      # (by which statement: those are kept, for no other to have its number)
        self.code = {number & 0xFFFFFFFF: name for name, number in program.symbols.code.items()}
        self.pointed = {}                   # (the functions the program has pointers to: by address, their names)
        for function in program.functions.values():
            self.each(function, lambda value: v.replace(value, self.number))
            own_names(function, 32)
            own_names(function, 16)
        self.types = Types(program, memory).found
        for function in program.functions.values():
            self.together(function)
            self.look_at(function)
            function.body = self.rewritten(function.body)
        self.constants()

    def look_at(self, function):
        self.function, self.memory.function = function, function.name

    def each(self, function, change):
        for statement in statements(function.body):
            change_values(statement, change)

    def number(self, part):
        if part[0] == "leaf" and part[3][0] == "number" and part[3][1].endswith("_ADDRESS"):
            return "c", 32, self.symbols.addresses[part[3][1]] & 0xFFFFFFFF
        return None

    def together(self, function):
        """The variables that were one and are of the same type, one again; the others, a name each"""
        names, taken = {}, {}
        for name in list(function.locals):
            # (of a link's place and the link that is read there, the link has the name)
            first, web, _ = name.partition(" web ")
            place, link = (self.types.get((function.name, one)) for one in (first, name))
            if web and place and link and place.type[0] == "ptr" and place.type[1] == link.type and first in function.locals and \
                    not any(first == param for _, param in function.params):
                new = first + "_place"
                if new not in function.locals:
                    self.renamed(function, {first: new})
                    self.renamed(function, {name: first})
        for name in list(function.locals):
            first, web, _ = name.partition(" web ")
            if name.startswith("*") or function.locals[name][0] < 16:
                continue
            key = first, self.types.get((function.name, name))
            if web and key not in taken:
                new, count = first, 1
                if key[1] and key[1].type[0] == "struct" and new in function.locals:
                    new = first = key[1].type[1]
                while new in function.locals:
                    count += 1
                    new = f"{first}_{count}"
                function.locals[new] = function.locals[name]
                taken[key] = new
                if key[1]:
                    self.types[function.name, new] = key[1]
            taken.setdefault(key, name)
            if taken[key] != name:
                names[name] = taken[key]
        if names:
            self.each(function, lambda value: rename_local(value, names))
            for statement in statements(function.body):
                if type(statement) is tree.Set and statement.place[3][0] == "local" and statement.place[3][1] in names:
                    statement.place = statement.place[:3] + (("local", names[statement.place[3][1]]),) + statement.place[4:]
            for name in names:
                del function.locals[name]

    def renamed(self, function, names):
        """Changes the names of some variables, with what is known of each"""
        self.each(function, lambda value: rename_local(value, names))
        for statement in statements(function.body):
            if type(statement) is tree.Set and statement.place[3][0] == "local" and statement.place[3][1] in names:
                statement.place = statement.place[:3] + (("local", names[statement.place[3][1]]),) + statement.place[4:]
        for old, new in names.items():
            function.locals[new] = function.locals.pop(old)
            self.types.pop((function.name, new), None)
            if (function.name, old) in self.types:
                self.types[function.name, new] = self.types.pop((function.name, old))

    def problem(self, what):
        self.problems.append((self.function.name, str(what)))

    def two(self, kind, apart):
        """The two variables of a type whose addresses are the same but for the bits 'apart', to take turns"""
        found = []
        for memory in self.memory.memories.values():
            cells = {memory.base + cell.place: cell for cell in memory.cells if cell.type == kind}
            found += [((memory.name, cell.name, cell.count), (memory.name, cells[place ^ apart].name, cells[place ^ apart].count))
                      for place, cell in cells.items() if place < place ^ apart and place ^ apart in cells]
        return found[0] if len(found) == 1 else None

    def grain(self, kind):
        """How many bits all the numbers of a type have, when they are the same"""
        if kind[0] == "int":
            return kind[1]
        if kind[0] == "struct":
            found = {self.grain(cell.type) for cell in self.memory.records[kind[1]].cells}
            return found.pop() if len(found) == 1 else None
        return kind

    def routine(self, function, address, kind):
        """A function by its address, as a pointer to one of a type"""
        name = self.code.get(address)
        if name not in self.program.functions:
            raise Lost(f"no function at {address:X}")
        self.pointed[address] = name
        wanted = [" ".join(param.split()[:-1]) + "*" * param.count("*") for param in self.memory.routines[kind[1]].split(",")]
        told = self.program.functions[name]
        given = [self.program.typed.param(told, *param) for param in told.params] if self.program.typed else []
        same = [f"{one.name}{'*' * one.stars}" for one in given] == [one.replace(" *", "*") for one in wanted if one != "void" and one]
        return tree.Name(name) if same else tree.Cast(tree.Type(kind[1], 0), tree.Name(name))

    def through(self, statement):
        """The call of the function a pointer is to, from the switch that has a call for each one there is; or None"""
        base = self.kind_of(statement.value)
        if base is None or not is_code(base.type):
            return None
        found, ends = None, set()
        for cases, body in statement.cases:
            names = [case[3][1].removesuffix("_ADDRESS") for case in cases if case is not None and case[3][0] == "number"]
            if len(names) != 1 or len(cases) != 1 or not body or type(body[0]) is not tree.Do or body[0].value[3] != ("call", names[0]):
                return None
            left = body[1:]
            if len(left) > 1 or left and type(left[0]) not in (tree.Break, tree.Return):
                return None
            ends.add(type(left[0]) if left else tree.Break)
            if found is None:
                found = body[0].value[4]
            if len(found) != len(body[0].value[4]):
                return None
            self.pointed[self.symbols.addresses[names[0] + "_ADDRESS"] & 0xFFFFFFFF] = names[0]
        if len(ends) != 1:
            return None
        call = tree.Do(v.leaf(32, False, ("through", base.type[1]), statement.value, *found))
        return [call] if ends == {tree.Break} else [call, tree.Return(None)]

    def constants(self):
        """What may have an address of the program's data is to what is not written"""
        given = []
        for function in self.program.functions.values():
            for statement in statements(function.body):
                if type(statement) is tree.Set and statement.place[3][0] in ("local", "deref"):
                    given.append((function, node_of(function, statement.place), statement.value))
                if type(statement) is tree.Return and statement.value is not None:
                    given.append((function, (function.name, "return"), statement.value))
            for part in calls_of(self.program, function):
                called = self.program.functions[part[3][1]]
                for (kind, param), kid in zip(called.params, part[4]):
                    if kind.stars:
                        one = function.name, kid[3][1] if kid[3][0] == "ref" else "*" + kid[3][1]
                        given.append((function, one, ("both", (called.name, "*" + param))))
                        given.append((function, (called.name, "*" + param), ("both", one)))
                    else:
                        given.append((function, (called.name, param), kid))
        changed = True
        while changed:
            changed = False
            for function, one, value in given:
                kind = self.types.get(one)
                if kind and not kind.constant and self.of_data(function, value, kind):
                    self.types[one] = Kind(kind.type, True, kind.bias)
                    changed = True

    def of_data(self, function, value, kind):
        if value[0] == "both":
            return self.types.get(value[1]) and self.types[value[1]].constant
        if value[0] == "select":
            return self.of_data(function, value[3], kind) or self.of_data(function, value[4], kind)
        self.look_at(function)
        try:
            base, count, rest = self.flat(value)
            if base:
                return self.kind_of(base).constant
            if not count and not rest:
                return False
            view = kind.type[1] if kind.type[0] == "struct" else None
            return self.path(base, count - kind.bias, rest, view, lambda *_: True)[1] == ""
        except (Lost, Unsaid):
            return False

    # ---- statements ----

    def pointer_parts(self, body):
        """A pointer that is written a part at a time, the high one first, written whole"""
        out, at = [], 0
        while at < len(body):
            first, count = self.part_of(body[at]), 1
            if first and first[1] + first[2] == first[0][1]:
                leaf, low, bits = first
                value = body[at].value
                while low and at + count < len(body) and (more := self.part_of(body[at + count])) and more[0] == leaf and more[1] + more[2] == low:
                    value, low, count = self.put(value, body[at + count].value), more[1], count + 1
                if not low and count > 1:
                    out.append(tree.Set("=", body[at].place, value))
                    self.whole_parts[id(out[-1])] = leaf
                    at += count
                    continue
            out.append(body[at])
            at += 1
        return out

    def part_of(self, statement):
        """(the cell, from which of its bits, how many) a statement writes no more than a part of, of a pointer; or None"""
        if type(statement) is not tree.Set or (found := self.address(statement.place)) is None:
            return None
        try:
            (piece,) = self.pieces(*found)
        except (Lost, Unsaid, ValueError):
            return None
        return piece if piece[0][3][3][0] == "ptr" and piece[2] < piece[0][1] else None

    def whole_again(self, value):
        """The pointer whose parts are put together again, or the value"""
        def parts(one, up):
            if one[0] in ("or", "add"):
                return parts(one[2], up) + parts(one[3], up)
            if one[0] == "shl":
                return parts(one[2], up + one[3])
            if one[0] == "zext":
                return parts(one[2], up)
            return [(one, up)]
        if value[0] not in ("or", "add"):
            return value
        found = parts(value, 0)
        for one, _ in found:
            for leaf in v.walk(one):
                if leaf[0] == "leaf" and leaf[3][0] == "cell" and leaf[3][3][0] == "ptr" and leaf[1] == value[1] and \
                        sum(part[1] for part, _ in found) == leaf[1] and all(part == v.cut(leaf, up, part[1]) for part, up in found):
                    return leaf
        return value

    def rewritten(self, body):
        out = []
        for statement in self.pointer_parts(body):
            kind = type(statement)
            if id(statement) in self.whole_parts:
                out.append(tree.Set("=", self.whole_parts[id(statement)], self.read(statement.value)))
                self.kept_parts.append(statement)
                continue
            if kind is tree.Set:
                out += self.assigned(statement)
                continue
            if kind is tree.If:
                statement.test, statement.yes = self.read(statement.test), self.rewritten(statement.yes)
                statement.no = None if statement.no is None else self.rewritten(statement.no)
            elif kind in (tree.While, tree.DoWhile):
                statement.test, statement.body = self.read(statement.test), self.rewritten(statement.body)
            elif kind in (tree.Forever, tree.Block):
                statement.body = self.rewritten(statement.body)
            elif kind is tree.For:
                (statement.start,), statement.test = self.assigned(statement.start), self.read(statement.test)
                (statement.step,), statement.body = self.assigned(statement.step), self.rewritten(statement.body)
            elif kind is tree.Switch:
                statement.value = self.read(statement.value)
                call = self.through(statement)
                if call:
                    out += self.rewritten(call)
                    continue
                statement.cases = [(cases, self.rewritten(inner)) for cases, inner in statement.cases]
            elif kind in (tree.Return, tree.Do) and statement.value is not None:
                statement.value = self.read(statement.value)
            out.append(statement)
        return out

    def assigned(self, statement):
        place, value = statement.place, self.read(statement.value)
        found = self.address(place)
        if found is None:
            return [tree.Set("=", self.with_cells(place), value)]
        try:
            pieces = self.pieces(*found)
        except (Lost, Unsaid) as lost:
            self.problem(f"writes {place[3]}: {lost}")
            return [statement]
        if len(pieces) == 1 and pieces[0][2] == pieces[0][0][1]:
            return [tree.Set("=", pieces[0][0], value)]
        if len(pieces) == 1 and pieces[0][1:] == (0, 16) and self.kind_of(pieces[0][0]) and value[0] == "trunc" and value[2][1] == 32:
            return [tree.Set("=", pieces[0][0], value[2])]
        out, low = [], place[1]
        if len(pieces) > 1 and not self.twice(value, pieces):
            name = self.new_local("value", place[1])
            out.append(tree.Set("=", v.leaf(place[1], False, ("local", name)), value))
            value = v.leaf(place[1], False, ("local", name))
        for leaf, at, bits in pieces:
            low -= bits
            part = v.cut(value, low, bits)
            if bits != leaf[1]:
                part = self.within(leaf, at, bits, part)
            out.append(tree.Set("=", leaf, part))
        return out

    @staticmethod
    def within(leaf, at, bits, part):
        """The whole of a cell some bits of which get 'part'"""
        width, whole = leaf[1], v.full(bits) << at
        if part[0] in ("or", "xor", "and") and part[3][0] == "c" and part[2] == v.cut(leaf, at, bits):
            count = part[3][2] << at
            return v.make(part[0], leaf, v.number(count | ~whole if part[0] == "and" else count, width))
        kept = v.make("and", leaf, v.number(~whole, width))
        return v.make("or", kept, v.shift("shl", v.zext(part, width), at))

    def twice(self, value, pieces):
        """Whether a value can be said again for each part that is written, the ones before it already changed"""
        if not v.pure(value) or sum(1 for part in v.walk(value) if part[0] == "leaf" and part[3][0] != "local") > len(pieces):
            return False
        written = {leaf[3][2][-1] if leaf[3][2][-1] else leaf[3][2][-2:] for leaf, _, _ in pieces}
        for index, (leaf, _, _) in enumerate(pieces):
            for part in v.walk(value):
                if part[0] == "leaf" and part[3][0] == "cell" and part[3][2] and part[3][2][-1] == leaf[3][2][-1] and \
                        part[3][3] == leaf[3][3] and index + 1 < len(pieces) and part[4] == leaf[4]:
                    return False
        return bool(written)

    def new_local(self, name, bits):
        count, found = 1, name
        while found in self.function.locals:
            count += 1
            found = f"{name}_{count}"
        self.function.locals[found] = (bits, False)
        return found

    # ---- values ----

    def read(self, value):
        """'value' with every read by address in it said by its cell"""
        if value[0] == "c":
            return value
        if value[0] != "leaf":
            kids = v.kids_of(value)
            changed = [self.read(kid) for kid in kids]
            return self.whole_again(v.simple(v.with_kids(value, changed))) if any(a is not b for a, b in zip(changed, kids)) else value
        found = self.address(value)
        if found is None:
            return self.with_cells(value)
        try:
            made = None
            for leaf, at, bits in self.pieces(*found):
                part = leaf if bits == leaf[1] else v.cut(leaf, at, bits)
                made = part if made is None else self.put(made, part)
            return made
        except (Lost, Unsaid) as lost:
            self.problem(f"reads {value[3]}: {lost}")
        return self.with_cells(value)

    def address(self, leaf):
        """(the address a leaf of the memory is at, how many bytes, the record and the field it was seen as), or None if it is
        of none"""
        view = None
        if leaf[3][0] == "read" and leaf[3][1].startswith("mem_read"):
            found = leaf[4][0], leaf[1] // 8
        else:
            found = address_of(self.symbols, leaf)
            if leaf[3][0] == "field":
                view = self.symbols.names[leaf[3][1]].struct, leaf[3][2]
        return found and (self.read(found[0]), found[1], view)

    @staticmethod
    def put(high, low):
        bits = high[1] + low[1]
        if high[1] == low[1] == 16:
            return v.join(high, low)
        return v.make("or", v.shift("shl", v.zext(high, bits), low[1]), v.zext(low, bits))

    def with_cells(self, leaf):
        return v.with_kids(leaf, [self.read(kid) for kid in leaf[4]]) if leaf[4] else leaf

    # ---- addresses ----

    def kind_of(self, leaf):
        """The Kind of the address a leaf has, or None"""
        if leaf[0] != "leaf":
            return None
        key = leaf[3]
        if key[0] in ("local", "deref"):
            return self.types.get((self.function.name, ("*" if key[0] == "deref" else "") + key[1]))
        if key[0] == "call":
            return self.types.get((key[1], "return"))
        if key[0] == "cell" and key[3][0] == "ptr":
            return Kind(key[3][1], key[3][2], 0, key[3][3])
        return None

    def flat(self, value):
        """(the pointer an address starts from or None, the number that is added, the other terms)"""
        kind, bits = value[0], value[1]
        if kind == "c":
            number = value[2]
            return None, number - (1 << bits) if number >> (bits - 1) else number, []
        if self.kind_of(value):
            return value, 0, []
        if kind == "add":
            one, a, rest = self.flat(value[2])
            other, b, more = self.flat(value[3])
            if one and other:
                # (how far something is from the cell that says it)
                for near, far, left in ((one, other, b), (other, one, a)):
                    if far[3][0] == "cell" and far[3][3][0] == "ptr" and far[3][3][3] == "~" and far[4][0] == near \
                            and far[3][2][0] is None and len(far[4]) == 2 and far[4][1][0] == "c" and not rest + more:
                        return far, a + b - self.place_in(self.kind_of(near), far), []
                raise Unsaid("a sum of two addresses")
            base, count = one or other, a + b
            if base and base[3][0] == "cell" and base[3][3][0] == "ptr" and base[3][3][3][1:]:
                return base, count - int(base[3][3][3][1:], 16), rest + more
            if base and base[3][0] == "cell" and base[3][1] == "" and base[3][3][3:] == ("-",) and count:
                # (the original keeps how far it is from the start of the table)
                (table,) = [cell for cell in self.memory.data.cells if cell.name == base[3][2][0]]
                if count >= table.place:
                    count -= table.place
            return base, count, rest + more
        if kind == "sub":
            one, a, rest = self.flat(value[2])
            other, b, more = self.flat(value[3])
            if other:
                raise Unsaid("less an address")
            return one, a - b, rest + [v.make("neg", term) for term in more]
        if kind == "sext" and value[2][1] == 16:
            found = self.flat(value[2])
            if found[0] or not found[2]:
                return found
        if kind == "or" and value[3] in (("c", 32, 0xC0000), ("c", 32, 0xFFFF0000)) and value[2][0] == "zext" and value[2][2][1] == 16:
            found = self.flat(value[2][2])
            if found[0] or value[3][2] == 0xC0000:
                return found if found[0] else (None, 0xC0000, [value[2]])
        if kind == "trunc" and bits == 16 and value[2][1] == 32:
            found = self.flat(value[2])
            if found[0]:
                return found
        link = linked(value)
        if link:
            found = self.flat(link)
            if found[0]:
                return found
        return None, 0, [value]

    def place_in(self, kind, cell):
        """How many bytes past what a pointer is to a cell of it is"""
        steps, at, type_ = cell[3][2], signed(cell[4][1][2]) * self.memory.size(kind.type) - kind.bias, kind.type
        for step in steps[1:]:
            if step is None:
                raise Unsaid("a distance in an array")
            (found,) = [one for one in self.memory.records[type_[1]].cells if one.name == step]
            at, type_ = at + found.place, found.type
        return at

    def pieces(self, address, size, view):
        """The cells a read or a write by address is of: [(the cell's leaf, from which of its bits, how many)]"""
        base, count, rest = self.flat(address)
        found, self.memory.view = [], view or ()
        try:
            while size:
                cell, inner = self.cell(base, count, rest, view and self.memory.seen.get(view[0]), size)
                width = cell[1] // 8
                taken = min(width - inner, size)
                found.append((cell, 8 * (width - inner - taken), 8 * taken))
                size, count = size - taken, count + taken
        finally:
            self.memory.view = ()
        self.count += 1
        return found

    def cell(self, base, count, rest, view, size):
        """(the leaf of the cell an address falls in, how many bytes into it)"""
        def stop(kind, inner, left):
            return kind[0] != "struct" and not left
        path, root, kids = self.path(base, count, rest, view, stop, size)
        steps, values = self.steps(path)
        kind = path.type
        signed = kind[0] == "int" and kind[2]
        return ("leaf", self.memory.size(kind) * 8, signed, ("cell", root, steps, kind), tuple(kids + values)), path.inner

    def path(self, base, count, rest, view, stop, size=None):
        """(the path from an address to what 'stop' looks for, its root, the pointer it starts from)"""
        # (what nothing here shows to be a whole number of elements is an index of the innermost array it can be)
        for way in (over, self.forced_inside, self.forced):
            self.memory.over, self.memory.wanted = way, size
            try:
                if base is None:
                    left = rest
                    try:
                        record, place = self.memory.memory_at(count & 0xFFFFFFFF)
                        if record is self.memory.data:
                            self.memory.cell_at(record, place, bool(rest))
                    except Lost:
                        record, place, left = self.numbered(count, rest, view)
                    path = self.memory.descend(record, place, left, stop)
                    return path, "" if record is self.memory.data else record.name, []
                kind = self.kind_of(base)
                to = kind.type
                if view and to[0] in ("struct", "ptr") and to != ("struct", view) and way == over:
                    try:
                        path = self.memory.index([], to, kind.bias + count, rest, stop)
                        if to[0] == "struct" and self.memory.begins(to[1], view) or \
                                not path.inner and (size is None or self.memory.size(path.type) == size):
                            return path, "*", [base]
                    except Lost:
                        pass
                if view and to != ("struct", view) and view in self.memory.records and (to[0] != "struct" or self.memory.related(to[1], view)):
                    to = ("struct", view)
                path = self.memory.index([], to, kind.bias + count, rest, stop)
                if to != kind.type:
                    base = ("leaf", 32, False, ("as", ("ptr", to, kind.constant, "*")), (base,))
                return path, "*", [base]
            except Lost:
                if way == self.forced or not rest:
                    raise
            finally:
                self.memory.over, self.memory.wanted = over, None

    def numbered(self, count, rest, view):
        """A record by a number that is its whole address in the original: here, that number less the first one's"""
        found = [cell for cell in self.memory.data.cells if cell.type == ("struct", view)]
        if len(found) != 1 or len(rest) != 1:
            raise Lost(f"no memory at {count:X}")
        field = count % self.memory.size(found[0].type)
        return self.memory.data, found[0].place + field, [v.make("add", rest[0], v.number(count - field - found[0].place, 32))]

    def forced_inside(self, term, size, kind):
        return over(term, size) if kind[0] == "struct" else self.forced(term, size)

    def forced(self, term, size, _=None):
        """A term of an address as an index, though nothing here shows that it is a whole number of elements"""
        found = over(term, size)
        if found is not None or size == 1:
            return found
        self.assumed.append((self.function.name, size))
        if CHECKED is not None and self.function.name not in CHECKED:
            # (a build that stops where it is not: support.h, GAME_CHECKED)
            return v.leaf(32, True, ("call", "whole_part"), term, v.number(size, 32))
        if not size & (size - 1):
            power = size.bit_length() - 1
            return v.shift("shr" if term[0] == "zext" else "sar", term, power)
        return v.make("uquo" if term[0] == "zext" else "quo", term, v.number(size, 32))

    @staticmethod
    def steps(path):
        steps, values = [], []
        for step in path.steps:
            if type(step) is str:
                steps.append(step)
                continue
            number, whole = step
            value = None
            for term in whole:
                value = term if value is None else v.make("add", value, term)
            number = v.number(number, 32)
            values.append(number if value is None else v.make("add", value, number))
            steps.append(None)
        return tuple(steps), values


# ======== as C ========

def type_of(kind):
    """A type of the memory's map as tree's"""
    if kind[0] == "ptr" and not is_code(kind[1]):
        inner = type_of(kind[1])
        constant = "const " if kind[2] and not inner.stars and not inner.name.startswith("const ") else ""
        return tree.Type(constant + inner.name, inner.stars + 1)
    if kind[0] == "int":
        return tree.Type(c_type(kind), 0)
    if kind[0] == "ptr":
        return tree.Type(kind[1][1], 0)
    return tree.Type("struct " + WHOLE.get(kind[1], kind[1]) if kind[0] == "struct" else kind[1], 0)


class MemoryWriter(v.Writer):
    """value.Writer, with the cells and the pointers of Places"""

    def __init__(self, places, function):
        super().__init__(function.program.signatures, function.program.symbols)
        self.places, self.function = places, function
        places.look_at(function)

    def problem(self, what):
        self.places.problem(what)

    def kind_of(self, leaf):
        return self.places.kind_of(leaf)

    # ---- the places ----

    def leaf_text(self, key, kids):
        if key[0] == "cell":
            return self.path_text(key[1], key[2], list(kids))
        if key[0] == "through":
            params = self.places.memory.routines[key[1]]
            args = [self.pointer(kid, Kind(("struct", param.split()[1]))) if param.split()[0] == "struct" else self.write(kid, "m").c
                    for param, kid in zip(params.split(","), kids[1:])]
            return tree.Call(tree.show(self.leaf_text(kids[0][3], kids[0][4])), args)
        if key[0] == "as":
            return tree.Cast(type_of(key[1]), self.leaf_text(kids[0][3], kids[0][4]))
        return super().leaf_text(key, kids)

    def path_text(self, root, steps, kids):
        text = None
        if root == "*":
            base, index, steps = kids.pop(0), kids.pop(0), steps[1:]
            text = self.leaf_text(base[3], base[4])
            if index != ("c", 32, 0):
                text = tree.Index(text, self.write(index).c)
            elif steps:
                text, steps = tree.Member(text, steps[0], True), steps[1:]
            else:
                text = tree.Unary("*", text)
        elif root and steps[0] not in self.places.apart:
            text = tree.Name(root)
        for step in steps:
            if step is None:
                text = tree.Index(text, self.write(kids.pop(0)).c)
            else:
                text = tree.Name(step) if text is None else tree.Member(text, step, False)
        return text

    def address_text(self, root, steps, kids):
        """Where a path goes, as a pointer"""
        if steps[-1] is None:
            index = kids[-1]
            if root == "*" and len(steps) == 1:
                text = self.leaf_text(kids[0][3], kids[0][4])
            else:
                text = self.path_text(root, steps[:-1], kids[:-1])
            if index == ("c", 32, 0):
                return text
            if root != "*" or len(steps) > 1:
                return tree.Unary("&", tree.Index(text, self.write(index).c))
            if index[0] == "c" and index[2] >> 31:
                return tree.Binary("-", text, v.hexadecimal((1 << 32) - index[2]))
            if index[0] == "neg":
                return tree.Binary("-", text, self.write(index[2]).c)
            return tree.Binary("+", text, self.write(index).c)
        return tree.Unary("&", self.path_text(root, steps, kids))

    # ---- the pointers ----

    def pointer(self, value, kind):
        """An address as a pointer of a Kind"""
        if value[0] == "c" and not value[2]:
            return tree.Name("NULL")
        if value[0] == "select":
            return tree.Choice(self.test(value[2]), self.pointer(value[3], kind), self.pointer(value[4], kind))
        if value[0] == "xor" and value[3][0] == "c" and self.places.two(kind.type, value[3][2]):
            one, other = (tree.Unary("&", tree.Member(tree.Name(memory), name, False)) if not count else
                          tree.Member(tree.Name(memory), name, False) for memory, name, count in self.places.two(kind.type, value[3][2]))
            return tree.Choice(tree.Binary("==", self.pointer(value[2], kind), one), other, one)
        try:
            base, count, rest = self.places.flat(value)
            if value[1] == 16 and base is None:
                count = 0xC0000 + (count & 0xFFFF) if kind.kept == "@" else count
                count += int(kind.kept[1:] or "0", 16)
            count -= kind.bias
            if is_code(kind.type):
                if base and not count and not rest:
                    return self.leaf_text(base[3], base[4])
                return self.places.routine(self.function, count & 0xFFFFFFFF, kind.type)
            if base and not count + self.kind_of(base).bias and not rest and self.kind_of(base).type == kind.type:
                return self.leaf_text(base[3], base[4])
            try:
                view = kind.type[1] if kind.type[0] == "struct" and base is None else None
                path, root, kids = self.places.path(base, count, rest, view,
                                                    lambda type_, inner, left: type_ == kind.type and not inner and not left)
                cast = None
            except Lost:
                near = self.near(count, kind) if base is None and not rest else None
                if near:
                    return near
                cast = tree.Type(("const " if kind.constant else "") + type_of(kind.type).name, type_of(kind.type).stars + 1)
                known = len(self.places.assumed)
                path, root, kids = self.places.path(base, count, rest, None, lambda type_, inner, left: not inner and not left)
                if any(size > 4 for _, size in self.places.assumed[known:]) and (walked := self.walked(base, count, rest)):
                    del self.places.assumed[known:]
                    return tree.Cast(cast, walked)
                if "int" in (kind.type[0], path.type[0]) and self.places.grain(kind.type) != self.places.grain(path.type):
                    self.problem(f"{type_of(path.type).name} as {cast.name}")
            steps, values = self.places.steps(path)
            text = self.address_text(root, steps, kids + values)
            return tree.Cast(cast, text) if cast else text
        except (Lost, Unsaid) as lost:
            self.problem(f"as {kind}: {lost}")
            return tree.Cast(tree.Type(type_of(kind.type).name, 1), super().write(value).c)

    def walked(self, base, count, rest):
        """How far something is from a number that is there, said in numbers of its size: the records between them are of no
        one kind"""
        try:
            path, root, kids = self.places.path(base, count, [], None, lambda type_, inner, left: type_[0] == "int" and not inner)
        except Lost:
            return None
        size = self.places.memory.size(path.type)
        if size > 2 or path.inner:
            return None
        steps, values = self.places.steps(path)
        text = self.address_text(root, steps, kids + values)
        for term in rest:
            text = tree.Binary("+", text, self.write(self.places.forced(term, size)).c)
        return text

    def near(self, address, kind):
        """A little before the first of a table: where a loop that moves on first starts from"""
        for cell in self.places.memory.data.cells:
            size = self.places.memory.size(kind.type)
            if cell.type == kind.type and cell.count and 0 < cell.place - address <= 0x40 and not (cell.place - address) % size:
                return tree.Binary("-", tree.Name(cell.name), v.hexadecimal((cell.place - address) // size))
        return None

    def set_pointer(self, place, value, kind):
        said = self.pointer(value, kind)
        if type(said) is tree.Binary and said.op in "+-" and said.left == place:
            if said.right == tree.Num(1, "1"):
                return tree.Do(tree.Step(said.op * 2, place))
            return tree.Set(said.op + "=", place, said.right)
        return tree.Set("=", place, said)

    def argument(self, called, param, value):
        kind = self.places.types.get((called, param))
        return self.pointer(value, kind) if kind else super().argument(called, param, value)

    def based(self, value):
        """The pointer an address is counted from, or None"""
        if value[1] not in (16, 32):
            return None
        try:
            return self.places.flat(value)[0]
        except Unsaid:
            return None

    def done(self, value):
        """A call whose result nothing uses"""
        return self.leaf_text(value[3], value[4]) if self.kind_of(value) else super().done(value)

    def say(self, value, want):
        if value[0] == "sub" and value[1] == 32:
            one, other = self.based(value[2]), self.based(value[3])
            if one and other:
                kind = self.kind_of(one)
                size = self.places.memory.size(kind.type)
                apart = tree.Binary("-", self.pointer(value[2], kind), self.pointer(value[3], kind))
                return v.Said(apart if size == 1 else tree.Binary("*", apart, v.hexadecimal(size)), "s", False, -(1 << 31), v.full(31))
        if self.based(value):
            self.problem(f"an address as a number: {tree.show(self.leaf_text(*self.based(value)[3:]))}")
        return super().say(value, want)

    def comparison(self, value):
        one, other = self.based(value[2]), self.based(value[3])
        if one or other:
            kind = self.kind_of(one or other)
            op = {"eq": "==", "ne": "!=", "ult": "<", "ule": "<=", "slt": "<", "sle": "<="}[value[0]]
            return tree.Binary(op, self.pointer(value[2], kind), self.pointer(value[3], kind))
        return super().comparison(value)


class Named:
    """The program without addresses, as program.Function writes it"""

    def __init__(self, places):
        self.places, self.types = places, places.types

    def writer(self, function):
        return MemoryWriter(self.places, function)

    def param(self, function, kind, name):
        found = self.types.get((function.name, ("*" if kind.stars else "") + name))
        if not found:
            return kind
        said = type_of(pointer_type(found))
        return tree.Type(said.name, said.stars + kind.stars)

    def result(self, function):
        found = self.types.get((function.name, "return"))
        return type_of(pointer_type(found)) if found else function.type

    def local(self, function, name):
        found = self.types.get((function.name, name))
        return tree.type_text(type_of(pointer_type(found))) if found else None

    @staticmethod
    def stars(kind):
        return kind.count("*")
