"""
Name:        pointers.py
Description: which variables that have an address are pointers, and to what
Version:     0.1.0
Created:     24-12-2026
Modified:    24-12-2026
Author:      Sebastian Toyos

In the values an address stays the number it is in the program; here each variable, parameter and result that has one of a
record gets the record's type, and value.Writer says it as C does: object->x. What a variable is used for says what it
points to; one that is only handed on is what it comes from or goes to.
"""
import collections

from . import tree, value as v
from .facts import calls_of, node_of
from .program import change_values, statements, values

ADDRESS_BITS = 32


def terms(value):
    return terms(value[2]) + terms(value[3]) if value[0] == "add" else [value]


def is_variable(value):
    return value[0] == "leaf" and value[1] == ADDRESS_BITS and value[3][0] in ("local", "deref")


def parts(value):
    """An address as (the variable it starts from or None, a number of bytes, whether something else is added)"""
    base, count, rest = None, 0, False
    for term in terms(value):
        if term[0] == "c":
            count += term[2] - (1 << 32) if term[2] >> 31 else term[2]
        elif base is None and is_variable(term):
            base = term
        else:
            rest = True
    return base, count, rest


def linked(value):
    """(x, the 16 bits) of an address that is a link's in the 64 KB that x is in, or None"""
    if value[0] == "or" and value[1] == ADDRESS_BITS and value[2][0] == "and" and value[2][3] == ("c", 32, 0xFFFF0000):
        if value[3][0] == "zext" and value[3][2][1] == 16:
            return value[2][2], value[3][2]
    return None


def in_known_page(value):
    """Whether an address is a link's in a 64 KB that is said: 0xC0000 | link"""
    return value[0] == "or" and value[2][0] == "zext" and value[2][2][1] == 16 and value[3][0] == "c" and not value[3][2] & 0xFFFF


def rebase(program):
    """An address the program keeps some bytes on in its record, and always goes back from, is kept as the record's. The webs
    of a variable have their own names still. Gives how many"""
    symbols, count = program.symbols, 0
    for function in program.functions.values():
        params = {name for _, name in function.params}
        fields, barred = collections.defaultdict(collections.Counter), set()

        def look(value):
            for part in v.walk(value):
                if part[0] != "leaf":
                    continue
                if part[3][0] == "ref":
                    barred.add(part[3][1])
                if part[3][0] == "field":
                    base, offset, rest = parts(part[4][0])
                    if base is not None and base[3][0] == "local" and not rest:
                        fields[base[3][1]][offset % symbols.structs[symbols.names[part[3][1]].struct].size
                                           if offset >= 0 else offset] += 1
        for statement in statements(function.body):
            for value in values(statement) + ([statement.place] if type(statement) is tree.Set else []):
                look(value)
        moved = {}
        for name, offsets in fields.items():
            if name in params or name in barred or len(offsets) != 1:
                continue
            offset = next(iter(offsets))
            if offset:
                moved[name] = v.number(offset, 32)
        if not moved:
            continue
        count += len(moved)

        def change(part):
            if part[0] == "leaf" and part[3][0] == "local" and part[3][1] in moved:
                return v.make("sub", part, moved[part[3][1]])
            return None
        for statement in statements(function.body):
            change_values(statement, lambda value: v.replace(value, change))
            if type(statement) is tree.Set and statement.place[3][0] == "local" and statement.place[3][1] in moved:
                statement.value = v.make("add", statement.value, moved[statement.place[3][1]])
    return count


class Pointers:
    """uses: a variable -> {(type or None, bytes from it, whether something else is added): how often}; near: a variable ->
    the ones it is copied from or to. A type is (the record's macro in ram.h, "struct name" or "const struct name")"""

    def __init__(self, program):
        self.program, self.symbols = program, program.symbols
        self.uses = collections.defaultdict(collections.Counter)
        self.near = collections.defaultdict(collections.Counter)
        self.numbers = collections.defaultdict(collections.Counter)   # -> what is done with it, or gives it, that no address has
        self.above = {}
        self.macros = {}
        for name, symbol in self.symbols.names.items():
            if symbol.kind == "record":
                self.macros.setdefault(self.c_type(symbol), name)
        for function in program.functions.values():
            self.look(function)

    @staticmethod
    def c_type(symbol):
        return ("const " if symbol.constant else "") + "struct " + symbol.struct

    def size(self, kind):
        return self.symbols.structs[kind.split()[-1]].size

    def root(self, one):
        self.above.setdefault(one, one)
        while self.above[one] != one:
            self.above[one] = self.above[self.above[one]]
            one = self.above[one]
        return one

    def join(self, a, b):
        a, b = self.root(a), self.root(b)
        if a != b:
            self.above[max(a, b)] = min(a, b)

    def close(self, a, value, function):
        """What 'a' gets is 'value': a variable's, with whole records more or less, or a call's result"""
        if value[0] == "select":
            self.close(a, value[3], function)
            self.close(a, value[4], function)
            return
        base, count, rest = parts(value)
        if base is not None:
            if rest:
                return
            b = node_of(function, base)
        elif value[0] == "leaf" and value[3][0] == "call" and value[3][1] in self.program.functions:
            b = value[3][1], "return"
        else:
            return
        self.near[a][b] += 1
        self.near[b][a] += 1

    def number_uses(self, value, function, said):
        """Notes the variables 'value' works with as numbers; 'said' is what is done with the whole of it, or None"""
        kind, link = value[0], linked(value)
        if link:
            self.number_uses(link[0], function, None)
            self.number_uses(link[1], function, None)
            return
        if said and is_variable(value):
            self.numbers[node_of(function, value)][said] += 1
        if kind == "leaf":
            for kid in value[4]:
                self.number_uses(kid, function, None)
            return
        if kind in ("add", "sub", "eq", "ne", "select", "ult", "ule", "slt", "sle"):
            for kid in v.kids_of(value):
                self.number_uses(kid, function, said if kind in ("add", "sub", "select") else None)
            return
        if kind == "trunc" and value[1] == 16:
            self.number_uses(value[2], function, None)
            return
        for kid in v.kids_of(value):
            self.number_uses(kid, function, kind)

    def number_given(self, one, value):
        """Notes that what 'one' gets is no address"""
        if value[0] == "select":
            self.number_given(one, value[3])
            self.number_given(one, value[4])
        elif value[0] in ("add", "sub"):
            for term in terms(value):
                if term[0] == "neg":
                    self.numbers[one]["given neg"] += 1
        elif value[0] not in ("leaf", "c", "sext") and not linked(value) and not in_known_page(value):
            self.numbers[one]["given " + value[0]] += 1

    def look(self, function):
        for statement in statements(function.body):
            for value in values(statement):
                self.number_uses(value, function, None)
            if type(statement) is tree.Set and is_variable(statement.place):
                self.number_given(node_of(function, statement.place), statement.value)
        for part in calls_of(self.program, function):
            called = self.program.functions[part[3][1]]
            for (kind, param), kid in zip(called.params, part[4]):
                if not kind.stars and v.WIDTHS[kind.name][0] == ADDRESS_BITS:
                    self.number_given((called.name, param), kid)
        for statement in statements(function.body):
            for value in values(statement) + ([statement.place] if type(statement) is tree.Set else []):
                for part in v.walk(value):
                    if part[0] != "leaf" or part[3][0] not in ("field", "element"):
                        continue
                    base, count, rest = parts(part[4][0])
                    if base is None:
                        continue
                    kind = self.c_type(self.symbols.names[part[3][1]]) if part[3][0] == "field" else None
                    self.uses[node_of(function, base)][kind, count, rest] += 1
            if type(statement) is tree.Set and is_variable(statement.place):
                self.close(node_of(function, statement.place), statement.value, function)
            if type(statement) is tree.Return and statement.value is not None and statement.value[1] == ADDRESS_BITS:
                self.close((function.name, "return"), statement.value, function)
        for part in calls_of(self.program, function):
            called = self.program.functions[part[3][1]]
            for (kind, param), kid in zip(called.params, part[4]):
                if kind.stars:
                    # (what a pointer to a result points to is the same variable: one type)
                    self.join((called.name, "*" + param), (function.name, kid[3][1] if kid[3][0] == "ref" else "*" + kid[3][1]))
                elif v.WIDTHS[kind.name][0] == ADDRESS_BITS:
                    self.close((called.name, param), kid, function)

    def wide(self, one):
        """Whether a variable has the bits of an address"""
        function = self.program.functions[one[0]]
        if one[1] == "return":
            return function.type.name == "uint32_t"
        return function.locals.get(one[1], (0, 0))[0] == ADDRESS_BITS

    def settle(self):
        """{(function, variable): type}"""
        uses, near = collections.defaultdict(collections.Counter), collections.defaultdict(collections.Counter)
        for one, mine in self.uses.items():
            uses[self.root(one)].update(mine)
        for one, others in self.near.items():
            for other, count in others.items():
                near[self.root(one)][self.root(other)] += count
        numbers = collections.Counter()
        for one, mine in self.numbers.items():
            numbers[self.root(one)] += sum(mine.values())
        types, no = {}, {one for one, times in numbers.items() if times}
        for one, mine in uses.items():
            if one in no:  # (a number too)
                continue
            by_type = collections.Counter()
            for (kind, count, rest), times in mine.items():
                by_type[None if kind is None or rest or count % self.size(kind) else kind] += times
            kind, times = max(by_type.items(), key=lambda pair: (pair[1], str(pair[0])))
            if kind is None:
                no.add(one)
            else:
                types[one] = kind
        # what is only handed on is what it is handed to, or comes from
        changed = True
        while changed:
            changed = False
            for one in sorted(near):
                if one in types or one in no:
                    continue
                votes = collections.Counter()
                for other, count in near[one].items():
                    if other in types:
                        votes[types[other]] += count
                if votes:
                    types[one] = max(votes.items(), key=lambda pair: (pair[1], pair[0]))[0]
                    changed = True
        found = {}
        for one in sorted(set(self.above) | set(types)):
            kind = types.get(self.root(one))
            if kind and self.wide(one):
                found[one] = kind
        return found


class PointerWriter(v.Writer):
    """value.Writer, with pointers: 'types' has what settle() gives. Where the program needs the number, ADDRESS(object) is a
    pointer's address and LINK(object) the 16 bits of it the program keeps in its records; AFTER(object, 1) is the record
    after it"""

    def __init__(self, functions, symbols, pointers, types, function):
        super().__init__(functions, symbols)
        self.pointers, self.types, self.function = pointers, types, function

    def kind_of(self, value):
        """The type of a variable or of a call's result, if it is a pointer to a record"""
        if value[0] != "leaf":
            return None
        key = value[3]
        if key[0] in ("local", "deref"):
            return self.types.get((self.function, ("*" if key[0] == "deref" else "") + key[1]))
        if key[0] == "call":
            return self.types.get((key[1], "return"))
        return None

    def place_text(self, leaf):
        """A leaf as it is written to, or as the pointer it is"""
        return super().leaf_text(leaf[3], leaf[4]) if self.kind_of(leaf) else self.leaf_text(leaf[3], leaf[4])

    def pointer(self, value, kind):
        """An address as a pointer of a type"""
        if self.kind_of(value) == kind:
            return self.place_text(value)
        if value[0] == "select":
            return tree.Choice(self.test(value[2]), self.pointer(value[3], kind), self.pointer(value[4], kind))
        link = linked(value)
        if link:
            return tree.Call(self.pointers.macros[kind], [tree.Call("LINKED", [self.write(link[0]).c, self.write(link[1], "z").c])])
        if value[0] == "add":
            all_terms = terms(value)
            count = sum(term[2] - (1 << 32) if term[2] >> 31 else term[2] for term in all_terms if term[0] == "c")
            others = [term for term in all_terms if term[0] != "c"]
            size = self.pointers.size(kind)
            if len(others) == 1 and self.kind_of(others[0]) == kind and count % size == 0:
                return tree.Call("AFTER", [self.place_text(others[0]), v.hexadecimal(count // size)])
        return tree.Call(self.pointers.macros[kind], [self.write(value).c])

    def set_pointer(self, place, value, kind):
        return tree.Set("=", place, self.pointer(value, kind))

    def leaf_text(self, key, kids):
        if key[0] == "field":
            symbol = self.symbols.names[key[1]]
            return tree.Member(self.pointer(kids[0], self.pointers.c_type(symbol)), key[2], True)
        text = super().leaf_text(key, kids)
        return tree.Call("ADDRESS", [text]) if self.kind_of(("leaf", 32, False, key, kids)) else text

    def argument(self, called, param, value):
        kind = self.types.get((called, param))
        return self.pointer(value, kind) if kind else self.write(value, "m").c

    def say(self, value, want):
        if value[0] == "trunc" and value[1] == 16 and self.kind_of(value[2]):
            return v.Said(tree.Call("LINK", [self.place_text(value[2])]), "z", False, 0, 0xFFFF)
        return super().say(value, want)

    def comparison(self, value):
        if value[0] in ("eq", "ne") and value[2][1] == ADDRESS_BITS:
            kind = self.based(value[2]) or self.based(value[3])
            if kind and "c" not in (value[2][0], value[3][0]):
                return tree.Binary("==" if value[0] == "eq" else "!=", self.pointer(value[2], kind), self.pointer(value[3], kind))
        return super().comparison(value)

    def based(self, value):
        """The type of the pointer an address is some records from"""
        kinds = [self.kind_of(term) for term in terms(value) if term[0] != "c"]
        return kinds[0] if len(kinds) == 1 else None


class Typed:
    """The program's pointers, as program.Function writes them"""

    def __init__(self, program):
        self.pointers = Pointers(program)
        self.types = self.pointers.settle()

    def writer(self, function):
        return PointerWriter(function.program.signatures, function.program.symbols, self.pointers, self.types, function.name)

    def param(self, function, kind, name):
        found = self.types.get((function.name, ("*" if kind.stars else "") + name))
        return tree.Type(found, 1 + kind.stars) if found else kind

    def result(self, function):
        found = self.types.get((function.name, "return"))
        return tree.Type(found, 1) if found else function.type

    def local(self, function, name):
        return self.types.get((function.name, name))

    @staticmethod
    def stars(_):
        return 1
