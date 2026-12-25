"""
Name:        cursors.py
Description: the places of an array or a table, as an index into it
Version:     0.1.0
Created:     24-12-2026
Modified:    24-12-2026
Author:      Sebastian Toyos

The program goes through a list with the address of its next entry, or reads it at its address and some bytes. Here a
variable that only ever has places of one array is a number of elements: list(place), place++. One that has places of
several tables of the program's data, all of the same elements, is a pointer to them: *frames, frames[1].

An odd address stops the 68000: a number of bytes the program adds to the address of words is taken as even.
"""
import collections

from . import tree, value as v
from .facts import node_of
from .program import change_values, statements, values

NUMBER, NAMED = "number", "_ADDRESS"
FAR = 0x2000


def terms(value):
    return terms(value[2]) + terms(value[3]) if value[0] == "add" else [value]


def is_variable(value):
    return value[0] == "leaf" and value[1] == 32 and value[3][0] in ("local", "deref")


def signed(number):
    return number - (1 << 32) if number >> 31 else number


def share(value, size):
    """A number of bytes as a number of elements, and whether it is sure to be a whole one; None where it cannot be said"""
    if size == 1:
        return value, True
    kind = value[0]
    if kind == "c":
        number = signed(value[2])
        return (v.number(number // size, 32), True) if number % size == 0 else None
    if kind == "mul" and value[3][0] == "c" and value[3][2] % size == 0:
        return v.make("mul", value[2], v.number(value[3][2] // size, 32)), True
    if kind == "shl" and 1 << value[3] >= size:
        return v.shift("shl", value[2], value[3] - size.bit_length() + 1), True
    if kind == "neg":
        inner = share(value[2], size)
        return (v.make("neg", inner[0]), inner[1]) if inner else None
    if kind == "zext" and value[2][0] in ("mul", "shl"):
        # (as wide as it is, where it cannot go round)
        inner = value[2]
        top = v.bits_set(inner[2])
        times = inner[3][2] if kind == "mul" or inner[3][0:1] == "c" else None
        if times and times % size == 0 and top * times <= v.full(inner[1]):
            return share(v.make("mul", v.zext(inner[2], 32), v.number(times, 32)), size)
    if kind in ("zext", "sext"):
        return v.make("uquo" if kind == "zext" else "quo", value, v.number(size, 32)), False
    return None


def places(rest, size):
    """The sum of some numbers of bytes as one of elements, or None"""
    total, sure = v.number(0, 32), True
    for term in rest:
        found = share(term, size)
        if found is None or not (sure or found[1]):
            return None
        total, sure = v.make("add", total, found[0]), sure and found[1]
    return total


class Cursors:
    def __init__(self, program, lists=None, before=()):
        """'lists': what ram.h has as one variable, the first of a list -> the list's name; 'before': the tables the program
        reads from before their first element, where the RAM is"""
        self.program, self.symbols, self.lists, self.before = program, program.symbols, lists or {}, before
        self.by_address = {}
        for name, symbol in self.symbols.names.items():
            if symbol.kind in ("array", "table") and symbol.address is not None:
                self.by_address.setdefault(symbol.address & 0xFFFFFFFF, name)
        self.made = {}                          # the lists ram.h had only the first of -> their name

    # ---- what an address is made of ----

    def split(self, value):
        """An address: (the variable it starts from or None, the name or None, the rest)"""
        base = name = None
        rest = []
        for term in terms(value):
            if base is None and is_variable(term):
                base = term
            elif name is None and term[0] == "leaf" and term[3][0] == NUMBER and term[3][1].endswith(NAMED):
                name = term[3][1][:-len(NAMED)]
            else:
                rest.append(term)
        if base is None and name is None:
            for index, term in enumerate(rest):
                if term[0] == "c":
                    near = self.near(term[2])
                    if near:
                        return None, near[0], rest[:index] + ([v.number(near[1], 32)] if near[1] else []) + rest[index + 1:]
        return base, name, rest

    def near(self, number):
        if number in self.by_address:
            return self.by_address[number], 0
        return None

    # ---- the classes ----

    def root(self, one):
        self.above.setdefault(one, one)
        while self.above[one] != one:
            self.above[one] = one = self.above[self.above[one]]
        return one

    def join(self, a, b):
        a, b = self.root(a), self.root(b)
        if a != b:
            self.above[max(a, b)] = min(a, b)

    def fail(self, one, why):
        self.bad[one].add(why)

    def look(self):
        self.above = {}
        self.bases, self.bad = collections.defaultdict(set), collections.defaultdict(set)
        self.reads = collections.defaultdict(set)       # -> the (bits, whether of the data) it is read as
        self.rests = collections.defaultdict(list)      # -> what is added to it
        for function in self.program.functions.values():
            for statement in statements(function.body):
                kind = type(statement)
                if kind is tree.Set:
                    if is_variable(statement.place):
                        self.define(node_of(function, statement.place), function, statement.value)
                    else:
                        self.visit(function, statement.place)
                        self.visit(function, statement.value)
                elif kind is tree.Return and statement.value is not None and statement.value[1] == 32:
                    self.define((function.name, "return"), function, statement.value)
                else:
                    for value in values(statement):
                        self.visit(function, value)
        self.members = collections.defaultdict(list)
        for one in set(self.above) | set(self.bases) | set(self.bad) | set(self.reads):
            self.members[self.root(one)].append(one)

    def place(self, function, value):
        """An address that is worked with as one: gives ("var", node) or ("name", name), and looks at the rest"""
        base, name, rest = self.split(value)
        for term in rest:
            self.visit(function, term)
        if base is not None:
            one = node_of(function, base)
            if name is not None:
                self.fail(one, "a name more")
            self.rests[one].append(rest)
            return "var", one
        if name is not None:
            return "name", name, rest
        return None

    def define(self, one, function, value):
        self.root(one)
        if value[0] == "select":
            self.visit(function, value[2])
            self.define(one, function, value[3])
            self.define(one, function, value[4])
            return
        if value[0] == "leaf" and value[3][0] == "call" and value[3][1] in self.program.functions:
            self.visit(function, value)
            self.join(one, (value[3][1], "return"))
            return
        found = self.place(function, value)
        if found is None:
            self.fail(one, "from elsewhere")
        elif found[0] == "var":
            self.join(one, found[1])
        else:
            self.bases[one].add(found[1])
            self.rests[one].append(found[2])

    def visit(self, function, value):
        kind = value[0]
        if is_variable(value):
            self.fail(node_of(function, value), "a number")
            return
        if kind == "leaf":
            key = value[3]
            if key[0] in ("element", "field"):
                found = self.place(function, value[4][0])
                if found and found[0] == "var":
                    symbol = self.symbols.names.get(key[1])
                    if key[0] == "field":
                        self.fail(found[1], "a record")
                    self.reads[found[1]].add((value[1], bool(symbol and symbol.constant)))
                return
            if key[0] == "call" and key[1] in self.program.functions:
                for (wanted, param), kid in zip(self.program.functions[key[1]].params, value[4]):
                    if wanted.stars:
                        self.join((key[1], "*" + param), (function.name, kid[3][1] if kid[3][0] == "ref" else "*" + kid[3][1]))
                    elif kid[1] == 32:
                        self.define((key[1], param), function, kid)
                    else:
                        self.visit(function, kid)
                return
            for kid in value[4]:
                self.visit(function, kid)
            return
        if kind in ("eq", "ne", "ult", "ule", "slt", "sle") and value[2][1] == 32:
            sides = [self.split(side) for side in value[2:4]]
            if any(side[0] is not None for side in sides):
                a, b = self.place(function, value[2]), self.place(function, value[3])
                for one, other in ((a, b), (b, a)):
                    if one and one[0] == "var":
                        if other is None:
                            self.fail(one[1], "compared")
                        elif other[0] == "var":
                            self.join(one[1], other[1])
                        else:
                            self.bases[one[1]].add(other[1])
                            self.rests[one[1]].append(other[2])
                return
        for kid in v.kids_of(value):
            self.visit(function, kid)

    def choose(self):
        """self.index: node -> the array it is an index into; self.flat: node -> the bits of the elements it points to"""
        self.look()
        self.index, self.flat, self.why = {}, {}, {}
        for one, members in self.members.items():
            bases, reads, why = set(), set(), set()
            for member in members:
                bases |= self.bases.get(member, set())
                reads |= self.reads.get(member, set())
                why |= self.bad.get(member, set())
            if not reads:
                continue
            if len(reads) > 1:
                why.add("read in several ways")
            bits, constant = next(iter(reads))
            symbols = [self.array(name, bits) for name in sorted(bases)]
            if not symbols:
                why.add("no array")
            elif None in symbols:
                why.add("not an array: " + ", ".join(sorted(bases)))
            size = bits // 8
            if any(places(rest, size) is None for member in members for rest in self.rests.get(member, ())):
                why.add("not whole elements")
            if any(name.startswith("*") and len(symbols) != 1 for _, name in members):
                why.add("a pointer handed on")
            if len(symbols) > 1 and not (constant and all(symbol and symbol.kind == "table" for symbol in symbols)):
                why.add("several arrays")
            if why:
                self.why[one] = why, sorted(bases), sorted(members)[0]
                continue
            for member in members:
                if len(symbols) == 1:
                    self.index[member] = symbols[0].name
                else:
                    self.flat[member] = bits

    def array(self, name, bits):
        """The array or the table of that name, with elements of so many bits: what ram.h only has the first of is one too"""
        symbol = self.symbols.names.get(name)
        if symbol is None or symbol.bits != bits or symbol.kind not in ("array", "table", "variable", "datum"):
            return None
        if symbol.kind == "array" and symbol.step != bits // 8:
            return None
        if symbol.kind in ("array", "table"):
            return symbol
        if name not in self.lists:
            return None
        new = self.made.get(name)
        if new is None:
            new = self.made[name] = self.lists[name]
            made = type(symbol)(new, "array", bits, symbol.signed, symbol.address, step=bits // 8, area=symbol.area)
            self.symbols.names[new] = made
        return self.symbols.names[new]

    # ---- the change ----

    def read(self, name, index, bits):
        symbol = self.symbols.names[name]
        return v.leaf(bits, symbol.signed, (symbol.kind, name), index)

    def as_index(self, function, value, name):
        """An address in the array 'name' as an index into it"""
        if value[0] == "select":
            return v.make("select", self.change(function, value[2]), self.as_index(function, value[3], name),
                          self.as_index(function, value[4], name))
        if value[0] == "leaf" and value[3][0] == "call":
            return self.change(function, value, True)
        base, _, rest = self.split(value)
        total = places(rest, self.symbols.names[name].bits // 8)
        total = self.change(function, total)
        return v.make("add", self.counter(base), total) if base is not None else total

    @staticmethod
    def counter(leaf):
        return v.leaf(32, True, leaf[3], *leaf[4])

    def change(self, function, value, inside=False):
        def one(part):
            return self.change_one(function, part)
        return v.replace(value, one)

    def change_one(self, function, part):
        kind = part[0]
        if kind == "leaf":
            key = part[3]
            if key[0] == "element":
                base, name, rest = self.split(part[4][0])
                bits = part[1]
                if base is not None:
                    array = self.index.get(node_of(function, base))
                    if array:
                        return self.read(array, self.as_index(function, part[4][0], array), bits)
                elif name is not None:
                    symbol = self.array(name, bits)
                    where = symbol and places(rest, bits // 8)
                    if where:
                        return self.read(symbol.name, self.change(function, where), bits)
                return None
            if key[0] == "inside":
                symbol = self.symbols.names.get(key[2])
                if symbol and symbol.kind == "table" and symbol.bits == part[1] and key[2] not in self.before:
                    where = places(terms(part[4][0]), part[1] // 8)
                    if where:
                        return self.read(key[2], self.change(function, where), part[1])
                return None
            if key[0] == "call" and key[1] in self.program.functions:
                kids = []
                for (wanted, param), kid in zip(self.program.functions[key[1]].params, part[4]):
                    array = None if wanted.stars else self.index.get((key[1], param))
                    kids.append(self.as_index(function, kid, array) if array else self.change(function, kid))
                return part[:4] + (tuple(kids),)
            return None
        if kind in ("eq", "ne", "ult", "ule", "slt", "sle") and part[2][1] == 32:
            for side in part[2:4]:
                base = self.split(side)[0]
                array = base is not None and self.index.get(node_of(function, base))
                if array:
                    kind = {"ult": "slt", "ule": "sle"}.get(kind, kind)
                    return v.make(kind, self.as_index(function, part[2], array), self.as_index(function, part[3], array))
        return None

    def run(self):
        """Gives how many variables became an index; self.flat has the ones that are pointers to elements"""
        self.choose()
        for function in self.program.functions.values():
            for statement in statements(function.body):
                if type(statement) is tree.Set and is_variable(statement.place):
                    array = self.index.get(node_of(function, statement.place))
                    if array:
                        statement.value = self.as_index(function, statement.value, array)
                        statement.place = self.counter(statement.place)
                        continue
                if type(statement) is tree.Return and (function.name, "return") in self.index:
                    statement.value = self.as_index(function, statement.value, self.index[function.name, "return"])
                    continue
                change_values(statement, lambda value: self.change(function, value))
                if type(statement) is tree.Set:
                    made = self.change_one(function, statement.place)
                    if made is not None:
                        statement.place = made
            for name in list(function.locals):
                if (function.name, name) in self.index:
                    function.locals[name] = 32, True
            function.params = [(tree.Type("int32_t", kind.stars) if (function.name, "*" * bool(kind.stars) + name) in self.index
                                else kind, name) for kind, name in function.params]
            if (function.name, "return") in self.index:
                function.type = tree.Type("int32_t", function.type.stars)
        self.program._reads_first.clear()
        self.program.sign()
        return len(self.index)

    def header(self, text):
        """ram.h with the arrays it had only the first of"""
        for name, new in self.made.items():
            symbol = self.symbols.names[new]
            bits = symbol.bits
            line = f"#define {new}(index) RAM{bits}{'S' * symbol.signed}({name}_ADDRESS + (index) * {bits // 8}u)\n"
            at = text.index(f"#define {name}_ADDRESS")
            end = text.index("\n", text.index(f"#define {name} ")) + 1
            text = text[:max(at, end)] + line + text[max(at, end):]
        return text
