"""
Name:        halves.py
Description: a variable that has two numbers, one in each half of a register, as two variables
Version:     0.1.0
Created:     24-12-2026
Modified:    24-12-2026
Author:      Sebastian Toyos

The 68000's programs keep two words in a register and exchange them (SWAP) to work on one or the other: "x_and_y". Here each
half is a variable of its own, for the ones nothing reads whole; an exchange is then a copy, and what is copied is said
where it is read. A half nothing reads goes away with what sets it.
"""
import collections

from . import tree, value as v
from .facts import facts
from .flow import Flow
from .program import change_values, inner_blocks, statements, values
from .demand import THROUGH
from .webs import own_names, sweep

HIGH, LOW = " high", " low"


def pair(name, bits, kind="local", zero=False):
    """The variable's value, from the variables of its halves; 'zero': the high one never has anything"""
    half = bits // 2
    if zero:
        return ("zext", bits, v.leaf(half, False, (kind, name + LOW)))
    high, low = v.leaf(half, False, (kind, name + HIGH)), v.leaf(half, False, (kind, name + LOW))
    return ("or", bits, ("shl", bits, ("zext", bits, high), half), ("zext", bits, low))


def base(name):
    return name.removesuffix(HIGH).removesuffix(LOW)


class Halves:
    def __init__(self, program, bits, fields=True, narrow=False):
        """'narrow': only the variables whose high half nothing asks for, which lose it"""
        self.program, self.bits, self.half = program, bits, bits // 2
        self.fields, self.report, self.narrow = fields and not narrow, None, narrow

    # ---- which ones ----

    def nodes(self):
        """The variables of the whole program that are the same one: a pointer to a result and what each call hands it"""
        self.above = {}
        for function in self.program.functions.values():
            for name, (bits, _) in function.locals.items():
                if bits == self.bits and not (("*" + name) in function.locals):
                    self.above[function.name, name] = (function.name, name)
        for function in self.program.functions.values():
            for statement in statements(function.body):
                for value in values(statement):
                    for part in v.walk(value):
                        if part[0] == "leaf" and part[3][0] == "call" and part[3][1] in self.program.functions:
                            called = self.program.functions[part[3][1]]
                            for (kind, param), kid in zip(called.params, part[4]):
                                if kind.stars and (called.name, "*" + param) in self.above:
                                    name = kid[3][1] if kid[3][0] == "ref" else "*" + kid[3][1]
                                    self.join((called.name, "*" + param), (function.name, name))

    def root(self, one):
        while self.above[one] != one:
            self.above[one] = self.above[self.above[one]]
            one = self.above[one]
        return one

    def join(self, a, b):
        a, b = self.root(a), self.root(b)
        if a != b:
            self.above[max(a, b)] = min(a, b)

    def halved(self, function, value):
        """'value' with each variable that is split said by its halves"""
        chosen, bits = self.chosen, self.bits

        def change(part):
            if part[0] != "leaf":
                return None
            key = part[3]
            if key[0] == "local" and part[1] == bits and (function.name, key[1]) in self.above and self.root((function.name, key[1])) in chosen:
                return pair(key[1], bits, "local", self.root((function.name, key[1])) in self.zero)
            if key[0] == "deref" and part[1] == bits and self.root((function.name, "*" + key[1])) in chosen:
                return pair(key[1], bits, "deref", self.root((function.name, "*" + key[1])) in self.zero)
            if key[0] == "call" and key[1] in self.program.functions:
                called = self.program.functions[key[1]]
                kids = []
                for (kind, param), kid in zip(called.params, part[4]):
                    node = (called.name, "*" * bool(kind.stars) + param)
                    if node in self.above and self.root(node) in chosen:
                        if kind.stars:
                            kids += [v.leaf(32, False, (kid[3][0], kid[3][1] + half)) for half in (HIGH, LOW)]
                        else:
                            whole = v.replace(kid, change)
                            kids += [v.cut(v.simple(whole), self.half, self.half), v.cut(v.simple(whole), 0, self.half)]
                    else:
                        kids.append(v.replace(kid, change))
                return part[:4] + (tuple(kids),)
            return None
        new = v.replace(value, change)
        return value if new is value else self.simple(new)

    def simple(self, value):
        """v.simple, and a shift by a half or more of what is said by halves is the high one's"""
        value = v.simple(value)

        def change(part):
            if part[0] in ("shr", "sar") and part[1] == self.bits and part[3] >= self.half and part[2][0] in ("or", "and", "xor"):
                high = v.cut(part[2], self.half, self.half)
                if high[0] == "trunc":
                    return None
                high = v.shift(part[0], v.replace(high, change), part[3] - self.half)
                return (v.sext if part[0] == "sar" else v.zext)(high, self.bits)
            return None
        return v.simple(v.replace(value, change))

    def whole(self, function, value):
        """The split variables that 'value' still needs whole"""
        found = set()
        for part in v.walk(value):
            if part[0] != "or" or part[1] != self.bits:
                continue
            names = [set(), set()]
            for inner in v.walk(part):
                if inner[0] == "leaf" and inner[3][0] in ("local", "deref") and inner[3][1].endswith((HIGH, LOW)):
                    names[inner[3][1].endswith(LOW)].add((inner[3][0], base(inner[3][1])))
            for kind, name in names[0] | names[1]:
                node = function.name, "*" * (kind == "deref") + name
                if node in self.above:                  # (or it is a half already)
                    found.add(self.root(node))
        return found

    def field_halves(self, leaf):
        """The two 16-bit fields that a 32-bit one is, (high, low), or None"""
        key = leaf[3]
        if key[0] == "global" and self.fields:
            return self.variable_halves(key[1])
        if key[0] != "field" or not self.fields:
            return None
        structure = self.program.symbols.structs[self.program.symbols.names[key[1]].struct]
        at = structure.fields[key[2]].offset
        out = []
        for offset in (at, at + self.half // 8):
            names = [(name, field) for name, field in structure.fields.items()
                     if field.offset == offset and field.bits == self.half and field.count == 1]
            if len(names) != 1:
                return None
            out.append(v.leaf(self.half, names[0][1].signed, ("field", key[1], names[0][0]), *leaf[4]))
        return out

    def variable_halves(self, name):
        """The same of a variable of the RAM"""
        symbols = self.program.symbols.names
        whole = symbols.get(name)
        if whole is None or whole.kind != "variable" or whole.address is None or whole.area == "registers":
            return None
        if not hasattr(self, "by_place"):
            self.by_place = {(symbol.address, symbol.bits): one for one, symbol in symbols.items()
                             if symbol.kind == "variable" and symbol.address is not None and symbol.area != "registers"}
        names = [self.by_place.get((whole.address + offset, self.half)) for offset in (0, self.half // 8)]
        return None if None in names else [v.leaf(self.half, symbols[one].signed, ("global", one)) for one in names]

    def unasked(self):
        """The variables of which nothing asks for the high half"""
        from .demand import Demand, asked_of
        demand, asked = Demand(self.program), {}
        for name, lives in demand.live.items():
            for live in lives:
                for key in live:
                    node = name, key.removesuffix(THROUGH)
                    if node in self.above:
                        asked[self.root(node)] = asked.get(self.root(node), 0) | live[key]
        for found in (demand.into, demand.out):
            for (name, param), mask in found.items():
                for node in ((name, param), (name, "*" + param)):
                    if node in self.above:
                        asked[self.root(node)] = asked.get(self.root(node), 0) | mask
        return {root for root in {self.root(one) for one in self.above} if not asked.get(root, 0) >> self.half}

    def look(self):
        """Settles which variables are split: the ones that nothing needs whole, and gain with it"""
        everything = {self.root(one) for one in self.above}
        self.chosen = everything
        self.zero = self.unasked()
        if self.narrow:
            self.chosen = self.zero
            return
        self.zero |= {root for root in everything if not self.bits_of.get(root, 0) >> self.half}
        # what is never read by halves, nor written by them, first
        gain = self.gain()
        while True:
            self.chosen = {one for one in self.chosen if one in gain}
            bad = collections.Counter()
            for function in self.program.functions.values():
                if not any(self.root((function.name, name)) in self.chosen for name in function.locals if (function.name, name) in self.above) \
                        and not self.calls_chosen(function):
                    continue
                for statement in statements(function.body):
                    found = self.bad(function, statement)
                    for one in found if self.report else ():
                        if one in self.chosen:
                            self.report(one, function, statement)
                    bad.update(found)
            # (a pair that is put together once, to keep it, and is two numbers in all the rest is two)
            bad = {one for one, times in bad.items() if times * 4 > self.halved_use.get(one, 0)} & self.chosen
            if not bad:
                return
            self.chosen -= bad

    def calls_chosen(self, function):
        return True

    def bad(self, function, statement):
        found = set()
        for value in values(statement):
            place = statement.place if type(statement) is tree.Set and value is statement.value else None
            new = self.halved(function, value)
            if new is value:
                continue
            if place is not None and place[1] == self.bits:
                node = None
                if place[3][0] in ("local", "deref"):
                    node = (function.name, "*" * (place[3][0] == "deref") + place[3][1])
                if node in self.above and self.root(node) in self.chosen or self.field_halves(place):
                    for low in (self.half, 0):
                        found |= self.whole(function, v.cut(new, low, self.half))
                    continue
            found |= self.whole(function, new)
        return found

    def gain(self):
        """The variables that are better split: written by halves, or read only by one of them"""
        found, halves = set(), {}
        self.halved_use, sums = collections.Counter(), set()
        for function in self.program.functions.values():
            for statement in statements(function.body):
                for value in values(statement):
                    self.demand(function, value, 3, halves)
                if type(statement) is tree.Set and statement.place[1] == self.bits and statement.place[3][0] in ("local", "deref"):
                    node = (function.name, "*" * (statement.place[3][0] == "deref") + statement.place[3][1])
                    if self.made_of_halves(statement.value):
                        found.add(self.root(node))
                    elif statement.value[0] != "leaf" or statement.value[3][0] in ("call", "read"):
                        sums.add(self.root(node))
                for value in values(statement):
                    for part in v.walk(value):
                        if part[0] == "leaf" and part[3][0] == "call" and part[3][1] in self.program.functions:
                            called = self.program.functions[part[3][1]]
                            for (kind, param), kid in zip(called.params, part[4]):
                                if not kind.stars and kid[1] == self.bits:
                                    if self.made_of_halves(kid):
                                        found.add(self.root((called.name, param)))
                                    elif kid[0] not in ("leaf", "c"):
                                        sums.add(self.root((called.name, param)))
        found |= self.zero
        for one in {self.root(one) for one in self.above}:
            if halves.get(one, 0) in (1, 2) or one in self.halved_use and one not in sums:
                found.add(one)
        # (and what is copied whole from or to one of them)
        changed = True
        while changed:
            changed = False
            for function in self.program.functions.values():
                for statement in statements(function.body):
                    if type(statement) is tree.Set and statement.place[1] == self.bits and statement.place[3][0] in ("local", "deref") \
                            and statement.value[0] == "leaf" and statement.value[3][0] in ("local", "deref"):
                        a, b = (self.root((function.name, "*" * (leaf[3][0] == "deref") + leaf[3][1])) for leaf in (statement.place, statement.value))
                        if (a in found) != (b in found):
                            found |= {a, b}
                            changed = True
        return found

    def made_of_halves(self, value):
        kind = value[0]
        if kind in ("or", "xor"):
            return True
        if kind == "and":
            return value[3][0] == "c" and value[3][2] in (v.full(self.half), v.full(self.bits) ^ v.full(self.half))
        if kind == "zext":
            return value[2][1] <= self.half
        if kind in ("shl", "shr"):
            return value[3] == self.half
        if kind == "leaf":
            return self.field_halves(value) is not None
        return False

    def demand(self, function, value, bits, found):
        """Notes which halves of each variable are read: 1 the low one, 2 the high one, 3 both"""
        kind = value[0]
        if kind == "leaf":
            key = value[3]
            if key[0] in ("local", "deref"):
                node = (function.name, "*" * (key[0] == "deref") + key[1])
                if node in self.above:
                    root = self.root(node)
                    found[root] = found.get(root, 0) | bits
                    if bits in (1, 2):
                        self.halved_use[root] += 1
            for kid in value[4]:
                self.demand(function, kid, 3, found)
            return
        if kind == "trunc" and value[2][1] == self.bits:
            inner, low = value[2], 0
            if inner[0] in ("shr", "sar"):
                inner, low = inner[2], inner[3]
            high = low + value[1]
            self.demand(function, inner, (1 if low < self.half else 0) | (2 if high > self.half else 0), found)
            return
        if value[1] == self.bits and kind in ("shr", "sar") and value[3] >= self.half:
            self.demand(function, value[2], 2, found)
            return
        if value[1] == self.bits and kind == "shl" and value[3] >= self.half:
            self.demand(function, value[2], 1, found)
            return
        if value[1] == self.bits and kind == "and" and value[3][0] == "c":
            mask = value[3][2]
            mine = (1 if mask & v.full(self.half) else 0) | (2 if mask >> self.half else 0)
            self.demand(function, value[2], bits & mine, found)
            return
        if kind in ("add", "sub") and value[1] == self.bits and not v.bits_set(value[3]) & v.full(self.half):
            self.demand(function, value[2], bits, found)
            self.demand(function, value[3], bits & 2, found)
            return
        same = kind in ("and", "or", "xor", "not") and value[1] == self.bits
        for kid in v.kids_of(value):
            self.demand(function, kid, bits if same else 3, found)

    # ---- the change ----

    def run(self):
        for function in self.program.functions.values():
            own_names(function, self.bits)
        self.program.sign()
        self.nodes()
        known, groups = facts(self.program)
        self.bits_of = {}
        for function, mine in known.items():
            for key, bits in mine.items():
                node = (function, ("*" if key[0] == "deref" else "") + key[1])
                if key[0] in ("local", "deref") and node in self.above:
                    self.bits_of[self.root(node)] = self.bits_of.get(self.root(node), 0) | bits
        self.look()
        for function in self.program.functions.values():
            self.count = max([int(name.split()[1]) for name in function.locals if name.startswith(("whole ", "kept "))], default=0)
            function.body[:] = self.body(function, function.body)
        for function in self.program.functions.values():
            self.declare(function)
        self.program._reads_first.clear()
        self.program.sign()
        return self.chosen

    def declare(self, function):
        def split(name):
            return (function.name, name) in self.above and self.root((function.name, name)) in self.chosen
        params = []
        for kind, name in function.params:
            if split("*" * bool(kind.stars) + name):
                params += [(tree.Type(f"uint{self.half}_t", kind.stars), name + half) for half in (HIGH, LOW)]
            else:
                params.append((kind, name))
        for name in [name for name in function.locals if split(name)]:
            stars = "*" * name.startswith("*")
            for half in (HIGH, LOW):
                function.locals[name + half] = (self.half, False)
                if stars:
                    function.locals[name[1:] + half] = (32, False)
            del function.locals[name]
            if stars:
                function.locals.pop(name[1:], None)
        function.params = params

    def body(self, function, body):
        out = []
        for statement in body:
            if type(statement) is tree.For:
                # (its count and its step are one statement each)
                for one in (statement.start, statement.step):
                    change_values(one, lambda value: self.halved(function, value))
            place = statement.place if type(statement) is tree.Set else None
            change_values(statement, lambda value: self.halved(function, value))
            for inner in inner_blocks(statement):
                inner[:] = self.body(function, inner)
            if place is not None and place[1] == self.bits:
                made = self.set(function, statement, place)
                if made is not None:
                    out += made
                    continue
            out.append(statement)
        return out

    def set(self, function, statement, place):
        key, value = place[3], statement.value
        if key[0] in ("local", "deref"):
            node = (function.name, "*" * (key[0] == "deref") + key[1])
            if node not in self.above or self.root(node) not in self.chosen:
                return None
            places = [v.leaf(self.half, False, (key[0], key[1] + half)) for half in (HIGH, LOW)]
        else:
            places = self.field_halves(statement.place)
            if places is None or not self.said_by_halves(value):
                return None
        out = []
        if not v.pure(value):
            self.count += 1
            whole = f"whole {self.count}"
            function.locals[whole] = (self.bits, False)
            out.append(tree.Set("=", v.leaf(self.bits, False, ("local", whole)), value))
            value = out[0].place
        high, low = v.cut(value, self.half, self.half), v.cut(value, 0, self.half)
        first, then = tree.Set("=", places[0], high), tree.Set("=", places[1], low)
        if v.contains(low, places[0]):
            if v.contains(high, places[1]):
                self.count += 1
                kept = v.leaf(self.half, False, ("local", f"kept {self.count}"))
                function.locals[kept[3][1]] = (self.half, False)
                out.append(tree.Set("=", kept, low))
                then.value = kept
                return out + [first, then]
            return out + [then, first]
        return out + [first, then]

    def said_by_halves(self, value):
        """Whether a value for two fields is made of two: not a sum, nor a number of its own"""
        return any(part[0] == "leaf" and part[3][0] in ("local", "deref") and part[3][1].endswith((HIGH, LOW)) for part in v.walk(value)) \
            and v.cut(value, self.half, self.half)[0] != "trunc" or value[0] == "leaf" and self.field_halves(value) is not None \
            or value[0] == "or"


# ======== after it ========

def clean(function, wanted):
    """Leaves out what sets a variable of 'wanted' that nothing reads, and says a copy where it is read"""
    changed = True
    while changed:
        changed = False
        flow = Flow(function)
        live = liveness(flow)
        gone = set()
        for point in flow.points:
            statement = point.statement
            if point.kind != "do" or type(statement) is not tree.Set or statement.place[3][0] != "local":
                continue
            name = statement.place[3][1]
            if wanted(name) and v.pure(statement.value) and (name not in live[point.index] or statement.value == statement.place):
                gone.add(id(statement))
        if gone:
            sweep(function.body, gone)
            changed = True


def liveness(flow, results=True):
    """What is read after each point"""
    reads = [flow.reads(point) for point in flow.points]
    writes = [flow.writes(point) for point in flow.points]
    kept = [flow.kept(point) for point in flow.points]
    into = [set() for _ in flow.points]
    after = [set() for _ in flow.points]
    if results:
        into[flow.end.index] = {"*" + name for kind, name in flow.function.params if kind.stars}
    work = list(flow.points)
    while work:
        point = work.pop()
        out = set().union(*(into[one.index] for one in point.next)) if point.next else set()
        after[point.index] = out
        # (what a call may leave as it was is still needed before it)
        new = reads[point.index] | (out - (writes[point.index] - kept[point.index]))
        if point is flow.end:
            new |= into[point.index]
        if new != into[point.index]:
            into[point.index] = new
            work += point.before
    return after

