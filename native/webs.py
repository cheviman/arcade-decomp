"""
Name:        webs.py
Description: which writes of a variable each read of it can find, the separate variables a name stands for, and what can be
             said where it is read instead of kept in a variable
Version:     0.1.0
Created:     24-12-2026
Modified:    24-12-2026
Author:      Sebastian Toyos
"""
from . import tree, value as v
from .flow import Flow
from .program import change_values, statements, values

START = -1      # the definition a variable has when the function starts


class Reaching:
    """The definitions of the variables 'names' that reach each point"""

    def __init__(self, function, names, flow=None):
        self.function, self.flow = function, flow or Flow(function)
        self.names = names = set(names)
        points = self.flow.points
        self.reads = [self.flow.reads(point) & names for point in points]
        self.writes = [self.flow.writes(point) & names for point in points]
        self.kept = [self.flow.kept(point) & names for point in points]
        self.numbers, self.defs = {}, []         # (point's index, name) -> its number
        for name in sorted(names):
            self._number(START, name)
        for point in points:
            for name in sorted(self.writes[point.index]):
                self._number(point.index, name)
        of_name = {}
        for (_, name), number in self.numbers.items():
            of_name[name] = of_name.get(name, 0) | 1 << number
        self.of_name = of_name
        first = sum(1 << self.numbers[START, name] for name in names)
        self.into = [0] * len(points)
        out = [0] * len(points)
        self.into[self.flow.start.index] = first
        work = list(points)
        queued = set(range(len(points)))
        while work:
            point = work.pop(0)
            queued.discard(point.index)
            into = first if point is self.flow.start else 0
            for one in point.before:
                into |= out[one.index]
            self.into[point.index] = into
            new = into
            for name in self.writes[point.index]:
                new = (new if name in self.kept[point.index] else new & ~of_name[name]) | 1 << self.numbers[point.index, name]
            if new != out[point.index]:
                out[point.index] = new
                for one in point.next:
                    if one.index not in queued:
                        queued.add(one.index)
                        work.append(one)
        self.out = out

    def _number(self, index, name):
        self.numbers[index, name] = len(self.defs)
        self.defs.append((index, name))

    def found(self, point, name):
        """The definitions a read of 'name' at a point can find: the points' indices, START among them"""
        bits = self.into[point.index] & self.of_name[name]
        found = []
        while bits:
            low = bits & -bits
            found.append(self.defs[low.bit_length() - 1][0])
            bits ^= low
        return found


class Webs(Reaching):
    """The definitions and the reads of each name in groups that share nothing: a variable each"""

    def __init__(self, function, names, flow=None):
        super().__init__(function, names, flow)
        self.above = {(index, name): (index, name) for index, name in self.numbers}
        for point in self.flow.points:
            for name in self.reads[point.index]:
                found = self.found(point, name)
                for one in found[1:]:
                    self.join((found[0], name), (one, name))
            # (what a call may leave as it was)
            for name in self.writes[point.index]:
                if self.may_keep(point, name):
                    for one in self.found(point, name):
                        self.join((point.index, name), (one, name))

    def may_keep(self, point, name):
        return not (type(point.statement) is tree.Set and point.kind == "do" and point.statement.place[3] == ("local", name))

    def root(self, one):
        while self.above[one] != one:
            self.above[one] = self.above[self.above[one]]
            one = self.above[one]
        return one

    def join(self, a, b):
        self.above[self.root(b)] = self.root(a)

    def of_read(self, point, name):
        found = self.found(point, name)
        return self.root((found[0], name) if found else (START, name))

    def of_write(self, point, name):
        return self.root((point.index, name))


def rename_local(value, names):
    """'value' with each local in 'names' called what it says"""
    def change(part):
        if part[0] == "leaf" and part[3][0] in ("local", "ref") and part[3][1] in names:
            return part[:3] + ((part[3][0], names[part[3][1]]),) + part[4:]
        return None
    return v.replace(value, change)


def rename(webs, name_of):
    """Calls each web what name_of(web) says (None: as it is)"""
    for point in webs.flow.points:
        statement = point.statement
        if statement is None:
            continue
        names = {}
        for name in webs.reads[point.index]:
            new = name_of(webs.of_read(point, name))
            if new is not None:
                names[name] = new
        # a variable whose place is handed to a call: read or written there, the same one
        for name in webs.writes[point.index]:
            if webs.may_keep(point, name):
                new = name_of(webs.of_write(point, name))
                if new is not None:
                    names[name] = new
        place = statement.place if type(statement) is tree.Set and point.kind == "do" else None
        if names:
            change_values(statement, lambda value: rename_local(value, names))
        if place is not None and place[3][0] == "local" and place[3][1] in webs.names:
            new = name_of(webs.of_write(point, place[3][1]))
            if new is not None:
                statement.place = place[:3] + (("local", new),) + place[4:]


def own_names(function, width=None, only=None):
    """Each web of a variable (of so many bits, or of any) gets a name of its own; what is handed by its place is one variable.
    Gives the names there are now for 'only' these"""
    names = set(only) if only else {name for name, (bits, _) in function.locals.items() if width in (None, bits) and not name.startswith("*")}
    names -= {name for kind, name in function.params if kind.stars}
    if not names:
        return set()
    webs = Webs(function, names)
    given, count = {}, {}
    for name in sorted(names & {name for _, name in function.params}):
        given[webs.root((START, name))] = name        # (the parameter keeps its own)
        count[name] = 1

    def name_of(root):
        if root not in given:
            count[root[1]] = count.get(root[1], 0) + 1
            while count[root[1]] > 1 and f"{root[1]} web {count[root[1]]}" in function.locals:
                count[root[1]] += 1
            given[root] = root[1] if count[root[1]] == 1 else f"{root[1]} web {count[root[1]]}"
            function.locals[given[root]] = function.locals[root[1]]
        return given[root]
    rename(webs, name_of)
    return set(given.values())


# ======== forward ========

def memory_reads(value):
    """What of the program's memory 'value' reads: the leaves that are places"""
    return [part for part in v.walk(value) if part[0] == "leaf" and part[3][0] in
            ("global", "field", "array", "element", "part", "deref", "inside", "table") or part[0] == "leaf" and part[3][0] in ("call", "read")]


def apart(a, b, symbols):
    """Whether two places can be no part of each other"""
    ka, kb = a[3], b[3]
    if ka[0] in ("inside", "table") or kb[0] in ("inside", "table"):
        return True                             # (the program's data, which nothing writes)
    if ka[0] == "field" and kb[0] == "field" and symbols.names[ka[1]].struct == symbols.names[kb[1]].struct:
        fields = symbols.structs[symbols.names[ka[1]].struct].fields
        x, y = fields[ka[2]], fields[kb[2]]
        if x.offset + x.bits // 8 <= y.offset or y.offset + y.bits // 8 <= x.offset:
            return True
        return False
    if ka[0] == "field" and symbols.names[ka[1]].constant or kb[0] == "field" and symbols.names[kb[1]].constant:
        return True
    if ka[0] == "element" and ka[1] in symbols.names and symbols.names[ka[1]].constant:
        return True
    if ka[0] == "global" and kb[0] == "global":
        x, y = symbols.names[ka[1]], symbols.names[kb[1]]
        if x.constant or y.constant:
            return True
        if x.address is not None and y.address is not None:
            return x.address + x.bits // 8 <= y.address or y.address + y.bits // 8 <= x.address
        return ka != kb
    return False


def stays(value, reaching, start, points, symbols):
    """Whether 'value', worked out after the point 'start', is still the same at each of 'points': what it reads is not
    written on any way there"""
    flow = reaching.flow
    names = {part[3][1] for part in v.walk(value) if part[0] == "leaf" and part[3][0] == "local"}
    names |= {"*" + part[3][1] for part in v.walk(value) if part[0] == "leaf" and part[3][0] == "deref"}
    memory = memory_reads(value)
    if any(part[3][0] in ("call", "read") for part in memory):
        return False
    memory = [part for part in memory if part[3][0] not in ("deref",)]
    targets = {point.index for point in points}

    def breaks(point):
        statement = point.statement
        if statement is None:
            return False
        if flow.writes(point) & names:
            return True
        if not memory:
            return False
        if type(statement) is tree.Set and point.kind == "do" and statement.place[3][0] not in ("local", "deref"):
            if any(not apart(part, statement.place, symbols) for part in memory):
                return True
        return any(True for part in flow.calls(point)) and any(part[3][0] not in ("inside", "table") for part in memory)

    # the points on a way from the start to one of them, without coming through the start again
    ahead, work = set(), list(start.next)
    while work:
        point = work.pop()
        if point.index in ahead or point is start:
            continue
        ahead.add(point.index)
        work += point.next
    back, work = set(), [flow.points[index] for index in targets]
    while work:
        point = work.pop()
        for one in point.before:
            if one.index not in back and one is not start:
                back.add(one.index)
                work.append(one)
    for index in ahead & back:
        point = flow.points[index]
        if breaks(point):
            return False
    # (a point that reads it and changes what it is made of does it after)
    return True


def forward(function, names, always=lambda value: False, only=None):
    """Says the value of a variable where it is read, for the variables in 'names' that one place sets and one reads, or
    whose value is as short as a name (always(value)); and leaves out what sets a variable nothing reads. 'only': the values
    to say, no other"""
    if only:
        always = only
    changed = True
    while changed:
        changed = False
        names = {name for name in names if name in function.locals}
        if not any(type(statement) is tree.Set and statement.place[3][0] == "local" and statement.place[3][1] in names
                   for statement in statements(function.body)):
            return
        reaching = Webs(function, names)
        points = reaching.flow.points
        readers = {}                             # a definition -> the points that read it
        shared = set()                           # definitions a read finds with others
        for point in points:
            for name in reaching.reads[point.index]:
                found = reaching.found(point, name)
                for one in found:
                    readers.setdefault((one, name), []).append(point)
                    if len(found) > 1:
                        shared.add((one, name))
            # (what a call may leave as it was is still the one before)
            for name in reaching.kept[point.index]:
                for one in reaching.found(point, name):
                    readers.setdefault((one, name), []).append(point)
                    shared.add((one, name))
        gone, new, frozen = set(), {}, set()     # (frozen: read in a new place, so what reaches it is not known this time)
        for point in points:
            statement = point.statement
            if point.kind != "do" or type(statement) is not tree.Set or statement.place[3][0] != "local":
                continue
            name = statement.place[3][1]
            if name not in reaching.names or name in frozen:
                continue
            read_by = readers.get((point.index, name), [])
            if not read_by:
                if v.pure(statement.value):
                    gone.add(id(statement))
                    changed = True
                elif statement.value[0] == "leaf":
                    new[id(statement)] = tree.Do(statement.value)
                    changed = True
                continue
            if (point.index, name) in shared or point in read_by or only and not only(statement.value):
                continue
            short = always(statement.value)
            if not short and len(read_by) > 1:
                continue
            if any(id(one.statement) in gone or id(one.statement) in new for one in read_by):
                continue
            place, value = statement.place, statement.value
            parts = [part for one in read_by for whole in values(one.statement) for part in v.walk(whole)
                     if part[0] == "leaf" and part[3][0] in ("local", "ref") and part[3][1] == name]
            if any(part[3][0] == "ref" for part in parts) or len(parts) > 1 and not short:
                continue
            if not stays(value, reaching, point, read_by, function.program.symbols):
                continue
            for one in read_by:
                change_values(one.statement, lambda whole: v.simple(v.replace(whole, lambda part: value if part == place else None)))
            frozen |= {part[3][1] for part in v.walk(value) if part[0] == "leaf" and part[3][0] == "local"}
            gone.add(id(statement))
            changed = True
        if gone or new:
            sweep(function.body, gone, new)


def coalesce(function, wanted, flow=None):
    """One variable for two that are copied one to the other and never have different numbers at once; 'wanted(a, b)' says
    which copies are looked at, and gives the name that stays"""
    from .halves import liveness
    changed = True
    while changed:
        changed = False
        flow = Flow(function)
        after = liveness(flow)
        writers, by_place = {}, set()
        for point in flow.points:
            for name in flow.writes(point):
                writers.setdefault(name, []).append(point)
            for part in flow.calls(point):
                by_place |= {kid[3][1] for kid in part[4] if kid[0] == "leaf" and kid[3][0] == "ref"}
        params = {name for _, name in function.params}
        start = flow.live_at_start()
        done = set()
        names = {}
        for point in flow.points:
            statement = point.statement
            if point.kind != "do" or type(statement) is not tree.Set or statement.place[3][0] != "local" \
                    or statement.value[0] != "leaf" or statement.value[3][0] != "local" or statement.value[1] != statement.place[1]:
                continue
            a, b = statement.place[3][1], statement.value[3][1]
            if a == b or a in done or b in done or a in by_place or b in by_place or a in params and b in params:
                continue
            stay = wanted(a, b)
            if not stay:
                continue
            clash = False
            for one, other in ((a, b), (b, a)):
                for writer in writers.get(one, ()):
                    if other in after[writer.index]:
                        same = type(writer.statement) is tree.Set and writer.statement.value[0] == "leaf" and writer.statement.value[3] == ("local", other)
                        if not same:
                            clash = True
                # (a parameter is set from the start)
                if one in params and other in start:
                    clash = True
            if clash:
                continue
            if a in params or b in params:
                stay = a if a in params else b
            leave = b if stay == a else a
            names[leave] = stay
            done |= {a, b}
        if names:
            changed = True
            for statement in statements(function.body):
                if type(statement) is tree.Set and statement.place[3][0] == "local" and statement.place[3][1] in names:
                    statement.place = statement.place[:3] + (("local", names[statement.place[3][1]]),) + statement.place[4:]
                    place = statement.place
                    statement.place = v.leaf(place[1], function.locals[place[3][1]][1], place[3])
                change_values(statement, lambda value: v.replace(value, lambda part: v.leaf(part[1], function.locals[names[part[3][1]]][1], ("local", names[part[3][1]]))
                                                                 if part[0] == "leaf" and part[3][0] == "local" and part[3][1] in names else None))
            gone = {id(statement) for statement in statements(function.body) if type(statement) is tree.Set and statement.value == statement.place}
            sweep(function.body, gone)
            for leave in names:
                function.locals.pop(leave, None)


def sweep(body, gone, new=()):
    """Leaves out of 'body' the statements in 'gone' (their id), and puts new[id], one or several, in the place of the others"""
    from .program import inner_blocks
    kept = []
    for statement in body:
        if id(statement) in gone:
            continue
        if id(statement) in new:
            statement = new[id(statement)]
            if type(statement) is list:
                kept += statement
                continue
        for block in inner_blocks(statement):
            sweep(block, gone, new)
        kept.append(statement)
    body[:] = kept
