"""
Name:        kept.py
Description: the results that a function gives back as it found them: a register put aside and taken back is no result
Version:     0.1.0
Created:     24-12-2026
Modified:    24-12-2026
Author:      Sebastian Toyos

Each variable is followed byte by byte: a byte is the one that a parameter pointed to at the start ((name, which)), a
number, or anything (None). A parameter whose bytes are at every end the ones that it came with gives nothing.
"""
from . import tree, value as v
from .flow import Flow

ANY = None


def bytes_of(value, state):
    """The bytes of 'value', the low one first"""
    kind, bits = value[0], value[1]
    count = max(bits // 8, 1)
    if kind == "c":
        return tuple(value[2] >> 8 * index & 0xFF for index in range(count))
    if kind == "leaf":
        key = value[3]
        if key[0] in ("local", "deref"):
            found = state.get("*" * (key[0] == "deref") + key[1])
            if found is not None:
                return (found + (ANY,) * count)[:count]
        return (ANY,) * count
    if kind == "trunc":
        return bytes_of(value[2], state)[:count]
    if kind == "zext":
        inner = bytes_of(value[2], state)
        return inner + (0,) * (count - len(inner)) if value[2][1] % 8 == 0 else (ANY,) * count
    if kind in ("shl", "shr") and value[3] % 8 == 0:
        inner, by = bytes_of(value[2], state), value[3] // 8
        return ((0,) * by + inner)[:count] if kind == "shl" else (inner[by:] + (0,) * by)[:count]
    if kind in ("and", "or", "xor"):
        out = []
        for a, b in zip(bytes_of(value[2], state), bytes_of(value[3], state)):
            if type(a) is int:
                a, b = b, a
            if type(b) is not int:
                out.append(a if a == b and a is not ANY and kind != "xor" else ANY)
            elif type(a) is int:
                out.append(a & b if kind == "and" else a | b if kind == "or" else a ^ b)
            elif kind == "and":
                out.append(a if b == 0xFF else 0 if b == 0 else ANY)
            else:
                out.append(a if b == 0 else 0xFF if b == 0xFF and kind == "or" else ANY)
        return tuple(out)
    if kind == "select":
        return meet(bytes_of(value[3], state), bytes_of(value[4], state))
    return (ANY,) * count


def meet(a, b):
    return tuple(x if x == y else ANY for x, y in zip(a, b))


class Kept:
    """same: {(function, parameter): the mask of the bytes that it gives back as they were}"""

    def __init__(self, program):
        self.program = program
        self.same = {(name, param): v.full(function.locals["*" + param][0]) for name, function in program.functions.items()
                     for kind, param in function.params if kind.stars}
        self.flows = {name: Flow(function) for name, function in program.functions.items() if any(kind.stars for kind, _ in function.params)}
        callers = {}
        for name, flow in self.flows.items():
            for point in flow.points:
                for part in flow.calls(point):
                    callers.setdefault(part[3][1], set()).add(name)
        work = list(self.flows)
        while work:
            name = work.pop()
            if self.function(name):
                work += [one for one in callers.get(name, ()) if one not in work]

    def function(self, name):
        """Works out what a function gives back; whether it is less than it was"""
        function, flow = self.program.functions[name], self.flows[name]
        first = {}
        for kind, param in function.params:
            key = "*" * bool(kind.stars) + param
            count = function.locals[key][0] // 8
            first[key] = tuple((key, index) for index in range(count))
        into = {flow.start.index: first}
        work = [flow.start]
        while work:
            point = work.pop()
            state = self.after(function, flow, point, into[point.index])
            for one in point.next:
                old = into.get(one.index)
                new = dict(state) if old is None else {key: meet(old[key], state[key]) for key in old.keys() & state.keys()}
                if new != old:
                    into[one.index] = new
                    if one not in work:
                        work.append(one)
        end, less = into.get(flow.end.index), False
        for kind, param in function.params:
            if not kind.stars or end is None:           # (it never comes back)
                continue
            key, mask = "*" + param, 0
            for index, byte in enumerate(end.get(key, ())):
                if byte == (key, index):
                    mask |= 0xFF << 8 * index
            if mask != self.same[name, param]:
                self.same[name, param] &= mask
                less = True
        return less

    def after(self, function, flow, point, state):
        statement = point.statement
        if statement is None:
            return state
        calls = [part for part in flow.calls(point)]
        new = state
        if calls:
            new = dict(state)
            handed = {}
            for part in calls:
                called = self.program.functions.get(part[3][1])
                for (kind, param), kid in zip(called.params if called else (), part[4]):
                    if kind.stars:
                        key = ("" if kid[3][0] == "ref" else "*") + kid[3][1]
                        handed.setdefault(key, []).append((called.name, param))
            for key, ones in handed.items():
                old = state.get(key, (ANY,) * (function.locals[key][0] // 8))
                mask = self.same[ones[0]] if len(ones) == 1 else 0
                new[key] = tuple(byte if mask >> 8 * index & 0xFF == 0xFF else ANY for index, byte in enumerate(old))
        if point.kind == "do" and type(statement) is tree.Set and statement.place[3][0] in ("local", "deref"):
            # (a value with a call in it is read with the variables as the call leaves them, or as they were: neither)
            value = bytes_of(statement.value, new if new is state else {})
            new = dict(new)
            new["*" * (statement.place[3][0] == "deref") + statement.place[3][1]] = value
        return new
