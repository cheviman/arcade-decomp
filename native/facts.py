"""
Name:        facts.py
Description: which bits each variable of a program can ever have set, from everything that sets it anywhere
Version:     0.1.0
Created:     24-12-2026
Modified:    24-12-2026
Author:      Sebastian Toyos

A variable that nothing gives more than 16 bits is one of 16; a test of what cannot be is not said. A process works on one
program at a time: value.FACTS has the facts of the function that is being looked at.
"""
from . import tree, value as v
from .flow import Flow
from .program import statements, values


def node_of(function, leaf):
    """The variable a leaf is, as (function, name): "*name" for what a pointer to a result has"""
    if leaf[3][0] == "deref":
        return function.name, "*" + leaf[3][1]
    return function.name, leaf[3][1]


class Groups:
    """The variables that are one and the same: what a pointer to a result points to, and what each call hands it"""

    def __init__(self, program):
        self.program, self.above = program, {}
        for function in program.functions.values():
            for name in function.locals:
                if "*" + name not in function.locals:
                    self.above[function.name, name] = (function.name, name)
        for function in program.functions.values():
            for part in calls_of(program, function):
                called = program.functions[part[3][1]]
                for (kind, param), kid in zip(called.params, part[4]):
                    if kind.stars:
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


def calls_of(program, function):
    for statement in statements(function.body):
        for value in values(statement):
            for part in v.walk(value):
                if part[0] == "leaf" and part[3][0] == "call" and part[3][1] in program.functions:
                    yield part


def facts(program):
    """{function: {a leaf's key: the bits it can have}}"""
    groups = Groups(program)
    bits, sets, readers = {}, [], {}
    for function in program.functions.values():
        # (what is read before it is set starts at 0; what a parameter has, its callers say)
        for statement in statements(function.body):
            if type(statement) is tree.Set and statement.place[3][0] in ("local", "deref"):
                sets.append((function.name, groups.root(node_of(function, statement.place)), statement.value))
            if type(statement) is tree.Return and statement.value is not None:
                sets.append((function.name, (function.name, "return"), statement.value))
        for part in calls_of(program, function):
            called = program.functions[part[3][1]]
            for (kind, param), kid in zip(called.params, part[4]):
                if not kind.stars:
                    sets.append((function.name, groups.root((called.name, param)), kid))
    called_ones = {part[3][1] for function in program.functions.values() for part in calls_of(program, function)}
    for function in program.functions.values():
        if function.name not in called_ones or function.name in program.entries:
            for name, (width, _) in list(function.locals.items()):
                if (function.name, name) in groups.above and (name.startswith("*") or name in {param for _, param in function.params}):
                    bits[groups.root((function.name, name))] = v.full(width)
    # each function's leaves -> the variable they are
    keys = {}
    for function in program.functions.values():
        mine = keys[function.name] = {}
        for name in function.locals:
            if (function.name, name) in groups.above:
                mine[("deref", name[1:]) if name.startswith("*") else ("local", name)] = groups.root((function.name, name))
        for part in calls_of(program, function):
            mine[part[3]] = (part[3][1], "return")
    for index, (function, _, value) in enumerate(sets):
        for part in v.walk(value):
            if part[0] == "leaf" and part[3] in keys[function]:
                readers.setdefault(keys[function][part[3]], set()).add(index)
    old, view = v.FACTS, View(bits)
    v.FACTS = view
    work, queued = list(range(len(sets))), set(range(len(sets)))
    while work:
        index = work.pop()
        queued.discard(index)
        function, node, value = sets[index]
        view.keys = keys[function]
        new = bits.get(node, 0) | v.bits_set(value)
        if new != bits.get(node, 0):
            bits[node] = new
            for reader in readers.get(node, ()):
                if reader not in queued:
                    queued.add(reader)
                    work.append(reader)
    v.FACTS = old
    groups.sure = always(program, groups, bits, sets, readers, keys)
    return {name: {key: bits.get(node, 0) for key, node in mine.items()} for name, mine in keys.items()}, groups


def always(program, groups, bits, sets, readers, keys):
    """{function: {a leaf's key: the bits it always has set}}, the ones that have any"""
    given = {node for _, node, _ in sets}
    none = {node for node, mask in bits.items() if node not in given}      # (what the runtime gives, nobody here says)
    for function in program.functions.values():
        for name in Flow(function).read_unset():
            if (function.name, name) in groups.above:
                none.add(groups.root((function.name, name)))
        if function.name in program.entries or not any(node == (function.name, "return") for node in given):
            none.add((function.name, "return"))
    called = {part[3][1] for function in program.functions.values() for part in calls_of(program, function)}
    for function in program.functions.values():
        if function.name not in called or function.name in program.entries:
            for kind, param in function.params:
                none.add(groups.root((function.name, ("*" if kind.stars else "") + param)))
    sure = {node: 0 if node in none else -1 for node in {node for mine in keys.values() for node in mine.values()}}
    old, view = v.SURE, View(sure)
    v.SURE = view
    work, queued = list(range(len(sets))), set(range(len(sets)))
    while work:
        index = work.pop()
        queued.discard(index)
        function, node, value = sets[index]
        view.keys = keys[function]
        new = sure.get(node, 0) & v.bits_sure(value)
        if new != sure.get(node, 0):
            sure[node] = new
            for reader in readers.get(node, ()):
                if reader not in queued:
                    queued.add(reader)
                    work.append(reader)
    v.SURE = old
    return {name: {key: sure[node] & bits.get(node, 0) for key, node in mine.items() if sure[node] & bits.get(node, 0)}
            for name, mine in keys.items()}


class View:
    def __init__(self, bits):
        self.bits, self.keys = bits, {}

    def get(self, key, other):
        node = self.keys.get(key)
        return other if node is None else self.bits.get(node, 0)
