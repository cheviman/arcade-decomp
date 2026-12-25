"""
Name:        constants.py
Description: the variables that only ever have one number, handed from function to function: the number is said instead, and
             they stop being parameters
Version:     0.1.0
Created:     24-12-2026
Modified:    24-12-2026
Author:      Sebastian Toyos
"""
from . import tree, value as v
from .program import change_values, inner_blocks, statements, values

MANY = object()


class Constants:
    """The variables of the whole program that are the same one: a parameter and what each call hands it"""

    def __init__(self, program):
        self.program = program
        self.above, self.value = {}, {}
        for name, function in program.functions.items():
            for kind, param in function.params:
                self.above[name, param] = (name, param)
            for local in function.locals:
                self.above.setdefault((name, local.lstrip("*")), (name, local.lstrip("*")))
        for name, function in program.functions.items():
            self.look(name, function)

    def root(self, one):
        while self.above[one] != one:
            self.above[one] = self.above[self.above[one]]
            one = self.above[one]
        return one

    def join(self, a, b):
        a, b = self.root(a), self.root(b)
        if a != b:
            self.above[b] = a
            if b in self.value:
                self.gets(a, self.value.pop(b))

    def gets(self, one, number):
        one = self.root(one)
        if number is None or self.value.setdefault(one, number) != number:
            self.value[one] = MANY

    def number(self, value):
        """The number an address of the board is, or None"""
        if value[0] == "c":
            return value[2]
        if value[0] == "leaf" and value[3][0] == "number":
            symbol = self.program.symbols.names.get(value[3][1])
            return symbol.address if symbol else self.program.symbols.addresses.get(value[3][1])
        return None

    @staticmethod
    def variable(value):
        return value[3][1] if value[0] == "leaf" and value[3][0] in ("local", "deref", "ref") else None

    def look(self, name, function):
        for statement in statements(function.body):
            if type(statement) is tree.Set and self.variable(statement.place):
                self.one(name, self.variable(statement.place), statement.value)
            for value in values(statement):
                for part in v.walk(value):
                    if part[0] == "leaf" and part[3][0] == "call" and part[3][1] in self.program.functions:
                        called = self.program.functions[part[3][1]]
                        for (kind, param), kid in zip(called.params, part[4]):
                            if kind.stars and self.variable(kid):
                                self.join((called.name, param), (name, self.variable(kid)))
                            else:
                                self.one(called.name, param, kid, name)

    def one(self, function, variable, value, where=None):
        other = self.variable(value)
        if other:
            self.join((function, variable), (where or function, other))
        else:
            self.gets((function, variable), self.number(value))

    def constant(self, function, variable):
        """The one number a variable has, or None"""
        found = self.value.get(self.root((function, variable)), MANY)
        return None if found is MANY else found


def one_number(program, wanted, among=None):
    """Says the number of each variable for which wanted(number) holds ('among': the (function, name) looked at), where it is read; its parameters and what sets it
    go away"""
    constants = Constants(program)
    known = {name: {local.lstrip("*"): constants.constant(name, local.lstrip("*")) for local in function.locals}
             for name, function in program.functions.items()}
    known = {name: {local: number for local, number in found.items() if number is not None and wanted(number)
                    and (among is None or (name, local) in among)}
             for name, found in known.items()}
    old = {name: list(function.params) for name, function in program.functions.items()}
    for name, function in program.functions.items():
        mine = known[name]

        def change(part):
            if part[0] != "leaf":
                return None
            if part[3][0] == "call" and part[3][1] in old:
                kids = [v.replace(kid, change) for (_, param), kid in zip(old[part[3][1]], part[4])
                        if param not in known[part[3][1]]]
                return part[:4] + (tuple(kids),)
            if part[3][0] in ("local", "deref") and part[3][1] in mine:
                return v.number(mine[part[3][1]], part[1])
            return None

        def body(block):
            kept = []
            for statement in block:
                if type(statement) is tree.Set and constants.variable(statement.place) in mine:
                    continue
                change_values(statement, lambda value: v.simple(v.replace(value, change)))
                for inner in inner_blocks(statement):
                    inner[:] = body(inner)
                kept.append(statement)
            return kept
        function.body[:] = body(function.body)
        function.params = [(kind, param) for kind, param in function.params if param not in mine]
        for local in mine:
            function.locals.pop(local, None)
            function.locals.pop("*" + local, None)
    program.sign()
    return known
