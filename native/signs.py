"""
Name:        signs.py
Description: whether each variable, field, parameter and result is a signed number: what the program mostly takes it as
Version:     0.1.0
Created:     24-12-2026
Modified:    24-12-2026
Author:      Sebastian Toyos

A value has its bits and no sign; where the sign matters the writer says it with a cast. A variable that is declared as what
it is used as needs none. Only the 8 and 16-bit ones: the 32-bit ones have addresses.
"""
import collections
import re
from concurrent.futures import ThreadPoolExecutor

from . import tree, value as v
from .facts import calls_of
from .program import change_values, statements, values

THREADS = 5
GLOBAL = ("variable", "array", "element", "table", "datum")


class Votes(v.Writer):
    """Writes nothing that is kept: notes which sign each leaf is wanted with"""

    def __init__(self, signs, function):
        super().__init__(signs.program.signatures, signs.program.symbols)
        self.signs, self.function = signs, function
        self.votes, self.beside, self.now = collections.Counter(), set(), {}

    def write(self, value, want="m"):
        if value[0] == "leaf" and value[1] < 32 and want in ("s", "z"):
            one = self.signs.node(self.function, value)
            if one:
                self.votes[one, want] += 1
        return super().write(value, want)

    def comparison(self, value):
        if value[0] in ("eq", "ne") and value[2][1] < 32 and "c" not in (value[2][0], value[3][0]):
            a, b = (self.signs.node(self.function, side) for side in value[2:4])
            forms = [self.say(side, "x").form for side in value[2:4]]
            for one, other in ((a, forms[1]), (b, forms[0])):
                if one and other in ("s", "z"):
                    self.votes[one, other] += 1
            if a and b:
                self.beside |= {(a, b), (b, a)}
        return super().comparison(value)


class Signs:
    def __init__(self, program):
        self.program, self.above = program, {}
        self.changed = set()                    # the fields and names ram.h has to say again
        for function in program.functions.values():
            for part in calls_of(program, function):
                for (kind, param), kid in zip(program.functions[part[3][1]].params, part[4]):
                    if kind.stars:
                        self.join((part[3][1], "*" + param), (function.name, kid[3][1] if kid[3][0] == "ref" else "*" + kid[3][1]))

    def root(self, one):
        while self.above.get(one, one) != one:
            one = self.above[one]
        return one

    def join(self, a, b):
        a, b = self.root(a), self.root(b)
        if a != b:
            self.above[max(a, b)] = min(a, b)

    def node(self, function, leaf):
        if leaf[0] != "leaf":
            return None
        kind = leaf[3][0]
        if kind in ("local", "deref"):
            return self.root((function.name, "*" * (kind == "deref") + leaf[3][1]))
        if kind == "call" and leaf[3][1] in self.program.functions:
            return leaf[3][1], "return"
        if kind == "field":
            return "field " + self.program.symbols.names[leaf[3][1]].struct, leaf[3][2]
        symbol = self.program.symbols.names.get(leaf[3][1]) if len(leaf[3]) > 1 else None
        if symbol and kind in ("global", "array", "element", "table") and symbol.kind in GLOBAL and symbol.area != "registers" \
                and symbol.bits == leaf[1]:
            return "global", leaf[3][1]
        return None

    def look_at(self, function):
        function.writer = mine = Votes(self, function)
        function.write_body(function.body)
        for statement in statements(function.body):
            for value in values(statement) + ([statement.place] if type(statement) is tree.Set else []):
                for part in v.walk(value):
                    if part[0] == "leaf" and part[1] < 32:
                        one = self.node(function, part)
                        if one:
                            mine.now[one] = part[2]
        return mine

    def look(self):
        self.votes, self.beside = collections.defaultdict(collections.Counter), collections.defaultdict(set)
        self.now = {}
        self.program.sign()
        with ThreadPoolExecutor(THREADS) as pool:
            for mine in pool.map(self.look_at, self.program.functions.values()):
                for (one, want), times in mine.votes.items():
                    self.votes[one][want] += times
                for one, other in mine.beside:
                    self.beside[one].add(other)
                self.now.update(mine.now)

    def run(self, rounds=5):
        """Gives how many it turned"""
        count = 0
        for _ in range(rounds):
            self.look()
            turn = {}
            for one in sorted(self.votes):
                signed, mine = self.now.get(one), self.votes[one]
                if signed is None or mine["s"] == mine["z"] or (mine["s"] > mine["z"]) == signed:
                    continue
                if any(other in turn for other in self.beside[one]):
                    continue
                turn[one] = not signed
            if not turn:
                break
            count += len(turn)
            self.apply(turn)
        return count

    def apply(self, turn):
        program = self.program

        for function in program.functions.values():
            def change(part):
                if part[0] == "leaf" and part[1] < 32:
                    one = self.node(function, part)
                    if one in turn:
                        return ("leaf", part[1], turn[one], part[3], tuple(v.replace(kid, change) for kid in part[4]))
                return None
            for statement in statements(function.body):
                change_values(statement, lambda value: v.replace(value, change))
                if type(statement) is tree.Set:
                    made = change(statement.place)
                    if made is not None:
                        statement.place = made
            for name, (bits, _) in list(function.locals.items()):
                one = self.root((function.name, name))
                if one in turn:
                    function.locals[name] = bits, turn[one]
            function.params = [(tree.Type(c_type(*function.locals["*" * bool(kind.stars) + name]), kind.stars), name)
                               for kind, name in function.params]
            if (function.name, "return") in turn:
                function.type = tree.Type(c_type(v.WIDTHS[function.type.name][0], turn[function.name, "return"]), function.type.stars)
        for (kind, name), signed in turn.items():
            if kind == "global":
                program.symbols.names[name].signed = signed
                self.changed.add((kind, name))
            elif kind.startswith("field "):
                program.symbols.structs[kind[6:]].fields[name].signed = signed
                self.changed.add((kind, name))
        program.sign()

    def header(self, text):
        """ram.h with the signs there are now"""
        symbols = self.program.symbols
        names = {name for kind, name in self.changed if kind == "global"}
        fields = {(kind[6:], name) for kind, name in self.changed if kind != "global"}
        out, struct = [], None
        for line in text.split("\n"):
            match = re.match(r"struct (\w+)$", line)
            if match:
                struct = match[1]
            elif line == "};":
                struct = None
            match = re.match(r"\s+(?:const )?(u?int(?:8|16)_t) (\w+)(\[\w+\])?;", line)
            if struct and match and (struct, match[2]) in fields:
                line = line.replace(match[1], c_type(*v.WIDTHS[match[1]][:1], symbols.structs[struct].fields[match[2]].signed), 1)
            match = re.match(r"#define (\w+)", line)
            if match and match[1] in names:
                symbol = symbols.names[match[1]]
                head, value = line[:match.end()], line[match.end():]
                value = re.sub(r"\b(RAM|BOARD)(8|16)S?\(", lambda m: m[1] + m[2] + "S" * symbol.signed + "(", value, count=1)
                value = re.sub(r"\bu?int(8|16)_t \*", lambda m: c_type(int(m[1]), symbol.signed) + " *", value, count=1)
                line = head + value
            out.append(line)
        return "\n".join(out)


def c_type(bits, signed):
    return ("" if signed else "u") + f"int{bits}_t"
