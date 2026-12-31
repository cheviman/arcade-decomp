# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        carry_bits.py
Description: takes out what a shift or an addition left in the carry and another function took, where it is always 0
Version:     0.1.0
Created:     31-12-2026
Modified:    31-12-2026
Author:      Sebastian Toyos

A jump by a table doubles its number first, and the bit that goes out at the top stays in the processor's carry. A rotation
further on takes it in, even in another function: the C has it as a parameter, "bool action_high_bit", or as what a function
gives. The game's rules (tools/plain_rules/carry_bits.py) name those that are always 0:

  PARAMS   {"function: parameter": why}
  RESULTS  {"function": why}

and the pass shows each, over the whole program, or stops:

  - a parameter: in every call of the function, what is given for it is 0;
  - a result: what every "return" of the function gives is 0;

where 0 is said by a number, by another of the rules' own, by a variable that is only ever given 0, or by "(x & 0x80) != 0"
where x is a number without that bit: one written there, or the case the switch on x is in, or, of a parameter, what every
call gives.

The parameter goes from the function, its prototype and its calls, and a function whose result goes gives none. What is left
of the sums it was in is worked out: "(bit << 7) | (0 << 6)" is "bit << 7".
"""
from .c_text import Expression, Statement
from .copies import bare, number_of, said
from .leftovers import Unit
from .wholes import braced


def zero_node():
    return Expression("number", "0", [], 0, 0)


def tops(statement):
    return statement.expressions + [value for _, _, value in statement.names if value is not None and value not in statement.expressions]


def locals_of(unit):
    return [title for statement in unit.statements() if statement.kind == "declare" for title, _, _ in statement.names]


class Carried:
    def __init__(self, units, rules):
        self.units, self.named, self.rules = units, {unit.name: unit for unit in units}, rules
        self.params = {tuple(one.split(": ")) for one in rules["PARAMS"]}
        self.results = set(rules["RESULTS"])
        missing = [one for one, _ in self.params if one not in self.named] + [one for one in self.results if one not in self.named]
        if missing:
            raise SystemExit("carry_bits: no such functions: " + ", ".join(sorted(missing)))
        self.calls = {}
        for unit in units:
            for statement in unit.statements():
                for top in tops(statement):
                    for node in top.walk():
                        if node.kind == "call":
                            self.calls.setdefault(node.parts[0].value, []).append((unit, statement, node))

    def cases(self, unit, inside):
        """{a variable: the numbers it can have in a statement, by the switches it is in the cases of}"""
        found = {}

        def visit(statements, known):
            for one in statements:
                if one is inside:
                    found.update(known)
                if one.kind == "switch":
                    what, labels = said(bare(one.expressions[0])), []
                    body = one.body[0].body if one.body and one.body[0].kind == "block" else one.body
                    puts = [node for inner in body for top in self.under(inner) for node in top.walk()
                            if node.kind in ("assign", "unary", "postfix") and (node.kind == "assign" or node.value in ("++", "--", "&")) and said(node.parts[0]) == what]
                    fresh = True
                    for inner in body:
                        if inner.kind in ("case", "default"):
                            labels = [] if fresh is False and self.ended else labels
                            fresh = True
                            labels.append(number_of(inner.expressions[0]) if inner.kind == "case" else None)
                            if inner.kind == "case" and labels[-1] is None:
                                labels[-1] = self.rules["NUMBERS"].get(said(inner.expressions[0]))
                            continue
                        fresh = False
                        self.ended = inner.kind in ("return", "break", "continue")
                        visit([inner], {**known, what: list(labels)} if labels and None not in labels and not puts else known)
                    continue
                for inner in (one.body, one.other):
                    visit(inner, known)
        self.ended = True
        visit(unit.function.body, {})
        return found

    @staticmethod
    def under(statement):
        waiting, found = [statement], []
        while waiting:
            one = waiting.pop()
            found += tops(one)
            waiting += one.body + one.other
        return found

    def without(self, unit, statement, node, bit, seen=()):
        """True if a value never has a bit"""
        node = bare(node)
        value = number_of(node)
        if value is None and node.kind == "name":
            value = self.rules["NUMBERS"].get(node.value)
        if value is not None:
            return not value & bit
        known = self.cases(unit, statement).get(said(node))
        if known:
            return not any(one & bit for one in known)
        return self.given(unit, node, lambda *one: self.without(*one[:3], bit, one[3]), seen)

    def given(self, unit, node, asks, seen):
        """What every call gives for a parameter, asked"""
        titles = [param[2] for param in unit.function.params]
        if node.kind != "name" or node.value not in titles or (unit.name, node.value) in seen or not self.calls.get(unit.name):
            return False
        if self.puts(unit, node.value):
            return False
        at = 1 + titles.index(node.value)
        return all(asks(caller, statement, call.parts[at], (*seen, (unit.name, node.value))) for caller, statement, call in self.calls[unit.name])

    @staticmethod
    def puts(unit, variable):
        found = [(statement, node.parts[1] if node.kind == "assign" and node.value == "=" else None)
                 for statement in unit.statements() for top in tops(statement) for node in top.walk()
                 if (node.kind == "assign" or node.kind in ("unary", "postfix") and node.value in ("++", "--", "&")) and said(node.parts[0]) == variable]
        return found + [(statement, value) for statement in unit.statements() for title, _, value in statement.names if title == variable and value is not None]

    def zero(self, unit, statement, node, seen=()):
        """True if a value is always 0"""
        node = bare(node)
        value = number_of(node)
        if value is not None or said(node) == "false":
            return not value
        if node.kind == "call":
            return node.parts[0].value in self.results
        if node.kind == "name":
            if (unit.name, node.value) in self.params:
                return True
            if node.value in locals_of(unit):
                # (put before the switch it is read in: what is asked of what it was made of is asked there)
                return all(value is not None and self.zero(unit, statement, value, seen) for _, value in self.puts(unit, node.value))
        if node.kind == "binary" and node.value == "!=" and number_of(node.parts[1]) == 0:
            inner = bare(node.parts[0])
            if inner.kind == "binary" and inner.value == "&" and number_of(inner.parts[1]):
                return self.without(unit, statement, inner.parts[0], number_of(inner.parts[1]))
        return False

    def show(self):
        """Stops at what is not so"""
        for name, param in sorted(self.params):
            unit = self.named[name]
            at = 1 + [one[2] for one in unit.function.params].index(param)
            if not self.calls.get(name):
                raise SystemExit(f"carry_bits: {name}: nothing calls it")
            for caller, statement, call in self.calls[name]:
                if not self.zero(caller, statement, call.parts[at]):
                    raise SystemExit(f"carry_bits: {name}: {caller.name} gives {said(call.parts[at])} for {param}")
        for name in sorted(self.results):
            for statement in self.named[name].statements():
                if statement.kind == "return" and not self.zero(self.named[name], statement, statement.expressions[0]):
                    raise SystemExit(f"carry_bits: {name} gives {said(statement.expressions[0])}")


def worked(node):
    """A sum with a 0 in it, without it"""
    node.parts = [worked(part) for part in node.parts]
    if node.kind == "paren" and node.parts[0].kind in ("number", "name", "paren"):
        return node.parts[0]
    if node.kind == "binary":
        one, other = map(number_of, node.parts)
        if node.value in ("<<", ">>") and one == 0:
            return zero_node()
        if node.value in ("|", "+", "^") and other == 0:
            return node.parts[0]
        if node.value in ("|", "+", "^") and one == 0:
            return node.parts[1]
    return node


def tidy(texts, prototypes, parts, opened, rules, report=print):
    """The program's C and prototypes ({entry: text}), changed; see plainer.py"""
    units = {key: Unit(text) for key, text in texts.items()}
    carried = Carried(list(units.values()), rules)
    carried.show()
    heads = 0
    for unit in units.values():
        gone = {param for name, param in carried.params if name == unit.name}
        reads = [node for statement in unit.statements() for top in tops(statement) for node in top.walk()
                 if node.kind == "call" and node.parts[0].value in carried.results | {name for name, _ in carried.params}]
        if not gone and not reads and unit.name not in carried.results:
            continue
        # (the variables that only ever had such a value)
        body, unit.changed = unit.function.body, True
        for title in locals_of(unit):
            puts = carried.puts(unit, title)
            used = any(node.kind == "name" and node.value == title for call in reads for part in call.parts[1:] for node in part.walk()) \
                or any(value is not None and bare(value).kind == "call" and bare(value).parts[0].value in carried.results for _, value in puts)
            if used and all(value is not None and (number_of(value) == 0 or said(value) == "false" or bare(value).kind in ("call", "binary")) for _, value in puts) \
                    and any(bare(value).kind in ("call", "binary") for _, value in puts):
                gone.add(title)
        changed(unit, body, gone, carried)
        old = unit.head.rstrip("\n").rsplit("\n", 1)[-1]
        new = old
        for param in unit.function.params:
            if (unit.name, param[2]) in carried.params:
                new = new.replace(f", bool {param[2]}", "").replace(f"bool {param[2]}, ", "")
        if unit.name in carried.results:
            new = new.replace("bool ", "void ", 1)
        if new != old:
            if not any(old + ";" in one for one in prototypes):
                raise SystemExit(f"carry_bits: {unit.name}: no prototype")
            unit.set_head(old + "\n", new + "\n")
            prototypes = [one.replace(old + ";", new + ";") for one in prototypes]
            heads += 1
    left = [f"{name}: {param}" for name, param in carried.params if any(node.kind == "name" and node.value == param
            for statement in carried.named[name].statements() for top in tops(statement) for node in top.walk())]
    if left or heads != len({name for name, _ in carried.params} | carried.results):
        raise SystemExit("carry_bits: still read: " + "; ".join(left))
    report(f"carry_bits:    {len(carried.params)} parameters and {len(carried.results)} results that were always 0 gone, in {sum(unit.changed for unit in units.values())} functions")
    return {key: units[key].text() if units[key].changed else text for key, text in texts.items()}, prototypes


def alone(node):
    one = Statement("expression", 0)
    one.expressions = [node]
    return one


def changed(unit, statements, gone, carried):
    """The statements with what is always 0 worked out"""
    def node_of(node):
        if node.kind == "name" and node.value in gone:
            return zero_node()
        name = node.parts[0].value if node.kind == "call" else None
        if name in carried.named:
            titles = [param[2] for param in carried.named[name].function.params]
            node.parts = [node.parts[0]] + [part for title, part in zip(titles, node.parts[1:]) if (name, title) not in carried.params]
        node.parts = [node_of(part) for part in node.parts]
        return node

    done = []
    for one in statements:
        if one.kind == "declare":
            one.names = [(title, stars, value and worked(node_of(value))) for title, stars, value in one.names if title not in gone]
            one.expressions = [value for _, _, value in one.names if value is not None]
            if one.names:
                done.append(one)
            continue
        top = one.expressions[0] if one.kind == "expression" else None
        if top is not None and top.kind == "assign" and said(top.parts[0]) in gone:
            value = bare(top.parts[1])
            if value.kind != "call":
                continue
            one.expressions = [value]
        if one.kind == "return" and one.expressions and unit.name in carried.results:
            value, one.expressions = bare(one.expressions[0]), []
            if value.kind == "call":
                done.append(alone(node_of(value)))
        elif one.kind == "return" and one.expressions and bare(one.expressions[0]).kind == "call" and bare(one.expressions[0]).parts[0].value in carried.results:
            done.append(alone(node_of(bare(one.expressions[0]))))
            one.expressions = [Expression("name", "false", [], 0, 0)]
        one.expressions = [worked(node_of(each)) for each in one.expressions]
        one.body, one.other = changed(unit, one.body, gone, carried), changed(unit, one.other, gone, carried)
        for inner in (one.body, one.other):
            braced(one, inner)
        done.append(one)
    if statements is unit.function.body and done and done[-1].kind == "return" and not done[-1].expressions:
        done.pop()
    if statements is unit.function.body:
        unit.function.body = done
    return done
