# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        requests.py
Description: a caller calls the function that does what it asks for, not one that looks up a number the caller has just put
Version:     0.1.0
Created:     30-12-2026
Modified:    30-12-2026
Author:      Sebastian Toyos

The original keeps some of its routines behind one entry: the caller puts which one it wants in a variable of the memory and
calls the entry, which jumps by it. In C that is a call of the function itself:

    ram.palette_request_kind = PALETTE_REQUEST_SETS;
    palette_request((0xF << 8) | 130);                      request_palette_sets((0xF << 8) | 130);

The game's rules (tools/plain_rules/requests.py) say which entries those are:
  ENTRIES  {the entry: the variable}

It is done where the program shows that nothing changes, and stops the pass where it does not:
  - the entry is only a switch on the variable, each case the call of a function with the entry's own parameters;
  - in every call of it the variable is put on the statement before, with a number (or before an "if" that has nothing but
    such a call at the start of each branch), and what is handed over reads neither the variable nor calls anything;
  - the variable has the same in it after as before: the function that is called puts it first. One that serves two numbers
    takes the number as its first parameter; one that something calls without the variable is written out there instead,
    as what it is without it.
"""
import copy

from .c_text import Expression, Statement
from .casts import Body, headers_of
from .copies import bare, number_of, said
from .direct import prototypes_without
from .fields import number
from .leftovers import Unit
from .literals import Declared
from .masks import MASK, masked
from .units import names_in


class NotSo(Exception):
    """What a rule says is not what the program has"""


def tops(statement):
    """The expressions of a statement alone"""
    return statement.expressions + [value for _, _, value in statement.names if value is not None]


def calls_of(statement, name):
    return [node for top in tops(statement) for node in top.walk() if node.kind == "call" and node.parts[0].value == name]


def put_of(statement, place):
    """What a statement puts in the place, or None"""
    if statement.kind != "expression":
        return None
    node = statement.expressions[0]
    return node.parts[1] if node.kind == "assign" and node.value == "=" and said(node.parts[0]) == place else None


def told(node):
    """A half of a word of numbers, worked out: "(0xF << 8) >> 8" is 0xF"""
    if node.kind == "binary" and node.value == ">>" and number_of(node.parts[1]) == 8:
        inner = bare(node.parts[0])
        if number_of(inner) is not None:
            return number(number_of(inner) >> 8)
        if inner.kind == "binary" and inner.value == "<<" and number_of(inner.parts[1]) == 8 and (number_of(inner.parts[0]) or 0x100) < 0x100:
            return bare(inner.parts[0])
    return node


class Entry:
    """One entry: what each number of its variable goes to"""

    def __init__(self, unit, place, units, bodies):
        self.unit, self.place, self.units, self.bodies = unit, place, units, bodies
        self.params = [param[2] for param in unit.function.params]
        self.goes, self.used, self.asked = {}, {}, {}       # ('asked': {id of a call: (the call, what was put for it)})
        body, locals_ = list(unit.function.body), {}
        # (a part of a parameter in a variable of its own, first)
        while body and (body[0].kind == "declare" or body[0].kind == "expression" and body[0].expressions[0].kind == "assign"):
            one = body.pop(0)
            if one.kind == "declare":
                if any(value is not None and number_of(value) != 0 for _, _, value in one.names):
                    raise NotSo("a variable of its own")
                continue
            target, value = one.expressions[0].parts
            if target.kind != "name" or target.value in locals_ or any(node.kind in ("call", "assign", "postfix", "member") for node in value.walk()):
                raise NotSo(f"it does something before: {said(one.expressions[0])}")
            locals_[target.value] = value
        switch = body[0] if body else unit.function.body[0]
        what = switch.expressions[0] if switch.kind == "switch" else None
        self.mask = 0xFF if what is None or masked(what) is None else MASK
        if what is None or said(masked(what) or what) != place or len(body) > 2:
            raise NotSo("it is not only a switch on its variable")
        waiting = []
        for one in switch.body[0].body:
            if one.kind == "case":
                waiting.append(self.value(unit, one.expressions[0]))
                continue
            call = bare(one.expressions[0]) if one.kind == "return" and one.expressions else None
            if not waiting or call is None or call.kind != "call" or call.parts[0].value not in units:
                raise NotSo(f"a case is not the call of a function: {waiting}")
            call.parts = [call.parts[0]] + [self.filled(part, locals_) for part in call.parts[1:]]
            self.goes.update(dict.fromkeys(waiting, call))
            waiting = []

    def value(self, unit, node):
        value = self.bodies[unit.name].value(node)
        if value is None or value.low != value.high:
            raise NotSo(f"{unit.name}: not a number: {said(node)}")
        return value.low

    def asks(self, unit, statement, put):
        """The call of the entry in a statement, as the call of what it goes to"""
        call, = calls_of(statement, self.unit.name)
        given = dict(zip(self.params, call.parts[1:]))
        for part in call.parts[1:]:
            if any(node.kind in ("call", "assign", "postfix") or said(node) == self.place for node in part.walk()):
                raise NotSo(f"{unit.name}: what is handed over is not plain: {said(part)}")
        goes = self.goes.get(self.value(unit, put) & self.mask)
        if goes is None:
            raise NotSo(f"{unit.name}: no case for {said(put)}")
        self.used.setdefault(goes.parts[0].value, {})[said(put)] = put
        call.parts = [goes.parts[0]] + [told(self.filled(part, given)) for part in copy.deepcopy(goes.parts[1:])]
        self.asked[id(call)] = call, put

    def filled(self, node, given):
        if node.kind == "name" and node.value in given:
            return copy.deepcopy(given[node.value])
        node.parts = [self.filled(part, given) for part in node.parts]
        return node

    def just_put(self, unit, done, one):
        """What the variable is given for a call, by the statement before (or before others that only work a value out), out of 'done'"""
        for at in range(len(done) - 1, -1, -1):
            put = put_of(done[at], self.place)
            if put is not None:
                del done[at]
                return put
            plain = done[at].kind == "expression" and bare(done[at].expressions[0]).kind == "assign"
            if not plain or any(node.kind in ("call", "postfix") or said(node) == self.place for node in done[at].expressions[0].walk()):
                break
        raise NotSo(f"{unit.name}: the variable is not put just before: {said(one.expressions[0])}")

    def lists(self, unit, statements):
        """The statements with each call of the entry changed, and what puts the variable for it gone"""
        done = []
        for at, one in enumerate(statements):
            if calls_of(one, self.unit.name):
                self.asks(unit, one, self.just_put(unit, done, one))
            elif one.kind == "if" and one.other and all(calls_of(part[0], self.unit.name) for part in map(self.inner, (one.body, one.other)) if part):
                put = self.just_put(unit, done, one)
                if any(node.kind in ("call", "assign", "postfix") for node in one.expressions[0].walk()):
                    raise NotSo(f"{unit.name}: more than a test: if ({said(one.expressions[0])})")
                for part in (one.body, one.other):
                    self.asks(unit, self.inner(part)[0], copy.deepcopy(put))
                    for rest in self.inner(part)[1:]:
                        self.lists(unit, [rest])
            else:
                one.body, one.other = self.lists(unit, one.body), self.lists(unit, one.other)
            done.append(one)
        return done

    @staticmethod
    def inner(part):
        return part[0].body if part and part[0].kind == "block" else part


def statement_of(node):
    one = Statement("expression", 0)
    one.expressions = [node]
    return one


def written_out(unit, called):
    """The call of 'called', the last thing 'unit' does on that way, as its statements"""
    def visit(statements):
        done, at = [], 0
        while at < len(statements):
            one = statements[at]
            at += 1
            node = bare(one.expressions[0]) if one.kind == "expression" else None
            if node is not None and node.kind == "call" and node.parts[0].value == called.name:
                if at >= len(statements) or statements[at].kind != "return" or statements[at].expressions:
                    raise NotSo(f"{unit.name}: it does not end with {called.name}")
                given = dict(zip([param[2] for param in called.function.params], node.parts[1:]))
                done += inlined(called, given)
                continue
            one.body, one.other = visit(one.body), visit(one.other)
            done.append(one)
        return done

    def inlined(called, given):
        params = {param[2]: param for param in unit.function.params}
        found = []
        for one in copy.deepcopy(called.function.body):
            if one.kind == "return":
                continue
            for name, value in given.items():
                one = replaced(one, name, value)
            if one.kind == "declare":
                (variable, _, value), = one.names
                if variable in params and (value is None or number_of(value) == 0 or said(value) == "NULL"):
                    continue
                if variable in params:
                    # (the parameter is done with here: nothing after reads it)
                    found.append(statement_of(Expression("assign", "=", [Expression("name", variable, [], 0, 0), value], 0, 0)))
                    continue
            found.append(one)
        return found

    def replaced(one, name, value):
        def node_of(node):
            if node.kind == "name" and node.value == name:
                return copy.deepcopy(value)
            node.parts = [node_of(part) for part in node.parts]
            return node
        one.expressions = [node_of(top) for top in one.expressions]
        one.names = [(variable, stars, inner and node_of(inner)) for variable, stars, inner in one.names]
        one.body = [replaced(inner, name, value) for inner in one.body]
        one.other = [replaced(inner, name, value) for inner in one.other]
        return one
    unit.function.body = visit(unit.function.body)


def new_line(unit, old, new, prototypes):
    unit.set_head(old + "\n", new + "\n")
    if not any(old + ";" in one for one in prototypes):
        raise NotSo(f"{unit.name}: no prototype")
    return [one.replace(old + ";", new + ";") for one in prototypes]


def tidy(texts, prototypes, parts, opened, rules, report=print):
    """The program's C and prototypes ({entry: text}), changed; see plainer.py"""
    headers = headers_of(parts, opened, prototypes, rules)
    types = Declared(headers, rules)
    for one, value in names_in(headers).items():
        types.macros.setdefault(one, (None, str(value)))
    units = {key: Unit(text) for key, text in texts.items()}
    named = {unit.name: unit for unit in units.values()}
    for unit in units.values():
        types.add(unit.function)
    bodies = {name: Body(unit, types) for name, unit in named.items()}
    gone, count, lines = set(), 0, []
    for name, place in rules["ENTRIES"].items():
        try:
            entry = Entry(named[name], place, named, bodies)
            for unit in units.values():
                if unit is not entry.unit and any(calls_of(one, name) for one in unit.statements()):
                    unit.function.body = entry.lists(unit, unit.function.body)
                    unit.changed = True
            for called, puts in entry.used.items():
                unit = named[called]
                first = Expression("assign", "=", [place_node(place), next(iter(puts.values()))], 0, 0)
                if len(puts) > 1:
                    first.parts[1] = Expression("name", "kind", [], 0, 0)
                    if any(variable == "kind" for one in unit.statements() for variable, _, _ in one.names):
                        raise NotSo(f"{called}: it has a 'kind' of its own")
                    old = unit.head.rstrip("\n").rsplit("\n", 1)[-1]
                    prototypes = new_line(unit, old, old.replace("(", "(uint8_t kind, ", 1), prototypes)
                for other in units.values():
                    for one in list(other.statements()):
                        for call in calls_of(one, called):
                            if id(call) in entry.asked:
                                if len(puts) > 1:
                                    call.parts.insert(1, entry.asked[id(call)][1])
                            elif other is not entry.unit:
                                written_out(other, unit)
                                other.changed = True
                                lines.append(f"{called} written out in {other.name}")
                                break
                body = unit.function.body
                body.insert(next((at for at, one in enumerate(body) if one.kind != "declare"), len(body)), statement_of(first))
                unit.changed = True
            gone.add(name)
            count += len(entry.asked)
        except NotSo as error:
            raise SystemExit(f"requests: {name}: {error}") from None
    report(f"requests:   {count} calls of {len(gone)} entry go to the function they ask for" + "".join(f"; {line}" for line in lines))
    return ({key: units[key].text() if units[key].changed else text for key, text in texts.items() if units[key].name not in gone},
            prototypes_without(prototypes, gone))


def place_node(place):
    base, field = place.split(".")
    return Expression("member", "." + field, [Expression("name", base, [], 0, 0)], 0, 0)
