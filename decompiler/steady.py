# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        steady.py
Description: what a routine gives back as it was given it: a value, not a pointer to its caller's variable nor a result
Version:     0.1.0
Created:     30-12-2026
Modified:    30-12-2026
Author:      Sebastian Toyos

A part of demand.py's step. A routine that saves a register, uses it and puts it back hands back what it was given, and so
does every one that calls it: "void story_actor_wait(struct object **p_object)" leaves in *p_object, on every way out, what
was there. Same follows, in each function, which variables hold the same value; from it, for the whole program at once:

  a pointer to a caller's variable whose value is, whenever the function ends, the one it began with, is that value;
  a result that is always one of the parameters is none: the caller has it; nor is a pointer to what one of them was;
  "x = y;" where x holds that already goes, and so does a comparison of two numbers with what it never does;
  an if that asks for a flag (a uint32_t) which is 0 there, or is not, by whatever way the program comes, goes one way only.

Where a call is given one variable twice, the two pointers are left as they are, there and in what it calls.
"""
import copy
import re

from . import copies
from .c_text import Expression, Statement
from .copies import bare, block_of

ENDS = {"unreachable", "invalid_jump"}


NUMBER = "number"                              # a value that is this number, wherever the function is called from
FLAG = ("uint32_t", 0)                         # the type of what is 0 or not, a CPU's flag or what a routine says with one


def number(value):
    return isinstance(value, tuple) and value[0] == NUMBER


def name_of(name):
    return Expression("name", name, [], 0, 0)


# ---- numbers compared with numbers ----

COMPARE = {"==": lambda a, b: a == b, "!=": lambda a, b: a != b}


def settle(node):
    """'node' with every comparison of two numbers worked out"""
    node.parts = [settle(part) for part in node.parts]
    if node.kind == "binary" and node.value in COMPARE:
        found = [copies.number_of(bare(part)) for part in node.parts]
        if None not in found:
            return Expression("number", "1u" if COMPARE[node.value](*found) else "0u", [], 0, 0)
    return node


def settled(unit):
    """True if something of the function was: and the way an if never goes is gone"""
    before = unit.text()

    def turn(statements):
        done = []
        for statement in statements:
            statement.expressions = [settle(node) for node in statement.expressions]
            statement.names = [(name, stars, None if value is None else settle(value))
                               for name, stars, value in statement.names]
            statement.body, statement.other = turn(statement.body), turn(statement.other)
            if statement.kind == "if" and copies.number_of(bare(statement.expressions[0])) is not None:
                taken = statement.body if copies.number_of(bare(statement.expressions[0])) else statement.other
                done += taken[0].body if len(taken) == 1 and taken[0].kind == "block" else taken
                continue
            done.append(statement)
        return done
    if not any(statement.kind == "if" and copies.number_of(bare(statement.expressions[0])) is not None
               or any(node.kind == "binary" and node.value in COMPARE
                      and all(copies.number_of(bare(part)) is not None for part in node.parts)
                      for one in statement.expressions for node in one.walk()) for statement in unit.statements()):
        return False
    unit.function.body = turn(unit.function.body)
    for statement in unit.statements():
        if statement.kind in ("if", "while", "do", "for") and not statement.body:
            statement.body = [block_of([])]
    return unit.text() != before


# ---- which variables hold the same ----

class Same:
    """One function, forwards: a state is {variable ("*p_x" where p_x points at a caller's): what value it holds}, one name
    of a value for the variables that hold the same; ("in", place) is what the parameter in that place was given"""

    def __init__(self, whole, function, mark=None, numbers=None):
        self.whole, self.function, self.mark, self.numbers = whole, function, mark, numbers
        self.ends, self.results = [], []
        self.first = {}                        # the assignment each declaration with a value is

    def run(self):
        function = self.function
        state = {("*" + name if out else name): ("in", place) for place, (name, out) in enumerate(function.params)}
        if self.numbers is not None:
            for place, (name, out) in enumerate(function.params):
                value = self.numbers.entry.get((function.name, place))
                if number(value):
                    state["*" + name if out else name] = value
        for name in self.whole.loose[function.name]:
            state.pop(name, None)
        state = self.sequence(function.unit.function.body, state, [], [])
        if state is not None:
            self.ends.append(state)
        return self

    # ---- the states ----

    @staticmethod
    def merge(*states):
        states = [state for state in states if state is not None]
        if not states:
            return None
        return {name: value for name, value in states[0].items() if all(one.get(name) == value for one in states[1:])}

    def new(self, state, name, value):
        """'name' holds a value of its own from here: the one of the place 'value' in the C"""
        for other in [one for one, had in state.items() if had == value]:
            del state[other]
        state.pop(name, None)
        if name not in self.whole.loose[self.function.name]:
            state[name] = value

    def variable(self, node):
        node = bare(node)
        if node.kind == "name" and node.value in self.function.locals:
            return node.value
        if node.kind == "unary" and node.value == "*" and bare(node.parts[0]).kind == "name" \
                and bare(node.parts[0]).value in self.function.outs:
            return "*" + bare(node.parts[0]).value
        return None

    def value(self, node, state):
        """The value 'node' has, if it is a variable's or a call's that gives back what it is given; None"""
        name = self.variable(node)
        if name is not None:
            return state.get(name)
        node = bare(node)
        if self.numbers is not None:
            if node.kind == "number":
                value = copies.number_of(node)
                return (NUMBER, value) if value is not None and 0 <= value < 256 else None
            if node.kind == "call" and node.parts[0].kind == "name":
                value = self.numbers.left.get((node.parts[0].value, "result"))
                return value if number(value) else None
            return None
        if node.kind == "call" and node.parts[0].kind == "name" and node.parts[0].value in self.whole.back:
            return self.value(node.parts[1 + self.whole.back[node.parts[0].value]], state)
        return None

    def type_of(self, node):
        name = self.variable(node)
        if name is not None:
            return self.function.types[name]
        return self.whole.functions[bare(node).parts[0].value].gives

    # ---- expressions ----

    def expression(self, node, state):
        """The state after 'node' runs; None where it does not come back"""
        kind = node.kind
        if state is None or kind in ("number", "text", "string", "name"):
            return state
        if kind == "assign":
            target = self.variable(node.parts[0])
            if target is None:
                return self.expression(node.parts[1], self.expression(node.parts[0], state))
            had = state.get(target)
            value = self.value(node.parts[1], state) if node.value == "=" else None
            if value is not None and not number(value) and self.type_of(node.parts[1]) != self.function.types[target]:
                value = None
            state = self.expression(node.parts[1], state)
            if state is None:
                return None
            if self.mark is not None and self.numbers is None:
                self.mark[id(node)] = self.mark.get(id(node), True) and value is not None and value == state.get(target)
            source = self.variable(node.parts[1]) if node.value == "=" else None
            if value is None and source is not None and self.type_of(node.parts[1]) == self.function.types[target] \
                    and source not in self.whole.loose[self.function.name] and source != target:
                self.new(state, source, id(node))
                value = id(node)
            if value is None:
                self.new(state, target, id(node))
            elif value != had or state.get(target) != value:
                state.pop(target, None)
                if target not in self.whole.loose[self.function.name]:
                    state[target] = value
            return state
        if kind in ("postfix", "unary") and node.value in ("++", "--"):
            target = self.variable(node.parts[0])
            if target is None:
                return self.expression(node.parts[0], state)
            self.new(state, target, id(node))
            return state
        if kind == "call":
            return self.call(node, state)
        if kind == "binary" and node.value in ("&&", "||"):
            state = self.expression(node.parts[0], state)
            return None if state is None else self.merge(dict(state), self.expression(node.parts[1], dict(state)))
        if kind == "ternary":
            state = self.expression(node.parts[0], state)
            return None if state is None else self.merge(self.expression(node.parts[1], dict(state)),
                                                         self.expression(node.parts[2], dict(state)))
        for part in node.parts:
            state = self.expression(part, state)
        return state

    def call(self, node, state):
        name = node.parts[0].value if node.parts[0].kind == "name" else None
        for part in node.parts[1:]:
            state = self.expression(part, state)
        if name in ENDS or state is None:
            return None
        called = self.whole.functions.get(name)
        if self.numbers is not None and called is not None:
            self.numbers.enter(name, [
                self.value(part, state) if not called.params[place][1] else state.get(self.pointed(part))
                for place, part in enumerate(node.parts[1:])], self.function.name)
            if name not in self.numbers.ended:
                return None                    # (nothing says yet that it comes back)
        for place, part in enumerate(node.parts[1:]):
            given = self.pointed(part)
            if given is not None and not (called is not None and (name, place) in self.whole.steady):
                self.new(state, given, (id(node), place))
                value = None if self.numbers is None else self.numbers.left.get((name, place))
                if number(value) and given not in self.whole.loose[self.function.name]:
                    state[given] = value
        return state

    def pointed(self, part):
        inner = bare(part)
        return self.variable(inner.parts[0]) if inner.kind == "unary" and inner.value == "&" else \
            "*" + inner.value if inner.kind == "name" and inner.value in self.function.outs else None

    def test(self, node, state):
        """(the state where a condition holds, where it does not): None where it never goes that way"""
        inner, zero = bare(node), False
        while True:
            if inner.kind == "unary" and inner.value == "!":
                inner, zero = bare(inner.parts[0]), not zero
            elif inner.kind == "binary" and inner.value in ("==", "!=") and copies.number_of(bare(inner.parts[1])) == 0:
                inner, zero = bare(inner.parts[0]), zero != (inner.value == "==")
            else:
                break
        name = self.variable(inner)
        if self.numbers is None or name is None:
            state = self.expression(node, state)
            return (None, None) if state is None else (dict(state), dict(state))
        value, holds = state.get(name), {}
        for way in (True, False):              # (where the variable is not 0, and where it is)
            holds[way] = None if number(value) and bool(value[1]) != way else dict(state)
        if holds[False] is not None and name not in self.whole.loose[self.function.name]:
            holds[False][name] = (NUMBER, 0)
        if self.mark is not None and self.function.types[name] == FLAG:
            self.mark.setdefault(id(node), set()).update(way != zero for way in holds if holds[way] is not None)
        return holds[not zero], holds[zero]

    # ---- the statements ----

    def sequence(self, statements, state, breaks, continues):
        for statement in statements:
            state = self.statement(statement, state, breaks, continues)
        return state

    def statement(self, statement, state, breaks, continues):
        kind, nodes = statement.kind, statement.expressions
        if kind == "switch":
            if state is None:
                return None
            state = self.expression(nodes[0], state)
            start, left, default = state, [], False
            now = None
            for inner in statement.body[0].body:
                if inner.kind == "case":
                    now = self.merge(now, None if start is None else dict(start))
                    default = default or not inner.expressions
                else:
                    now = self.statement(inner, now, left, continues)
            return self.merge(now, *left, *([] if default else [start]))
        if kind == "case" or state is None and kind not in ("while", "do", "for"):
            return state
        if state is None:
            return None
        if kind == "expression":
            return self.expression(nodes[0], state)
        if kind == "declare":
            for name, _, value in statement.names:
                if value is None:
                    state.pop(name, None)
                    continue
                first = self.first.setdefault(name, Expression("assign", "=", [name_of(name), value], 0, 0))
                state = self.expression(first, state)
            return state
        if kind == "return":
            if nodes:
                value = self.value(nodes[0], state)
                if value is not None and not number(value) and self.type_of(nodes[0]) != self.function.gives:
                    value = None
                state = self.expression(nodes[0], state)
                if state is None:
                    return None
                self.results.append(value)
            self.ends.append(state)
            return None
        if kind == "block":
            return self.sequence(statement.body, state, breaks, continues)
        if kind == "if":
            holds, other = self.test(nodes[0], state)
            return self.merge(self.sequence(statement.body, holds, breaks, continues),
                              self.sequence(statement.other, other, breaks, continues))
        if kind == "for":
            for first in statement.other:
                state = self.statement(first, state, [], [])
        if kind in ("while", "do", "for"):
            endless = kind != "for" and copies.number_of(bare(nodes[0])) or kind == "for" and not nodes
            while True:
                left, again = [], []
                ends, results = len(self.ends), len(self.results)
                now = dict(state)
                out = []
                if kind != "do" and nodes:
                    now = self.expression(nodes[0], now)
                    out = [] if endless or now is None else [dict(now)]
                now = self.merge(self.sequence(statement.body, now, left, again), *again)
                if kind == "do":
                    now = self.expression(nodes[0], now)
                    out = [] if endless or now is None else [dict(now)]
                elif kind == "for" and len(nodes) > 1:
                    now = self.expression(nodes[1], now)
                start = self.merge(state, now)
                if start == state:
                    return self.merge(*out, *left)
                state = start
                del self.ends[ends:], self.results[results:]
        if kind == "jump" and statement.value in ("break", "continue"):
            (breaks if statement.value == "break" else continues).append(state)
            return None
        raise SystemExit(f"STEADY: a {kind} is not followed")


class Whole:
    """The program: 'steady' has (function, place) for a pointer whose value is, when the function ends, the one it began
    with; 'back' {function: the place of the parameter its result always is}"""

    def __init__(self, program, given):
        self.functions = program.functions
        self.loose = {name: set(function.loose) for name, function in self.functions.items()}
        self.back = {}
        while True:
            self.steady = {(name, place) for name, function in self.functions.items() if name not in given
                           for place, (one, out) in enumerate(function.params) if out and "*" + one not in self.loose[name]}
            self.found = {}
            pending = set(self.functions)
            while pending:
                gone = set()
                for name in pending:
                    function = self.functions[name]
                    self.found[name] = run = Same(self, function).run()
                    for place, (one, out) in enumerate(function.params):
                        if (name, place) in self.steady and any(state.get("*" + one) != ("in", place) for state in run.ends):
                            gone.add((name, place))
                self.steady -= gone
                pending = {caller for name, _ in gone for caller in program.callers[name]}
            back = {name: run.results[0][1] for name, run in self.found.items()
                    if name not in given and run.results and self.functions[name].result
                    and isinstance(run.results[0], tuple) and run.results[0][0] == "in" and len(set(run.results)) == 1
                    and not self.functions[name].params[run.results[0][1]][1]}
            if back == self.back:
                # (the pointers whose variable ends with what a parameter was: {(function, place): that parameter's place})
                self.echo = {}
                for name, run in self.found.items():
                    params = self.functions[name].params
                    for place, (one, out) in enumerate(params):
                        ends = {state.get("*" + one) for state in run.ends}
                        source = ends.pop() if len(ends) == 1 else None
                        if out and name not in given and "*" + one not in self.loose[name] and isinstance(source, tuple) \
                                and source[0] == "in" and source[1] != place and not params[source[1]][1]:
                            self.echo[name, place] = source[1]
                return
            self.back = back


class Numbers:
    """What is a number, always: a parameter ('entry': by every call of the function), what a pointer's variable holds when
    the function ends and its result ('left'). It starts with the functions the runtime calls and goes where they go"""

    def __init__(self, whole, program, given):
        self.whole, self.entry, self.left, self.ended = whole, {}, {}, set()
        self.callers = {name: set() for name in program.functions}
        starts = [name for name in program.functions if name in given or not program.callers[name]]
        self.pending, self.seen = [], set()
        for name in starts:
            self.enter(name, [None] * len(program.functions[name].params), None)
        while self.pending:
            name = self.pending.pop()
            function = program.functions[name]
            run = Same(whole, function, None, self).run()
            if not run.ends:
                continue
            found = {place: self.one([state.get("*" + one) for state in run.ends])
                     for place, (one, out) in enumerate(function.params) if out}
            found["result"] = self.one(run.results)
            if name not in self.ended or any(self.left[name, what] != value for what, value in found.items()):
                self.ended.add(name)
                self.left.update({(name, what): value for what, value in found.items()})
                self.pending += [one for one in self.callers[name] if one not in self.pending]

    @staticmethod
    def one(values):
        return values[0] if values and number(values[0]) and all(value == values[0] for value in values) else None

    def enter(self, name, values, caller):
        if caller is not None:
            self.callers[name].add(caller)
        changed = name not in self.seen
        for place, value in enumerate(values):
            value = value if number(value) else None
            if name not in self.seen:
                self.entry[name, place] = value
            elif self.entry[name, place] is not None and self.entry[name, place] != value:
                self.entry[name, place] = None
                changed = True
        self.seen.add(name)
        if changed and name not in self.pending:
            self.pending.append(name)


def told(whole, program, given, count):
    """The functions where an if asks for a flag that is always, or never, 0 there: it goes one way only"""
    numbers, changed = Numbers(whole, program, given), set()
    for name in numbers.seen:
        function, mark = program.functions[name], {}
        Same(whole, function, mark, numbers).run()
        for statement in function.unit.statements():
            if statement.kind == "if" and len(mark.get(id(statement.expressions[0]), ())) == 1:
                way, = mark[id(statement.expressions[0])]
                statement.expressions[0] = Expression("number", "1u" if way else "0u", [], 0, 0)
                changed.add(name)
                count["told"].append(name)
        if name in changed:
            settled(function.unit)
            function.unit.tidy()
    return changed


# ---- the C ----

def steady_step(program, given, prototypes, new_line, count):
    """One round: ([what changed], the prototypes)"""
    whole = Whole(program, given)
    functions, changed = program.functions, set()

    # "x = y;" that says nothing
    for name, function in functions.items():
        mark = {}
        Same(whole, function, mark).run()
        gone = {id(statement) for statement in function.unit.statements() if statement.kind == "expression"
                and bare(statement.expressions[0]).kind == "assign" and mark.get(id(bare(statement.expressions[0])))
                and bare(bare(statement.expressions[0]).parts[1]).kind != "call"}
        if gone:
            function.unit.tidy(gone)
            changed.add(name)

    # the results that are a parameter
    sites = {name: [] for name in whole.back}
    for name, function in functions.items():
        for statement in function.unit.statements():
            for node in statement.expressions:
                for part in node.walk():
                    if part.kind == "call" and part.parts[0].kind == "name" and part.parts[0].value in sites:
                        sites[part.parts[0].value].append((name, statement, node, part))

    def fits(called, name, statement, node, part):
        inner = bare(node)
        given_to = bare(part.parts[1 + whole.back[called]])
        run = Same(whole, functions[name])
        variable = run.variable(given_to)
        if statement.kind == "expression" and inner is part:
            return True
        if variable is None or any(one.kind == "unary" and one.value == "&" and run.variable(one.parts[0]) == variable
                                   or one.kind == "name" and "*" + one.value == variable for one in part.parts[1:]):
            return False
        return statement.kind == "return" and inner is part or statement.kind == "expression" and inner.kind == "assign" \
            and inner.value == "=" and bare(inner.parts[1]) is part
    void = {name for name, some in sites.items() if all(fits(name, *site) for site in some)}
    if void:
        for name, function in functions.items():
            if not any(one == name for called in void for one, *_ in sites[called]) and name not in void:
                continue
            changed.add(name)
            run = Same(whole, function)

            def turn(statements, ends=False):
                done = []
                for statement in statements:
                    statement.body, statement.other = turn(statement.body), turn(statement.other)
                    inner = bare(statement.expressions[0]) if statement.expressions else None
                    call = None if inner is None else inner if inner.kind == "call" else \
                        bare(inner.parts[1]) if inner.kind == "assign" and statement.kind == "expression" else None
                    if call is not None and call.kind == "call" and call.parts[0].kind == "name" \
                            and call.parts[0].value in void and statement.kind in ("return", "expression"):
                        first = Statement("expression", 0)
                        first.expressions = [call]
                        done.append(first)
                        source = bare(call.parts[1 + whole.back[call.parts[0].value]])
                        if statement.kind == "return":
                            statement.expressions = [Expression(source.kind, source.value, list(source.parts), 0, 0)]
                        elif inner.kind == "assign" and run.variable(inner.parts[0]) != run.variable(source):
                            inner.parts[1] = Expression(source.kind, source.value, list(source.parts), 0, 0)
                        else:
                            continue
                    if statement.kind == "return" and name in void:
                        # (what it gives back is another's result, which stays one: the call is for what it does)
                        if statement.expressions and any(part.kind == "call" for part in statement.expressions[0].walk()):
                            first = Statement("expression", 0)
                            first.expressions = [bare(statement.expressions[0])]
                            done.append(first)
                        statement.expressions = []
                    done.append(statement)
                return done

            def blocks(statements):
                """(what was one statement of an if is two now)"""
                for statement in statements:
                    if statement.kind in ("if", "while", "do", "for"):
                        if len(statement.body) > 1:
                            statement.body = [block_of(statement.body)]
                        if len(statement.other) > 1 and statement.kind == "if":
                            statement.other = [block_of(statement.other)]
                    blocks(statement.body)
                    blocks(statement.other)
            body = turn(function.unit.function.body)
            if name in void and body and body[-1].kind == "return":
                body.pop()
            blocks(body)
            function.unit.function.body = body
            if name in void:
                prototypes = new_line(function.unit, prototypes, set(), True)
                function.unit.function.type, function.unit.function.stars = "void", 0
                count["back"] += 1

    # a pointer whose variable is left with what another parameter was: the caller has it
    for (called, place), source in whole.echo.items():
        if called not in changed and same_as(functions, called, place, source, changed):
            prototypes = new_line(functions[called].unit, prototypes, {place}, False)
            del functions[called].unit.function.params[place]
            count["back"] += 1
            for name in changed:
                functions[name].unit.changed = True
            return changed, prototypes

    # the pointers whose value is not changed
    if whole.steady:
        for name, function in functions.items():
            for statement in function.unit.statements():
                for node in statement.expressions:
                    for part in node.walk():
                        if part.kind != "call" or part.parts[0].kind != "name":
                            continue
                        for place, one in enumerate(part.parts[1:]):
                            if (part.parts[0].value, place) not in whole.steady:
                                continue
                            inner = bare(one)
                            part.parts[1 + place] = inner.parts[0] if inner.kind == "unary" else \
                                Expression("unary", "*", [name_of(inner.value)], 0, 0)
                            changed.add(name)
        for name, function in functions.items():
            places = [place for place in range(len(function.params)) if (name, place) in whole.steady]
            if places:
                prototypes = by_value(function, places, prototypes)
                changed.add(name)
                count["steady"] += len(places)
    for name in changed:
        functions[name].unit.changed = True
    return changed, prototypes


def same_as(functions, called, place, source, changed):
    """The function without the pointer in 'place', which leaves in its variable the parameter in 'source': its callers give
    the variable that value. False, and nothing done, where some caller or the function itself cannot be written so"""
    unit = functions[called].unit
    pointer = unit.function.params[place][2]

    def writes(statement):
        node = bare(statement.expressions[0]) if statement.kind == "expression" else None
        if node is None or node.kind != "assign" or node.value != "=":
            return False
        target = bare(node.parts[0])
        return target.kind == "unary" and target.value == "*" and bare(target.parts[0]).kind == "name" \
            and bare(target.parts[0]).value == pointer and plain(node.parts[1], pointer)

    def plain(node, *names):
        return all(part.kind in ("name", "number", "paren", "cast", "binary", "member", "unary") and part.value not in ("++", "--", "&")
                   and not (part.kind == "name" and part.value in names) for part in node.walk())
    for statement in unit.statements():
        if not writes(statement) and any(part.kind == "name" and part.value == pointer
                                         for node in statement.expressions for part in node.walk()):
            return False
    sites = []
    for name, function in functions.items():
        for statement in function.unit.statements():
            for node in statement.expressions:
                for part in node.walk():
                    if part.kind != "call" or part.parts[0].kind != "name" or part.parts[0].value != called:
                        continue
                    one, value = bare(part.parts[1 + place]), bare(part.parts[1 + source])
                    if one.kind != "unary" or one.value != "&" or bare(one.parts[0]).kind != "name":
                        return False
                    variable = bare(one.parts[0]).value
                    needed = not variable.startswith("ignored") and not (value.kind == "name" and value.value == variable)
                    others = [other for at, other in enumerate(part.parts[1:]) if at != place]
                    if needed and (statement.kind != "expression" or bare(node) is not part or not plain(value, variable) or any(
                            inner.kind == "name" and inner.value == variable for other in others for inner in other.walk())):
                        return False
                    sites.append((name, statement, part, variable if needed else None))
    before = {id(statement): (variable, bare(part.parts[1 + source])) for _, statement, part, variable in sites if variable}

    def with_value(statements):
        done = []
        for statement in statements:
            statement.body, statement.other = with_value(statement.body), with_value(statement.other)
            if statement.kind in ("if", "while", "do", "for"):
                if len(statement.body) > 1:
                    statement.body = [block_of(statement.body)]
                if len(statement.other) > 1 and statement.kind == "if":
                    statement.other = [block_of(statement.other)]
            if id(statement) in before:
                variable, value = before[id(statement)]
                first = Statement("expression", 0)
                first.expressions = [Expression("assign", "=", [name_of(variable), copy.deepcopy(value)], 0, 0)]
                done.append(first)
            done.append(statement)
        return done
    for name in {name for name, _, _, variable in sites if variable}:
        functions[name].unit.function.body = with_value(functions[name].unit.function.body)
    for name, _, part, _ in sites:
        del part.parts[1 + place]
        changed.add(name)

    def without(statements):
        for statement in statements:
            statement.body, statement.other = without(statement.body), without(statement.other)
        return [statement for statement in statements if not writes(statement)]
    unit.function.body = without(unit.function.body)
    changed.add(called)
    return True


def by_value(function, places, prototypes):
    """The pointers in those places are what they point at"""
    unit = function.unit
    old = unit.head.rstrip("\n").rsplit("\n", 1)[-1]
    words = re.match(r"^(.*)\(([^()]*)\)$", old)[2].split(", ")
    for place in places:
        kind, stars, name, *rest = unit.function.params[place]
        names = {one: statement for statement in unit.statements() if statement.kind == "declare"
                 for one, _, _ in statement.names}
        new = re.sub(r"^p_", "", name)
        taken = {one[2] for at, one in enumerate(unit.function.params) if at != place}
        joined = new in names and new not in taken and joins(unit, name, new, kind, stars)
        if not joined:
            while new in names or new in taken:
                new += "_2"
        for statement in unit.statements():
            statement.expressions = [value_for(node, name, new) for node in statement.expressions]
            statement.names = [(one, count, None if value is None else value_for(value, name, new))
                               for one, count, value in statement.names if not (joined and one == new)]
        unit.function.body = without_empty(unit.function.body, joined and new)
        unit.function.params[place] = (kind, stars - 1, new, *rest)
        words[place] = f"{kind} {'*' * (stars - 1)}{new}"
    line = re.match(r"^(.*)\(", old)[1] + f"({', '.join(words)})"
    unit.set_head(old + "\n", line + "\n")
    if not any(old + ";" in one for one in prototypes):
        raise SystemExit(f"STEADY: {unit.name}: no prototype")
    return [one.replace(old + ";", line + ";") for one in prototypes]


def without_empty(statements, joined):
    done = []
    for statement in statements:
        if statement.kind == "declare":
            if not statement.names:
                continue
            statement.expressions = [value for _, _, value in statement.names if value is not None]
        if statement.kind == "expression" and joined:
            node = bare(statement.expressions[0])
            if node.kind == "assign" and node.value == "=" and all(bare(part).kind == "name" and bare(part).value == joined
                                                                   for part in node.parts):
                continue
        done.append(statement)
    return done


def joins(unit, pointer, local, kind, stars):
    """True if the function's variable 'local' is only what "*pointer" holds ("struct object *object = *p_object;"), and one
    of the two never changes: they are one"""
    first = [(statement, one) for statement in unit.statements() if statement.kind == "declare"
             for one in statement.names if one[0] == local]
    if len(first) != 1 or first[0][0].type != kind or first[0][1][1] != stars - 1 or first[0][1][2] is None:
        return False

    def is_pointed(node):
        node = bare(node)
        return node.kind == "unary" and node.value == "*" and bare(node.parts[0]).kind == "name" \
            and bare(node.parts[0]).value == pointer
    if not is_pointed(first[0][1][2]):
        return False
    changes = {local: 0, pointer: 0}
    others = 0
    for statement in unit.statements():
        for node in statement.expressions:
            for part in node.walk():
                if part.kind == "name" and part.value == pointer:
                    others += 1
                target = bare(part.parts[0]) if part.kind == "assign" or part.kind in ("postfix", "unary") \
                    and part.value in ("++", "--", "&") else None
                if target is None:
                    continue
                if target.kind == "name" and target.value == local:
                    changes[local] += 1
                elif is_pointed(target):
                    changes[pointer] += 1
    # (the one place that reads the pointer is the variable's own start)
    return not changes[pointer] and (not changes[local] or others == 1)


def value_for(node, pointer, new):
    if node.kind == "unary" and node.value == "*" and bare(node.parts[0]).kind == "name" \
            and bare(node.parts[0]).value == pointer:
        return name_of(new)
    if node.kind == "name" and node.value == pointer:
        return Expression("unary", "&", [name_of(new)], 0, 0)
    node.parts = [value_for(part, pointer, new) for part in node.parts]
    if node.kind == "paren" and node.parts[0].kind == "name" and node.parts[0].value == new:
        return node.parts[0]
    return node
