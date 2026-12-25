"""
Name:        c_ranges.py
Description: over the written C, the whole program: the range each local can hold where it is read, and the kept
             upper parts, masks, casts and LINKED() bases that change nothing inside it go (memory.C_RANGES; off by
             default)
Version:     0.1.0
Created:     22-12-2026
Modified:    22-12-2026
Author:      Sebastian Toyos

An interval per local and per "*p_x" of an out parameter, followed through the statements (the C is structured:
if, the loops, switch, break, continue, return), narrowed by the conditions on the way, and across calls: what a
parameter comes in with is what some call passes it, what comes back is what the callee leaves. Anything else is
the whole range of its type: the state, the data, pointers' targets, variables whose address goes elsewhere, the
parameters of functions named other than in a call, and every name of a line that does not parse. Loops and
recursion widen to the next of the bounds 0, 0xFF, 0xFFFF, the type's ends.

"(x & 0xFFFF0000u) | y" is "y" where x fits the low half, "& 0xFFFFu" and a cast go where the value fits, and
LINKED(x, link) is "link" where x has no upper half. Every line changed runs old against new on values inside the
proved ranges, and stays as it was if anything differs.

Digits: "d = d + K;" whose value is only used as "d - K", "d != K" or as it is, is taken into those uses; then
"if (d != 0) r -= d * N;" after "d = r / N;" is "r %= N;".
"""
import random
import re
from pathlib import Path

try:
    from decompiler import c_widths
except ImportError:    # (run as a script)
    import c_widths

U32_MAX = 0xFFFFFFFF
BOUNDS = (-0x80000000, -0x8000, -0x80, 0, 0x7F, 0xFF, 0x7FFF, 0xFFFF, 0x7FFFFFFF, U32_MAX)
COMPOUND = ("+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "<<=", ">>=")
NEGATED = {"==": "!=", "!=": "==", "<": ">=", ">=": "<", ">": "<=", "<=": ">"}
MIRRORED = {"==": "==", "!=": "!=", "<": ">", ">": "<", "<=": ">=", ">=": "<="}


def whole(kind):
    """Every value of an integer type, or None."""
    return c_widths.limits(kind) if kind and kind[0] == "i" else None


def fit(value, kind):
    """The interval 'value' converted to 'kind'."""
    limits = whole(kind)
    if limits is None or value is None:
        return limits
    low, high = limits
    if kind[1] == 1:
        return (0, 0) if value == (0, 0) else (1, 1) if value[0] > 0 or value[1] < 0 else (0, 1)
    if low <= value[0] and value[1] <= high:
        return value
    size = high - low + 1
    if (value[0] - low) // size == (value[1] - low) // size:
        shift = (value[0] - low) // size * size
        return value[0] - shift, value[1] - shift
    return limits


def hull(a, b):
    return b if a is None else a if b is None else (min(a[0], b[0]), max(a[1], b[1]))


def join(a, b):
    """Two states (None: not reached); a name missing from one is its whole type."""
    if a is None:
        return None if b is None else dict(b)
    if b is None:
        return dict(a)
    return {name: hull(value, b[name]) for name, value in a.items() if name in b}


def widen(old, new):
    low = new[0] if new[0] >= old[0] else max((b for b in BOUNDS if b <= new[0]), default=new[0])
    high = new[1] if new[1] <= old[1] else min((b for b in BOUNDS if b >= new[1]), default=new[1])
    return low, high


def bare(node):
    while node.kind == "paren":
        node = node.args[0]
    return node


# ---- the statements of a body ----

class Statement:
    def __init__(self, kind, line, parts=()):
        self.kind, self.line, self.parts = kind, line, list(parts)


def structure(lines):
    """The body's lines as statements."""
    text = [re.sub(r"/\*.*?\*/", "", line).strip() for line in lines]
    comment = False
    for number, line in enumerate(text):
        if comment:
            comment = "*/" not in line
            text[number] = line.split("*/", 1)[1].strip() if "*/" in line else ""
        elif "/*" in line:
            comment = True
            text[number] = line.split("/*")[0].strip()

    def skip(at):
        while at < len(text) and not text[at]:
            at += 1
        return at

    def statement(at):
        at = skip(at)
        line = text[at]
        if line == "{":
            parts, at = [], skip(at + 1)
            while not text[at].startswith("}"):
                part, at = statement(at)
                parts.append(part)
                at = skip(at)
            return Statement("block", at, parts), at + 1
        if re.match(r"(?:else )?if \(", line):
            body, after = statement(at + 1)
            found = Statement("if", at, [body])
            following = skip(after)
            if following < len(text) and re.match(r"else\b", text[following]):
                if text[following] == "else":
                    other, after = statement(following + 1)
                else:
                    other, after = statement(following)
                found.parts.append(other)
            return found, after
        head = re.match(r"(for|while|switch) \(", line)
        if head and not line.endswith(";"):
            body, after = statement(at + 1)
            return Statement(head.group(1), at, [body]), after
        if line == "do":
            body, after = statement(at + 1)
            after -= 1    # ("} while (c);" closes the block)
            if not text[after].startswith("} while"):
                after = skip(after + 1)
            return Statement("do", after, [body]), after + 1
        if re.match(r"(?:case\b.*|default):$", line):
            return Statement("default" if line.startswith("default") else "case", at), at + 1
        if line in ("break;", "continue;"):
            return Statement(line[:-1], at), at + 1
        if re.match(r"return\b", line):
            return Statement("return", at), at + 1
        return Statement("simple", at), at + 1

    parts, at = [], 0
    while skip(at) < len(text):
        part, at = statement(at)
        parts.append(part)
    return Statement("block", 0, parts)


# ---- the program ----

class Body:
    def __init__(self, program, path, name, head, first, lines):
        types = program.types
        self.program, self.path, self.name, self.first = program, path, name, first
        self.result, parameters = types.functions[name]
        tokens = c_widths.tokens_of(head)
        start = next(i for i, token in enumerate(tokens) if token[1] == "(")
        try:
            parameters, _ = types.read_parameters(tokens, start + 1)
        except (SyntaxError, IndexError):
            pass
        self.parameters = list(parameters)
        self.function = c_widths.Function(types, name, self.result, self.parameters, lines)
        self.scope = self.function.scope
        self.outs = {n: k[1] for n, k in self.parameters if k and k[0] == "p" and whole(k[1])}
        self.tree = structure(lines)
        self.untracked = set()
        self.evaluation = c_widths.Evaluation(types, self.scope, set())
        self.kinds = {}
        self.unread = []
        for number, line in enumerate(lines):
            if number not in self.function.statements:
                try:
                    c_widths.parse_line(types, line, self.result)
                except (SyntaxError, IndexError, TypeError, ValueError):
                    self.unread += re.findall(r"[A-Za-z_]\w*", re.sub(r"/\*.*?\*/|//.*", " ", line))
        self.untracked.update(self.unread)
        for name_ in self.unread:
            self.untracked.add("*" + name_)
        for statement in self.function.statements.values():
            for root, _ in statement.roots:
                self.escapes(root, False)

    def escapes(self, node, argument):
        """Locals whose address, and out pointers whose value, go somewhere the calls do not follow."""
        if node.kind == "unary" and node.value in ("*", "&"):
            inner = bare(node.args[0])
            if inner.kind == "name" and node.value == "*" and inner.value in self.outs:
                return
            if inner.kind == "name" and node.value == "&" and inner.value in self.scope:
                if not argument:
                    self.untracked.add(inner.value)
                elif inner.value in self.outs:
                    self.untracked.add("*" + inner.value)
                return
        if node.kind == "name" and node.value in self.outs and not argument:
            self.untracked.add("*" + node.value)
        if node.kind == "call":
            callee = node.args[0].value if node.args[0].kind == "name" else None
            known = callee in self.program.functions and callee not in self.scope
            for one in node.args:
                self.escapes(one, known and bare(one) is one)
            return
        for one in node.args:
            self.escapes(one, False)

    def kind_of(self, node):
        found = self.kinds.get(id(node), 0)
        if found == 0:
            try:
                found = self.evaluation.visit(node).old
            except (c_widths.Invalid, RecursionError):
                found = None
            self.kinds[id(node)] = found
        return found


class Program:
    def __init__(self, types):
        self.types = types
        self.functions = {}
        self.incoming = {}    # name -> state at entry, None before any call
        self.returned = {}    # name -> (interval or None, {p: interval}) of what it leaves; absent: never ends yet
        self.callers = {}
        self.updates = {}
        self.spoilt = set()    # (function, "*p"): its callers give it the object of another parameter
        self.queue = []

    def queue_up(self, name):
        if name not in self.queue:
            self.queue.append(name)

    def enter(self, name, state):
        old = self.incoming.get(name)
        new = join(old, state) if old is not None else dict(state)
        if old is not None and new != old:
            self.updates[name] = self.updates.get(name, 0) + 1
            if self.updates[name] > 4:
                new = {key: widen(old[key], value) for key, value in new.items()}
        if new != old:
            self.incoming[name] = new
            self.queue_up(name)


class Run:
    """One pass over a body from what it comes in with."""

    def __init__(self, body, record=None):
        self.body, self.program, self.record = body, body.program, record
        self.breaks, self.continues, self.switches = [], [], []
        self.value_returned = None
        self.left = None    # the state at the returns

    # ---- values ----

    def key(self, node):
        """The tracked name 'node' reads or writes: a local or "*p", or None."""
        node = bare(node)
        if node.kind == "name" and node.value in self.body.scope and node.value not in self.body.untracked \
                and whole(self.body.scope[node.value]):
            return node.value
        if node.kind == "unary" and node.value == "*":
            inner = bare(node.args[0])
            if inner.kind == "name" and inner.value in self.body.outs and "*" + inner.value not in self.body.untracked \
                    and (self.body.name, "*" + inner.value) not in self.program.spoilt:
                return "*" + inner.value
        return None

    def type_of_key(self, key):
        return self.body.outs[key[1:]] if key.startswith("*") else self.body.scope[key]

    def set(self, state, key, value):
        value = fit(value, self.type_of_key(key))
        if value == whole(self.type_of_key(key)):
            state.pop(key, None)
        else:
            state[key] = value

    def read(self, state, node):
        value = self.evaluate(node, state)
        return value

    def evaluate(self, node, state):
        value = self.value(node, state)
        if value is None:
            value = whole(self.body.kind_of(node))
        if self.record is not None and value is not None:
            self.record[id(node)] = hull(self.record.get(id(node)), value)
        return value

    def value(self, node, state):
        kind = node.kind
        if kind == "const":
            number = node.value[1]
            return None if number is None else fit((number, number), node.value[0])
        if kind == "name":
            key = self.key(node)
            if key:
                return state.get(key, whole(self.body.scope[key]))
            macro = self.program.types.macros.get(node.value)
            if node.value not in self.body.scope and macro and macro[0] == "const":
                return macro[1][1], macro[1][1]
            return None
        if kind == "paren":
            return self.evaluate(node.args[0], state)
        if kind == "cast":
            inner = self.evaluate(node.args[0], state)
            return fit(inner, node.value) if whole(node.value) else None
        if kind == "unary":
            return self.unary(node, state)
        if kind == "post":
            self.step(node.args[0], node.value, state)
            return None
        if kind == "binary":
            return self.binary(node, state)
        if kind == "assign":
            return self.assign(node, state)
        if kind == "select":
            self.evaluate(node.args[0], state)
            first, second = dict(state), dict(state)
            self.refine(first, node.args[0], True)
            self.refine(second, node.args[0], False)
            a, b = self.evaluate(node.args[1], first), self.evaluate(node.args[2], second)
            state.clear()
            state.update(join(first, second))
            result = self.body.kind_of(node)
            return hull(fit(a, result), fit(b, result)) if a and b and whole(result) else None
        if kind == "call":
            return self.call(node, state)
        for one in node.args:
            self.evaluate(one, state)
        return None

    def unary(self, node, state):
        operator, inner = node.value, node.args[0]
        if operator in ("++", "--"):
            self.step(inner, operator, state)
            key = self.key(inner)
            return state.get(key, whole(self.type_of_key(key))) if key else None
        if operator == "*":
            key = self.key(node)
            if key:
                return state.get(key, whole(self.type_of_key(key)))
            self.evaluate(inner, state)
            return None
        if operator == "&":
            if self.key(inner) is None:
                self.evaluate(inner, state)
            return None
        value = self.evaluate(inner, state)
        result = self.body.kind_of(node)
        if value is None or not whole(result):
            return None
        if operator == "!":
            return (0, 0) if value[0] > 0 or value[1] < 0 else (1, 1) if value == (0, 0) else (0, 1)
        value = fit(value, result)
        if operator == "-":
            return fit((-value[1], -value[0]), result)
        if operator == "~":
            return fit((~value[1], ~value[0]), result)
        return value

    def step(self, target, operator, state):
        key = self.key(target)
        if key is None:
            self.evaluate(target, state)
            return
        value = state.get(key, whole(self.type_of_key(key)))
        delta = 1 if operator == "++" else -1
        self.set(state, key, (value[0] + delta, value[1] + delta))

    def combine(self, operator, a, b, left_kind, right_kind, result):
        """'a operator b' as C has it, or None where nothing is known."""
        if a is None or b is None or not whole(left_kind) or not whole(right_kind):
            return None
        if operator in ("<<", ">>"):
            common = c_widths.promoted(left_kind)
            a = fit(a, common)
            if not 0 <= b[0] <= b[1] <= 31:
                return None
            if operator == ">>":
                return min(a[0] >> b[0], a[0] >> b[1]), max(a[1] >> b[0], a[1] >> b[1])
            if a[0] < 0:
                return None
            return fit((a[0] << b[0], a[1] << b[1]), common)
        common = c_widths.common(left_kind, right_kind)
        a, b = fit(a, common), fit(b, common)
        if operator in ("==", "!=", "<", ">", "<=", ">="):
            if a[1] < b[0]:
                truth = operator in ("!=", "<", "<=")
            elif a[0] > b[1]:
                truth = operator in ("!=", ">", ">=")
            else:
                return 0, 1
            return int(truth), int(truth)
        if operator == "+":
            made = a[0] + b[0], a[1] + b[1]
        elif operator == "-":
            made = a[0] - b[1], a[1] - b[0]
        elif operator == "*":
            ends = [x * y for x in a for y in b]
            made = min(ends), max(ends)
        elif operator == "/":
            if a[0] < 0 or b[0] <= 0:
                return whole(common)
            made = a[0] // b[1], a[1] // b[0]
        elif operator == "%":
            if a[0] < 0 or b[0] <= 0:
                return whole(common)
            made = 0, min(a[1], b[1] - 1)
        elif operator == "&":
            tops = [x[1] for x in (a, b) if x[0] >= 0]
            if not tops:
                return whole(common)
            made = 0, min(tops)
        elif operator in ("|", "^"):
            if a[0] < 0 or b[0] < 0:
                return whole(common)
            made = max(a[0], b[0]) if operator == "|" else 0, (1 << max(a[1], b[1]).bit_length()) - 1
        else:
            return None
        return fit(made, common)

    def binary(self, node, state):
        operator = node.value
        left, right = node.args
        if operator in ("&&", "||"):
            self.evaluate(left, state)
            second = dict(state)
            self.refine(second, left, operator == "&&")
            self.evaluate(right, second)
            joined = join(state, second)
            state.clear()
            state.update(joined)
            return 0, 1
        a, b = self.evaluate(left, state), self.evaluate(right, state)
        return self.combine(operator, a, b, self.body.kind_of(left), self.body.kind_of(right), self.body.kind_of(node))

    def assign(self, node, state):
        target, value = node.args
        key = self.key(target)
        if node.value != "=":
            now = self.evaluate(target, state) if key else self.evaluate(target, state)
            made = self.evaluate(value, state)
            made = self.combine(node.value[:-1], now, made, self.body.kind_of(target), self.body.kind_of(value), None)
        else:
            if not key:
                self.evaluate(target, state)
            made = self.evaluate(value, state)
        if key:
            if made is None:
                state.pop(key, None)
                return whole(self.type_of_key(key))
            self.set(state, key, made)
            return state.get(key, whole(self.type_of_key(key)))
        return None

    def call(self, node, state):
        program = self.program
        head, arguments = node.args[0], node.args[1:]
        name = head.value if head.kind == "name" and head.value not in self.body.scope else None
        if name == "LINKED" and len(arguments) == 2:
            base, link = [self.evaluate(one, state) for one in arguments]
            if base is None or link is None or not (0 <= base[0] and base[1] <= U32_MAX):
                return None
            link = fit(link, ("i", 16, False))
            if base[0] >> 16 != base[1] >> 16:
                return None
            page = base[0] & 0xFFFF0000
            return page + link[0], page + link[1]
        callee = program.functions.get(name)
        if callee is None or len(arguments) != len(callee.parameters):
            if name is None:
                self.evaluate(head, state)
            for one in arguments:
                key = self.key(bare(one).args[0]) if bare(one).kind == "unary" and bare(one).value == "&" else None
                self.evaluate(one, state)
                if key:
                    state.pop(key, None)
            return None
        entry, places = {}, {}
        for (parameter, kind), argument in zip(callee.parameters, arguments):
            if parameter in callee.outs:
                passed, key = bare(argument), None
                if passed.kind == "unary" and passed.value == "&":
                    key = self.key(passed.args[0])
                    if key is None:
                        self.evaluate(passed.args[0], state)
                elif passed.kind == "name" and passed.value in self.body.outs:
                    key = self.key(c_widths.Node("unary", "*", (passed,)))
                else:
                    self.evaluate(argument, state)
                value = state.get(key, whole(self.type_of_key(key))) if key else None
                into = fit(value, callee.outs[parameter]) if value else None
                if into and into != whole(callee.outs[parameter]) \
                        and self.type_of_key(key)[1:3] == callee.outs[parameter][1:3]:
                    entry["*" + parameter] = into
                if key:
                    places.setdefault(key, []).append(parameter)
            else:
                value = self.evaluate(argument, state)
                if whole(kind) and value is not None:
                    value = fit(value, kind)
                    if value != whole(kind):
                        entry[parameter] = value
        for key, parameters in places.items():    # one object by two parameters: nothing known of it
            if len(parameters) > 1:
                for parameter in parameters:
                    entry.pop("*" + parameter, None)
                    if (name, "*" + parameter) not in program.spoilt:
                        program.spoilt.add((name, "*" + parameter))
                        program.queue_up(name)
        program.enter(name, entry)
        program.callers.setdefault(name, set()).add(self.body.name)
        if name not in program.returned:    # (not seen to come back yet)
            state["\0unreached"] = (0, 0)
            return None
        value, outs = program.returned[name]
        for key, parameters in places.items():
            left = outs.get(parameters[0]) if len(parameters) == 1 else None
            if left is None or self.type_of_key(key)[1:3] != callee.outs[parameters[0]][1:3]:
                state.pop(key, None)
            else:
                self.set(state, key, left)
        return value

    # ---- conditions ----

    def refine(self, state, node, truth):
        """What 'state' knows once 'node' is 'truth'; False where it cannot be."""
        node = bare(node)
        if node.kind == "unary" and node.value == "!":
            return self.refine(state, node.args[0], not truth)
        if node.kind == "binary" and node.value in ("&&", "||"):
            if (node.value == "&&") == truth:
                self.refine(state, node.args[0], truth)
                self.refine(state, node.args[1], truth)
            return
        if node.kind == "binary" and node.value in NEGATED:
            for target, other, operator in ((node.args[0], node.args[1], node.value),
                                            (node.args[1], node.args[0], MIRRORED[node.value])):
                self.narrow(state, target, other, operator if truth else NEGATED[operator])
        else:
            self.narrow(state, node, None, "!=" if truth else "==")

    def narrow(self, state, target, other, operator):
        inner = bare(target)
        cast = None
        if inner.kind == "cast" and whole(inner.value):
            cast, inner = inner.value, bare(inner.args[0])
        key = self.key(inner)
        if not key:
            return
        kind = self.type_of_key(key)
        value = state.get(key, whole(kind))
        if cast and fit(value, cast) != value:
            return
        saved, self.record = self.record, None
        bound = (0, 0) if other is None else self.evaluate(other, dict(state))
        self.record = saved
        other_kind = c_widths.S32 if other is None else self.body.kind_of(other)
        if bound is None or not whole(other_kind):
            return
        common = c_widths.common(cast or kind, other_kind)
        if fit(value, common) != value:
            return
        bound = fit(bound, common)
        low, high = value
        if operator == "==":
            low, high = max(low, bound[0]), min(high, bound[1])
        elif operator == "!=" and bound[0] == bound[1]:
            if low == bound[0]:
                low += 1
            if high == bound[0]:
                high -= 1
        elif operator == "<":
            high = min(high, bound[1] - 1)
        elif operator == "<=":
            high = min(high, bound[1])
        elif operator == ">":
            low = max(low, bound[0] + 1)
        elif operator == ">=":
            low = max(low, bound[0])
        if low <= high:
            self.set(state, key, (low, high))

    # ---- statements ----

    def roots(self, number, state):
        """The line's expressions evaluated in order; None where a call never comes back."""
        statement = self.body.function.statements.get(number)
        if statement is None:
            return state
        for root, _ in statement.roots:
            self.evaluate(root, state)
        return None if "\0unreached" in state else state

    def block(self, parts, state):
        for part in parts:
            state = self.statement(part, state)
        return state

    def statement(self, statement, state):
        kind, number = statement.kind, statement.line
        if kind in ("case", "default"):
            entry, expression, has = self.switches[-1]
            if entry is None:
                return state
            found = dict(entry)
            if kind == "case" and expression is not None:
                label = re.search(r"case\s+(0x[0-9A-Fa-f]+|\d+)u?:", self.body.function.lines[number])
                key = self.key(expression)
                if label and key:
                    value = int(label.group(1), 0)
                    now = found.get(key, whole(self.type_of_key(key)))
                    if now[0] <= value <= now[1]:
                        found[key] = (value, value)
            return join(state, found)
        if kind == "block":
            return self.block(statement.parts, state)
        if state is None:
            if kind == "switch":
                self.switches.append((None, None, False))
                self.breaks.append(None)
                self.block([statement.parts[0]], None)
                self.breaks.pop()
                self.switches.pop()
            return None
        if kind == "simple":
            return self.roots(number, dict(state))
        parsed = self.body.function.statements.get(number)
        roots = [root for root, _ in parsed.roots] if parsed else []
        if kind == "return":
            state = self.roots(number, dict(state))
            if state is not None:
                if roots:
                    value = self.evaluate(roots[0], dict(state))
                    result = self.body.result
                    value = fit(value, result) if whole(result) else None
                    self.value_returned = hull(self.value_returned, value or whole(result))
                self.left = join(self.left, state)
            return None
        if kind == "break":
            self.breaks[-1] = join(self.breaks[-1], state)
            return None
        if kind == "continue":
            self.continues[-1] = join(self.continues[-1], state)
            return None
        if kind == "if":
            state = dict(state)
            condition = roots[0] if roots else None
            if condition:
                self.evaluate(condition, state)
                if "\0unreached" in state:
                    return None
            then, other = dict(state), dict(state)
            if condition:
                self.refine(then, condition, True)
                self.refine(other, condition, False)
            then = self.statement(statement.parts[0], then)
            if len(statement.parts) > 1:
                other = self.statement(statement.parts[1], other)
            return join(then, other)
        if kind == "switch":
            state = dict(state)
            expression = roots[0] if roots else None
            if expression:
                self.evaluate(expression, state)
                if "\0unreached" in state:
                    return None
            has = any(part.kind == "default" for part in statement.parts[0].parts)
            self.switches.append((state, expression, has))
            self.breaks.append(None)
            end = self.block([statement.parts[0]], None)
            out = join(end, self.breaks.pop())
            self.switches.pop()
            return out if has else join(out, state)
        return self.loop(statement, state, roots)

    def loop(self, statement, state, roots):
        kind, number = statement.kind, statement.line
        first = condition = step = None
        if kind == "for":
            header = re.search(r"for \((.*)\)", self.body.function.lines[number]).group(1)
            found = iter(roots)
            pieces = [piece.strip() for piece in header.split(";")]
            if len(pieces) != 3 or any("," in piece for piece in pieces):
                raise SystemExit(f"C_RANGES: a for of another form in {self.body.name}")
            first, condition, step = [next(found, None) if piece else None for piece in pieces]
        else:
            condition = roots[0] if roots else None
        state = dict(state)
        if first:
            self.evaluate(first, state)
        head, rounds = state, 0
        while True:
            rounds += 1
            out = None
            inside = dict(head)
            if kind != "do" and condition:
                self.evaluate(condition, inside)
                out = dict(inside)
                self.refine(out, condition, False)
                self.refine(inside, condition, True)
            self.breaks.append(None)
            self.continues.append(None)
            end = self.statement(statement.parts[0], inside)
            end = join(end, self.continues.pop())
            breaks = self.breaks.pop()
            back = None
            if end is not None:
                end = dict(end)
                if kind == "do" and condition:
                    self.evaluate(condition, end)
                    out = dict(end)
                    self.refine(out, condition, False)
                    back = dict(end)
                    self.refine(back, condition, True)
                else:
                    if step:
                        self.evaluate(step, end)
                    back = end
                if "\0unreached" in back:
                    back = None
            new = join(head, back)
            if rounds > 3:
                new = {key: widen(head[key], value) for key, value in new.items() if key in head}
            if new == head or rounds > 40:
                if rounds > 40:
                    raise SystemExit(f"C_RANGES: a loop of {self.body.name} does not settle")
                return join(out, breaks)
            head = new

    def run(self):
        body = self.body
        incoming = self.program.incoming[body.name]
        state = {}
        for key, value in incoming.items():
            name = key.lstrip("*")
            if name in body.scope and key not in body.untracked and (body.name, key) not in self.program.spoilt:
                state[key] = value
        end = self.statement(body.tree, state)
        left = join(self.left, end)
        if left is None:
            return None
        outs = {name: left["*" + name] for name in body.outs if "*" + name in left}
        value = self.value_returned
        if end is not None and whole(body.result) and value is None:
            value = whole(body.result)
        return value, outs


def solve(program, escaped):
    for name in escaped:
        program.enter(name, {})
    while True:
        while program.queue:
            name = program.queue.pop(0)
            body = program.functions[name]
            found = Run(body).run()
            if found is None:
                continue
            old = program.returned.get(name)
            if old is not None:
                value = hull(old[0], found[0])
                outs = {key: hull(old[1][key], range_) for key, range_ in found[1].items() if key in old[1]}
                program.updates[name, "out"] = program.updates.get((name, "out"), 0) + 1
                if program.updates[name, "out"] > 4:
                    value = widen(old[0], value) if old[0] and value else value
                    outs = {key: widen(old[1][key], range_) for key, range_ in outs.items()}
                found = value, outs
            if found != old:
                program.returned[name] = found
                for caller in program.callers.get(name, ()):
                    program.queue_up(caller)
        rest = [name for name in program.functions if name not in program.incoming]
        if not rest:
            return
        program.enter(rest[0], {})    # (no call reaches it from what is named: anything may come in)


# ---- what goes ----

def constant(node):
    node = bare(node)
    if node.kind == "unary" and node.value == "~":
        inner = constant(node.args[0])
        return None if inner is None else ~inner & U32_MAX
    return node.value[1] if node.kind == "const" else None


def pure(node):
    return not any(n.kind in ("assign", "post") or (n.kind == "unary" and n.value in ("++", "--"))
                   or (n.kind == "call" and not (n.args[0].kind == "name" and n.args[0].value == "LINKED"))
                   for n in node.walk())


def droppable(body, root, ranges):
    """The nodes of one expression the ranges say may go, outer first."""
    found = []
    for node in root.walk():
        if node.kind == "binary" and node.value == "|":
            kept = bare(node.args[0])
            if kept.kind == "binary" and kept.value == "&":
                mask = constant(kept.args[1])
                value = ranges.get(id(kept.args[0]))
                if mask in (0xFFFF0000, 0xFFFFFF00) and value and pure(kept.args[0]) \
                        and 0 <= value[0] and value[1] <= (~mask & U32_MAX):
                    found.append(node)
        elif node.kind == "binary" and node.value == "&":
            mask, value = constant(node.args[1]), ranges.get(id(node.args[0]))
            if mask in (0xFF, 0xFFFF) and value and 0 <= value[0] and value[1] <= mask:
                found.append(node)
        elif node.kind == "cast" and whole(node.value) and node.value[1] > 1:
            value = ranges.get(id(node.args[0]))
            if value and fit(value, node.value) == value and whole(body.kind_of(node.args[0])):
                found.append(node)
        elif node.kind == "call" and node.args[0].kind == "name" and node.args[0].value == "LINKED" \
                and len(node.args) == 3:
            value = ranges.get(id(node.args[1]))
            if value and pure(node.args[1]) and 0 <= value[0] and value[1] <= 0xFFFF:
                found.append(node)
    return found


class Sample(Exception):
    pass


def same_line(body, number, new_line, ranges, samples=120):
    """The old expressions of a line against the new text's on values inside the proved ranges."""
    import check_widths as cwc
    types = body.program.types
    try:
        roots, declarations = c_widths.parse_line(types, new_line, body.result)
    except (SyntaxError, IndexError, TypeError, ValueError):
        return False
    old = body.function.statements[number].roots
    if len(roots) != len(old):
        return False
    bounds = {}
    for root, _ in old:
        for node in root.walk():
            inner = bare(node)
            if id(node) not in ranges:
                continue
            if inner.kind == "name" and inner.value in body.scope:
                bounds[inner.value] = hull(bounds.get(inner.value), ranges[id(node)])
            elif inner.kind == "unary" and inner.value == "*" and bare(inner.args[0]).kind == "name":
                name = "*" + bare(inner.args[0]).value
                bounds[name] = hull(bounds.get(name), ranges[id(node)])

    class Side(cwc.Side):
        def unary(self, node):
            inner = bare(node.args[0])
            if node.value == "*" and inner.kind == "name" and "*" + inner.value in bounds:
                kind = self.scope[inner.value][1]
                if ("out", inner.value) not in self.leaves:
                    self.leaves["out", inner.value] = draw(bounds["*" + inner.value])
                return kind, self.leaves["out", inner.value]
            return super().unary(node)

    def draw(value):
        low, high = value
        return random.choice((low, high, random.randint(low, high), random.randint(low, min(high, low + 300))))

    random.seed(number)
    for _ in range(samples):
        leaves = {}
        values = {name: draw(value) for name, value in bounds.items()
                  if not name.startswith("*") and whole(body.scope.get(name))}
        outcomes = []
        for expressions in (old, roots):
            side = Side(types, body.scope, dict(values), leaves, 0)
            try:
                for root, need in expressions:
                    value = side.value(root)
                    if need == "exact":
                        side.events.append(("test", value[1]))
                    elif isinstance(need, int) and isinstance(value[1], int):
                        side.events.append(("return", value[1] & ((1 << need) - 1)))
            except cwc.Undefined:
                side.events = "undefined"
            except cwc.Unsupported:
                return False
            outcomes.append(side.events)
        if outcomes[0] != "undefined" and outcomes[0] != outcomes[1]:
            return False
    return True


def tried(body, number, chosen, node, line, original, ranges, counts):
    """The line with 'node' gone too, if it still does the same; 'chosen' takes it."""
    body.function.lines[number] = original
    body.function.rewrite_line(number, chosen | {id(node)})
    new = body.function.lines[number]
    if new != line:
        if same_line(body, number, new, ranges):
            chosen.add(id(node))
            counts["parts, masks and casts gone"] += 1
            line = new
        else:
            counts["lines kept by the check"] += 1
    body.function.lines[number] = line
    return line


# ---- what the compilers report ----

def said(body, lines):
    """A 16-bit value stored in 8 bits says the 8-bit type (/W3 reports the loss): the count of them."""
    done = 0
    evaluation = c_widths.Evaluation(body.program.types, body.scope, set())
    for number, line in enumerate(lines):
        try:
            roots, _ = c_widths.parse_line(body.program.types, line, body.result)
            for root, _ in roots:
                if root.kind != "assign" or root.value != "=":
                    continue
                kind = evaluation.visit(root.args[0]).old
                value = bare(root.args[1])
                if not (kind and kind[0] == "i" and kind[1] == 8):
                    continue
                if value.kind == "cast" and value.value[0] == "i" and value.value[1] == 16:
                    end = value.args[0].start
                elif value.kind in ("name", "member", "index") \
                        and (evaluation.visit(value).old or ("", 0))[:2] == ("i", 16):
                    end = value.start
                else:
                    continue
                lines[number] = f"{line[:value.start]}({'int8_t' if kind[2] else 'uint8_t'}){line[end:]}"
                done += 1
        except (SyntaxError, IndexError, TypeError, ValueError, c_widths.Invalid, RecursionError):
            continue
    return done


# ---- the digits ----

def digits(body):
    """body's lines with "d = d + K;" taken into its uses, then "r %= N;"; the count of each."""
    taken = remainders = 0
    at = 0
    while at < len(body):
        found = re.fullmatch(r"(\t+)(\w+) (?:= \2 \+|\+=) (0x[0-9A-Fa-f]+|\d+)u;", body[at])
        at += 1
        if not found:
            continue
        indent, name, constant_ = found.groups()
        start = at - 1
        add = int(constant_, 0)
        word = rf"(?<![\w.>]){name}\b"
        add = int(constant_, 0)
        # its uses stay in the block it is set in, and nothing before reads it but to set it anew
        end = next((j for j in range(start + 1, len(body)) if body[j] and not body[j].startswith(indent)), len(body))
        write = rf"\t+{name} = (?!.*{word}).*;"
        later = [j for j in range(start + 1, end) if re.search(word, body[j])]
        others = [j for j in (*range(start), *range(end, len(body))) if re.search(word, body[j])
                  and not re.fullmatch(write, body[j]) and not re.match(r"\t(?:u?int\d+_t) ", body[j])]
        made_here = next((j for j in range(start - 1, -1, -1) if re.search(word, body[j])), None)
        if made_here is not None and made_here in others and not any(
                re.fullmatch(rf"{indent}{name} = .*;", body[j]) for j in range(start)):
            continue
        others = [j for j in others if not (j < start and any(
            re.fullmatch(rf"{indent}{name} = .*;", body[i]) and not any(
                body[k] and not body[k].startswith(indent) for k in range(i, start)) and i <= j
            for i in range(start)))]
        uses = rf"{word} - {constant_}u|{word} != {constant_}u|\[{name}\]"
        if not later or others or any(re.search(word, re.sub(uses, "", body[j])) for j in later) \
                or any(re.search(rf"&{name}\b", line) for line in body):
            continue
        new = list(body)
        for j in later:
            line = re.sub(rf"\[{name}\]", f"[{name} + {constant_}]", new[j])
            line = re.sub(rf"{word} != {constant_}u", f"{name} != 0", line)
            line = re.sub(rf"\({word} - {constant_}u\)", name, line)
            new[j] = re.sub(rf"{word} - {constant_}u", name, line)
        del new[start]
        body = new
        taken += 1
        at = start
        made = next((re.fullmatch(rf"{indent}{name} = (\w+) / (0x[0-9A-Fa-f]+|\d+);", body[j])
                     for j in range(start - 1, -1, -1) if re.search(rf"^\t+{name} = ", body[j])), None)
        if not made:
            continue
        rest, divisor = made.groups()
        for j in range(start, len(body) - 3):
            if body[j] == f"{indent}if ({name} != 0)" \
                    and re.fullmatch(rf"{indent}\t{rest} -= {name} \* {divisor}u?;", body[j + 1]):
                between = body[start:j]
                if not any(re.search(rf"(?<![\w.>]){rest}\b\s*(?:[-+*/%&|^]?=(?!=)|\+\+|--)", one) for one in between):
                    body[j:j + 2] = [f"{indent}{rest} %= {divisor};"]
                    remainders += 1
                break
    return body, taken, remainders


# ---- the files ----

def rewrite(out_dir, include_dirs, keep=()):
    """Rewrites the .c files under 'out_dir', over and over until nothing more goes (a digit taken apart bounds what
    is left for the next); 'keep' are the files (their ends) left as they are (they are read)."""
    total = {}
    for rounds in range(1, 9):
        counts = one_round(out_dir, include_dirs, keep)
        kept = counts.pop("lines kept by the check")
        for key, value in counts.items():
            total[key] = total.get(key, 0) + value
        total["lines kept by the check"] = kept    # (the same ones every round)
        if not any(counts.values()):
            break
    total["rounds"] = rounds
    return total


def one_round(out_dir, include_dirs, keep):
    import sys
    sys.path.append(str(Path(__file__).resolve().parents[2]))    # (check_widths)
    types = c_widths.Types()
    out_dir = Path(out_dir)
    headers = [path for directory in include_dirs for path in sorted(Path(directory).rglob("*.h"))]
    headers += sorted(out_dir.glob("*.h"))
    for path in headers * 2:
        types.read_file(path.read_text(encoding="utf-8", errors="replace"))
    sources = [path for path in sorted(out_dir.rglob("*.c")) if "sound" not in path.parts]
    texts = {path: path.read_bytes().decode("ascii") for path in sources}
    program = Program(types)
    heads = []
    for path, text in texts.items():
        lines = text.replace("\r\n", "\n").split("\n")
        for name, head, first, end in c_widths.functions_of(lines):
            if name in types.functions:
                heads.append((path, name, lines[head], first, lines[first:end]))
    program.functions = {name: None for _, name, _, _, _ in heads}
    for path, name, head, first, lines in heads:
        program.functions[name] = Body(program, path, name, head, first, lines)
    # named other than in a call or their own head, or called from what is not walked: anything comes in
    named = set()
    others = list(texts.values()) + [path.read_text(encoding="ascii") for path in out_dir.glob("*.h")]
    outside = [path.read_text(encoding="utf-8", errors="replace") for path in out_dir.rglob("*.c")
               if "sound" in path.parts]
    for directory in include_dirs:
        outside += [path.read_text(encoding="utf-8", errors="replace")
                    for path in Path(directory).parent.rglob("*.c")]
    for text in others + outside:
        named.update(re.findall(r"\b([A-Za-z_]\w*)\b(?!\s*\()", re.sub(r"/\*.*?\*/|//[^\n]*", " ", text, flags=re.S)))
    for text in outside:
        named.update(re.findall(r"\b([a-z]\w*)\s*\(", "\n".join(
            line for line in text.split("\n") if line[:1] in (" ", "\t"))))
    for path, text in texts.items():
        lines = text.replace("\r\n", "\n").split("\n")
        for body in program.functions.values():
            if body.path == path:
                lines[body.first:body.first + len(body.function.lines)] = [""] * len(body.function.lines)
        named.update(re.findall(r"\b([a-z]\w*)\s*\(", "\n".join(
            line for line in lines if line[:1] in (" ", "\t") and not line.lstrip().startswith(("/*", "//")))))
    for body in program.functions.values():
        named.update(word for word in body.unread if word in program.functions)
    solve(program, sorted(named & set(program.functions)))
    counts = {"parts, masks and casts gone": 0, "lines": 0, "lines kept by the check": 0, "digits": 0,
              "remainders": 0, "types said": 0}
    edits = {}    # path -> [(first, old length, new lines)]
    for body in program.functions.values():
        if any(body.path.relative_to(out_dir).as_posix().endswith(end) for end in keep):
            continue
        ranges = {}
        Run(body, record=ranges).run()
        original = list(body.function.lines)
        thinned, gone = set(), {}
        for number, statement in body.function.statements.items():
            line = original[number]
            chosen = gone.setdefault((body.name, number), set())
            for root, _ in statement.roots:
                for node in droppable(body, root, ranges):
                    if node.kind != "cast":
                        line = tried(body, number, chosen, node, line, original[number], ranges, counts)
            if line != original[number]:
                written = re.match(r"\s*(\w+) =", line)
                if written:
                    thinned.add(written.group(1))
        for number, statement in body.function.statements.items():
            line = body.function.lines[number]
            chosen = gone.get((body.name, number), set())
            for root, _ in statement.roots:
                # (and the value a dropped "kept |" leaves, and a division's operand)
                around = {id(bare(one.args[1])) for one in root.walk() if id(one) in chosen
                          and one.kind == "binary" and one.value == "|"}
                around |= {id(bare(one.args[0])) for one in root.walk()
                           if one.kind == "binary" and one.value == "/" and constant(one.args[1]) is not None}
                for node in droppable(body, root, ranges):
                    if node.kind == "cast" and (id(node) in around or any(
                            one.kind == "name" and one.value in thinned for one in node.walk())):
                        line = tried(body, number, chosen, node, line, original[number], ranges, counts)
            if line != original[number]:
                counts["lines"] += 1
        new_lines, taken, remainders = digits(list(body.function.lines))
        counts["types said"] += said(body, new_lines)
        counts["digits"] += taken
        counts["remainders"] += remainders
        if new_lines != original:
            edits.setdefault(body.path, []).append((body.first, len(original), new_lines))
    for path, changes in edits.items():
        newline = "\r\n" if "\r\n" in texts[path] else "\n"
        lines = texts[path].split(newline)
        for first, length, new in sorted(changes, reverse=True):
            lines[first:first + length] = new
        path.write_bytes(newline.join(lines).encode("ascii"))
    return counts


if __name__ == "__main__":    # (py c_ranges.py DIR INCLUDE_DIR...: a copy rewritten in place)
    import sys
    print(rewrite(sys.argv[1], sys.argv[2:], ("system/coins.c", "board_memory_tests.c")))
