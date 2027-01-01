# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        copies.py
Description: the copies of a variable that say nothing, out of the C the decompiler has written
Version:     0.1.0
Created:     30-12-2026
Modified:    30-12-2026
Author:      Sebastian Toyos

An assembly program moves a value to the register the next routine wants it in, or keeps it on the stack while a
routine runs. In C each of those is one more variable: "patch = fm_effect_07_patch_ADDRESS; load_patch(patch, channel);",
"saved_player = player; ... player = saved_player;", "carry = 0u; return carry;". This step works on a function's C as
it is about to be written (c_text.py's tree), after everything else is settled, and only on its own variables: the
locals and what it takes by value.

  - known()       "if (found == 0u) found = 0u;": a variable set to what it already is there.
  - propagate()   a variable that is only another name of a variable or of a constant, everywhere it is read, is that
                  variable or constant.
  - stepped()     a copy of a variable made to step it: the step comes after what reads the value it had, or the test
                  of that value is the one of the value it has.
  - coalesce()    two variables one of which is copied into the other, of the same type and never both in use with
                  different values, are one.
  - answers()     the answer of a routine kept in a variable that has no name but the flag's it came in, and that is
                  only tested or handed back right after, is tested or handed back where it comes.
  - told_apart()  answers that have nothing to do with each other kept in one variable, a flag's, are a variable each,
                  by the name of what each says: the routine that gives it, or the parameter that takes it.
  - tested()      "found = height < floor; if (height < floor)": the test is of the answer.
  - unpacked()    a flag kept as a bit of the processor's status byte, and read back from that bit, is kept as it is.
  - wrapped()     "carry = (uint16_t)(word + 0xC0u) < word; word += 0xC0u; if (carry)" is "word += 0xC0u;
                  if (word < 0xC0u)".
  - turned()      the bit a shift puts out, kept while the shift is done for the byte below, goes there straight: the
                  byte below is shifted first.
  - dead()        what nothing reads any more goes, and the declarations with it; an if left with nothing in one of
                  its branches loses it.

None of it moves a read or a write of memory, or a call. What a variable's type does to its value counts: a constant
takes the variable's place only where the C gives the same (converted), a variable only another one of the same type.
A function whose C this does not write back exactly as it was before changing anything is left alone (Unreadable).
"""
import re
from collections import Counter

from . import c_text
from .c_text import Expression, Statement

ANSWERS = re.compile(r"(?:zero|negative|overflow|carry|extend|half_carry)(?:_?\d+)?$")
CONSTANT = re.compile(r"[A-Z][A-Z0-9_]*$|\w+_ADDRESS$")
CONTROL = re.compile(r"L_[0-9A-F]+$")
UNSIGNED = {"uint8_t": 8, "uint16_t": 16, "uint32_t": 32}
SUMS = ("=", "+=", "-=", "|=", "&=", "^=")    # (what keeps as many bits of a value as the place it goes to has)
# how many places a plain number that has a name may take the place of its variable in: with more, the name says it
NUMBER_USES = 2


class Unreadable(Exception):
    pass


# ---- writing the tree back ----

def said(node):
    """The C of an expression, as the decompiler writes it"""
    kind, parts = node.kind, node.parts
    if kind in ("name", "number", "text"):
        return node.value
    if kind == "paren":
        return f"({said(parts[0])})"
    if kind == "call":
        return f"{said(parts[0])}({', '.join(said(part) for part in parts[1:])})"
    if kind == "index":
        return f"{said(parts[0])}[{said(parts[1])}]"
    if kind == "member":
        return said(parts[0]) + node.value
    if kind == "unary":
        return node.value + said(parts[0])
    if kind == "postfix":
        return said(parts[0]) + node.value
    if kind == "cast":
        value = re.sub(r" (\*+)$", r" \1", node.value)
        return f"({value}){said(parts[0])}"
    if kind == "ternary":
        return f"{said(parts[0])} ? {said(parts[1])} : {said(parts[2])}"
    return f"{said(parts[0])} {node.value} {said(parts[1])}"


def declared(statement):
    return f"{statement.type} " + ", ".join(
        "*" * stars + name + (f" = {said(value)}" if value is not None else "") for name, stars, value in
        statement.names) + ";"


def lines_of(statements, depth):
    """The lines of statements that follow one another"""
    found = []
    pad = "\t" * depth
    for number, statement in enumerate(statements):
        kind = statement.kind
        if kind == "declare":
            found.append(pad + declared(statement))
            # (a line apart after the ones a block starts with; one further down is a line as any other)
            if number + 1 < len(statements) and statements[number + 1].kind != "declare" \
                    and all(one.kind == "declare" for one in statements[:number]):
                found.append("")
        elif kind == "expression":
            found.append(pad + said(statement.expressions[0]) + ";")
        elif kind == "return":
            found.append(pad + "return" + "".join(" " + said(value) for value in statement.expressions) + ";")
        elif kind == "jump":
            found.append(pad + (statement.value or "") + ";")
        elif kind == "block":
            found += [pad + "{"] + lines_of(statement.body, depth + 1) + [pad + "}"]
        elif kind == "case":
            label = f"case {said(statement.expressions[0])}:" if statement.expressions else "default:"
            found.append(pad + label)
        elif kind == "switch":
            found += [pad + f"switch ({said(statement.expressions[0])})", pad + "{"]
            for inner in statement.body[0].body:
                found += lines_of([inner], depth + (0 if inner.kind in ("case", "block") else 1))
            found.append(pad + "}")
        elif kind == "do":
            found += [pad + "do"] + inside(statement.body, depth)
            test = f"while ({said(statement.expressions[0])});"
            if statement.body[0].kind == "block":
                found[-1] += " " + test
            else:
                found.append(pad + test)
        elif kind == "while":
            head = pad + f"while ({said(statement.expressions[0])})"
            found += [head] + inside(statement.body, depth) if statement.body else [head + ";"]
        elif kind == "for":
            first = "" if not statement.other else (declared(statement.other[0]) if statement.other[0].kind == "declare"
                                                    else said(statement.other[0].expressions[0]) + ";")
            if statement.expressions and len(statement.expressions) != 2:
                raise Unreadable("a for with a part missing")
            rest = f" {said(statement.expressions[0])}; {said(statement.expressions[1])}" if statement.expressions \
                else ";"
            found += [pad + f"for ({first or ';'}{rest})"] + inside(statement.body, depth)
        elif kind == "if":
            found += if_lines(statement, depth, pad + "if")
        else:
            raise Unreadable(kind)
    return found


def if_lines(statement, depth, head):
    pad = "\t" * depth
    found = [f"{head} ({said(statement.expressions[0])})"] + inside(statement.body, depth)
    if statement.other:
        if statement.other[0].kind == "if":
            found += if_lines(statement.other[0], depth, pad + "else if")
        else:
            found += [pad + "else"] + inside(statement.other, depth)
    return found


def inside(statements, depth):
    """The body of an if or of a loop: a block's braces where the others are, a lone statement a step in"""
    return lines_of(statements, depth if statements[0].kind == "block" else depth + 1)


# ---- a function's variables and the way through it ----

class Atom:
    """One step of a function: a simple statement, a condition or a declaration, with what it does to the variables in
    order: ("use", name, slot), ("both", name) (read and changed in place, or handed to be written) and ("def", name)"""
    __slots__ = ("statement", "number", "events", "after", "when", "index")

    def __init__(self, statement, number):
        self.statement, self.number = statement, number
        self.events, self.after, self.when = [], [], None


class Slot:
    """Where a variable is read: its node and the nodes it is in, from the whole expression down"""
    __slots__ = ("node", "path", "statement")

    def __init__(self, node, path, statement):
        self.node, self.path, self.statement = node, path, statement


class Way:
    """The steps of a function, each with the ones that can follow it"""

    def __init__(self, function, variables):
        self.variables = variables
        self.atoms = []
        self.entry = Atom(None, 0)
        self.entry.index = 0
        self.atoms.append(self.entry)
        self.breaks, self.continues = [], []
        self.ends = []                   # the steps the function can end after
        for name in sorted(variables):
            if variables[name].param:
                self.entry.events.append(("def", name))
        self.ends += [one[0] if isinstance(one, tuple) else one for one in self.run(function.body, [self.entry])]

    def atom(self, statement, before, number=0):
        new = Atom(statement, number)
        new.index = len(self.atoms)
        self.atoms.append(new)
        for one in before:
            if isinstance(one, tuple):
                one, truth = one
                one.when = one.when or {}
                one.when.setdefault(truth, []).append(new)
            one.after.append(new)
        return new

    def run(self, statements, before):
        for statement in statements:
            before = self.step(statement, before)
        return before

    def expression(self, atom, node, statement):
        """The events of an expression that assigns nothing but at its top"""
        if node.kind == "assign":
            left, right = node.parts
            self.reads(atom, right, (node,), statement)
            if left.kind == "name" and left.value in self.variables:
                atom.events.append(("def" if node.value == "=" else "both", left.value, left))
            else:
                self.reads(atom, left, (node,), statement)
        elif node.kind in ("postfix", "unary") and node.value in ("++", "--") and node.parts[0].kind == "name" \
                and node.parts[0].value in self.variables:
            atom.events.append(("both", node.parts[0].value, node.parts[0]))
        else:
            self.reads(atom, node, (), statement)

    def reads(self, atom, node, path, statement):
        written = []

        def visit(node, path):
            if node.kind == "name":
                if node.value in self.variables:
                    atom.events.append(("use", node.value, Slot(node, path, statement)))
                return
            if node.kind == "assign" or node.kind in ("postfix", "unary") and node.value in ("++", "--") \
                    and (path and not isinstance(path[0], Statement) or node.parts[0].kind == "name"
                         and node.parts[0].value in self.variables):
                raise Unreadable("an assignment inside an expression")
            if node.kind == "unary" and node.value == "&" and node.parts[0].kind == "name":
                if node.parts[0].value in self.variables:
                    if not path or path[-1].kind != "call":
                        raise Unreadable("a variable's address kept")
                    written.append((node.parts[0].value, node.parts[0], path[-1], path[-1].parts.index(node) - 1))
                return
            for part in node.parts:
                visit(part, path + (node,))
        visit(node, path)
        atom.events += [("both",) + one for one in written]

    def step(self, statement, before):
        kind = statement.kind
        if kind == "declare":
            atom = self.atom(statement, before)
            for name, _, value in statement.names:
                if value is not None and value.kind != "number" and not (value.kind == "name"
                                                                         and value.value not in self.variables):
                    self.reads(atom, value, (statement,), statement)
                atom.events.append(("def", name))
            return [atom]
        if kind == "expression":
            atom = self.atom(statement, before)
            self.expression(atom, statement.expressions[0], statement)
            return [atom]
        if kind == "return":
            atom = self.atom(statement, before)
            for value in statement.expressions:
                self.reads(atom, value, (statement,), statement)
            self.ends.append(atom)
            return []
        if kind == "block":
            return self.run(statement.body, before)
        if kind == "jump":
            if statement.value is None:
                return before
            if statement.value not in ("break", "continue"):
                raise Unreadable(statement.value)
            (self.breaks if statement.value == "break" else self.continues)[-1].extend(before)
            return []
        if kind == "if":
            atom = self.atom(statement, before)
            self.reads(atom, statement.expressions[0], (statement,), statement)
            return self.run(statement.body, [(atom, True)]) + (self.run(statement.other, [(atom, False)])
                                                               if statement.other else [(atom, False)])
        if kind == "switch":
            atom = self.atom(statement, before)
            self.reads(atom, statement.expressions[0], (statement,), statement)
            self.breaks.append([])
            before, default = [], False
            for inner in statement.body[0].body:
                if inner.kind == "case":
                    default = default or not inner.expressions
                    if atom not in before:
                        before = before + [atom]
                else:
                    before = self.step(inner, before)
            return before + self.breaks.pop() + ([] if default else [atom])
        if kind in ("do", "while", "for"):
            return self.loop(statement, before)
        raise Unreadable(kind)

    def loop(self, statement, before):
        kind = statement.kind
        self.breaks.append([])
        self.continues.append([])
        top = self.atom(None, before)
        if kind == "do":
            end = self.run(statement.body, [top])
            test = self.atom(statement, end + self.continues.pop())
            self.reads(test, statement.expressions[0], (statement,), statement)
            self.link(test, True, top)
            return [(test, False)] + self.breaks.pop()
        if kind == "while":
            test = self.atom(statement, [top])
            self.reads(test, statement.expressions[0], (statement,), statement)
            end = self.run(statement.body, [(test, True)]) if statement.body else [(test, True)]
            self.join(end + self.continues.pop(), top)
            return [(test, False)] + self.breaks.pop()
        if statement.other:
            first = statement.other[0]
            # (what a for declares for itself: its counter, whose uses are the loop's own)
            top.after.clear()
            if first.kind == "declare":
                for name, _, value in first.names:
                    self.reads(top, value, (statement,), statement)
                    if name in self.variables:
                        raise Unreadable("a for's counter with a variable's name")
            else:
                self.expression(top, first.expressions[0], statement)
        test = self.atom(statement, [top])
        if statement.expressions:
            self.reads(test, statement.expressions[0], (statement,), statement)
            end = self.run(statement.body, [(test, True)])
            step = self.atom(statement, end + self.continues.pop(), 1)
            self.expression(step, statement.expressions[1], statement)
            self.join([step], test)
            return [(test, False)] + self.breaks.pop()
        end = self.run(statement.body, [test])
        self.join(end + self.continues.pop(), test)
        return self.breaks.pop()

    def join(self, before, atom):
        for one in before:
            if isinstance(one, tuple):
                self.link(one[0], one[1], atom)
            else:
                one.after.append(atom)

    @staticmethod
    def link(one, truth, atom):
        one.when = one.when or {}
        one.when.setdefault(truth, []).append(atom)
        one.after.append(atom)


class Variable:
    __slots__ = ("name", "type", "param")

    def __init__(self, name, type_, param):
        self.name, self.type, self.param = name, type_, param


def variables_of(function):
    """The function's own variables of a plain unsigned type: what it declares, what it takes by value"""
    found = {name: Variable(name, kind, True) for kind, stars, name, _, _ in function.params if not stars}
    for statement in function.body:
        if statement.kind == "declare":
            for name, stars, _ in statement.names:
                if stars or name in found:
                    raise Unreadable(name)
                found[name] = Variable(name, statement.type, False)
    for statement in function.body:
        for inner in statement.walk():
            if inner.kind == "declare" and inner not in function.body:
                raise Unreadable("a declaration inside")
    return found


# ---- what is known of the variables at each step ----

class Reached:
    """Every definition of the variables, and which of them reach each use"""

    def __init__(self, way):
        self.way = way
        self.definitions = []            # (atom, event number)
        self.number = {}
        masks = Counter()
        for atom in way.atoms:
            for place, event in enumerate(atom.events):
                if event[0] in ("def", "both"):
                    number = len(self.definitions)
                    self.number[atom.index, place] = number
                    self.definitions.append((atom, place))
                    masks[event[1]] |= 1 << number
        self.masks = masks
        self.states = states = [0] * len(way.atoms)    # (at each atom's start: a bit a definition)
        pending = [way.entry]
        seen = set()
        while pending:
            atom = pending.pop()
            state = states[atom.index]
            for place, event in enumerate(atom.events):
                if event[0] != "use":
                    state = state & ~masks[event[1]] | 1 << self.number[atom.index, place]
            for after in atom.after:
                if state & ~states[after.index] or after.index not in seen:
                    states[after.index] |= state
                    seen.add(after.index)
                    pending.append(after)
        self.uses = {}                   # definition -> [(atom, place)] it reaches
        self.reaching = {}               # (atom, place) -> how many definitions reach that use
        self.live = seen | {0}
        for atom in way.atoms:
            if atom.index not in self.live:
                continue
            state = states[atom.index]
            for place, event in enumerate(atom.events):
                if event[0] in ("use", "both"):
                    here = state & masks[event[1]]
                    self.reaching[atom.index, place] = bin(here).count("1")
                    while here:
                        low = here & -here
                        self.uses.setdefault(low.bit_length() - 1, []).append((atom, place))
                        here ^= low
                if event[0] != "use":
                    state = state & ~masks[event[1]] | 1 << self.number[atom.index, place]


def bare(node):
    while node.kind == "paren":
        node = node.parts[0]
    return node


def number_of(node):
    """The value of a number, or None"""
    node = bare(node)
    return int(node.value.rstrip("uUlL"), 0) if node.kind == "number" else None


def is_constant(node, variables):
    """A number, or the name of one (or of one of an array's places, OBJECT_ADDRESS(14))"""
    node = bare(node)
    if node.kind == "call" and node.parts[0].kind == "name" and node.parts[0].value.endswith("_ADDRESS"):
        return all(part.kind == "number" for part in node.parts[1:])
    return node.kind == "number" or node.kind == "name" and node.value not in variables \
        and CONSTANT.match(node.value) is not None and not CONTROL.match(node.value)


SAME_BITS = {"+", "-", "*", "&", "|", "^"}      # (their low 32 bits come from their operands' alone, signed or not)


def converted(slot):
    """True where a constant of the same value gives what the variable gives there: a variable narrower than an int is
    an int in an expression, a constant with a 'u' is not, which only a comparison, a division or a right shift can tell,
    and a sum used as an index"""
    node, straight = slot.node, True
    for at in range(len(slot.path) - 1, -1, -1):
        outer = slot.path[at]
        if isinstance(outer, Statement):
            return outer.kind != "switch"
        kind = outer.kind
        if kind == "paren":
            pass
        elif kind == "cast":
            return outer.value in c_text.TYPES
        elif kind == "call":
            function = outer.parts[0]
            return function.kind == "name" and not re.fullmatch(r"[A-Z][A-Z0-9_]*", function.value)
        elif kind == "assign":
            return outer.parts[1] is node and outer.value in ("=", "+=", "-=", "&=", "|=", "^=")
        elif kind == "binary" and outer.value in SAME_BITS:
            straight = False
        elif kind == "binary" and outer.value == "<<":
            if outer.parts[1] is node:
                return straight
            straight = False
        elif kind == "binary" and outer.value in ("==", "!=", "&&", "||"):
            return True
        elif kind == "unary" and outer.value in ("-", "~"):
            straight = False
        elif kind == "unary" and outer.value == "!":
            return True
        else:
            return False
        node = outer
    return True


def fits(node, type_):
    if bare(node).kind == "number":
        return number_of(node) >> UNSIGNED[type_] == 0
    return UNSIGNED[type_] >= 16


# ---- the changes ----

class Changes:
    def __init__(self, function, results=None, program=None):
        self.function = function
        self.program = program
        self.results = results or {}     # function name -> the type it returns
        self.count = Counter()
        self.gone = set()
        self.apart = set()              # the variables told_apart() made

    def look(self):
        self.variables = variables_of(self.function)
        self.way = Way(self.function, self.variables)
        self.reached = Reached(self.way)

    def assignment(self, atom):
        """(name, value) of the step "name = value;", or None"""
        statement = atom.statement
        if statement is None or statement.kind != "expression" or id(statement) in self.gone:
            return None
        node = statement.expressions[0]
        if node.kind == "assign" and node.value == "=" and node.parts[0].kind == "name" \
                and node.parts[0].value in self.variables:
            return node.parts[0].value, node.parts[1]
        return None

    def assigned(self, atom, place):
        """assignment(), where the step's event 'place' is what sets its name: "found = look(&object);" sets two variables"""
        pair = self.assignment(atom)
        return pair if pair is not None and atom.events[place][1] == pair[0] else None

    def run(self):
        for _ in range(1000):
            self.look()
            if not (self.known() or self.dead() or self.propagate() or self.answers() or self.stepped()
                    or self.coalesce() or self.unpacked() or self.wrapped()
                    or self.turned() or self.tested() or self.told_apart()):
                break
            self.tidy()    # (one at a time: each looks at the function as the one before left it)
        return self.count

    # ---- set to what it is ----

    def told(self, node, truth, found):
        """What a condition says of the variables where it is 'truth': {name: value}"""
        node = bare(node)
        if node.kind == "unary" and node.value == "!":
            self.told(node.parts[0], not truth, found)
        elif node.kind == "binary" and node.value == ("&&" if truth else "||"):
            for part in node.parts:
                self.told(part, truth, found)
        elif node.kind == "binary" and node.value == ("==" if truth else "!="):
            left, right = bare(node.parts[0]), number_of(node.parts[1])
            if left.kind == "name" and left.value in self.variables and right is not None:
                found[left.value] = right
        elif node.kind == "name" and not truth and node.value in self.variables:
            found[node.value] = 0

    def known(self):
        states = {self.way.entry.index: {}}
        pending = [self.way.entry]
        while pending:
            atom = pending.pop()
            state = self.follow(atom, dict(states[atom.index]))
            for truth, afters in ([(None, atom.after)] if atom.when is None else
                                  [(True, atom.when.get(True, ())), (False, atom.when.get(False, ()))]):
                there = state
                if truth is not None and atom.number == 0:
                    there = dict(state)
                    if not any(event[0] != "use" for event in atom.events):
                        self.told(atom.statement.expressions[0], truth, there)
                for after in afters:
                    before = states.get(after.index)
                    new = there if before is None else {name: value for name, value in before.items()
                                                        if there.get(name) == value}
                    if before is None or new != before:
                        states[after.index] = dict(new)
                        pending.append(after)
        done = 0
        for atom in self.way.atoms:
            if atom.index not in states:
                continue
            pair = self.assignment(atom)
            if pair and number_of(pair[1]) is not None and states[atom.index].get(pair[0]) == number_of(pair[1]):
                self.gone.add(id(atom.statement))
                done += 1
            for event in atom.events:
                # (an answer handed to a routine where what was tested before says it is no)
                if event[0] == "use" and ANSWERS.match(event[1]) and states[atom.index].get(event[1]) == 0 \
                        and event[2].path and isinstance(event[2].path[-1], Expression) \
                        and event[2].path[-1].kind == "call":
                    node = event[2].node
                    node.kind, node.value, node.parts = "number", "0u", []
                    done += 1
                    break
        self.count["known"] += done
        return bool(done)

    def follow(self, atom, state):
        for event in atom.events:
            if event[0] != "use":
                state.pop(event[1], None)
        pair = self.assignment(atom)
        if pair and number_of(pair[1]) is not None and fits(pair[1], self.variables[pair[0]].type):
            state[pair[0]] = number_of(pair[1])
        return state

    # ---- another name of the same ----

    def propagate(self):
        done = 0
        changed = set()                  # (the variables this round has touched: the rest of what it knew stands)
        for number, (atom, place) in enumerate(self.reached.definitions):
            if atom.index not in self.reached.live:
                continue
            pair = self.assignment(atom)
            if pair is None:
                continue
            name, value = pair[0], bare(pair[1])
            uses = self.reached.uses.get(number, [])
            if not uses or name in changed or any(self.reached.reaching[one.index, at] != 1
                                                  or one.events[at][0] != "use" for one, at in uses):
                continue
            slots = [one.events[at][2] for one, at in uses]
            if is_constant(value, self.variables):
                if not fits(value, self.variables[name].type) or not all(converted(slot) for slot in slots) \
                        or value.kind == "number" and len(slots) > NUMBER_USES:
                    continue
            elif value.kind == "name" and value.value in self.variables and value.value != name:
                if self.variables[value.value].type != self.variables[name].type or value.value in changed \
                        or not self.stands(atom, name, value.value):
                    continue
                if self.better(name, value.value) and self.renamed(value.value, name):
                    changed |= {name, value.value}
                    done += 1
                    self.count["renamed"] += 1
                    continue
                changed.add(value.value)
            else:
                continue
            for slot in slots:
                slot.node.kind, slot.node.value, slot.node.parts = value.kind, value.value, value.parts
            self.gone.add(id(atom.statement))
            changed.add(name)
            done += 1
            self.count["constant" if is_constant(value, self.variables) else "copy"] += 1
        return bool(done)

    def stands(self, atom, name, source):
        """True if 'source' is what it was at 'atom' (name = source) wherever 'name' is read from there"""
        seen, pending = set(), [(after, False) for after in atom.after]
        while pending:
            one, written = pending.pop()
            if (one.index, written) in seen:
                continue
            seen.add((one.index, written))
            ended = False
            for event in one.events:
                if event[1] == name:
                    if event[0] == "use" and written:
                        return False
                    if event[0] != "use":
                        ended = True
                        break
                elif event[1] == source and event[0] != "use":
                    written = True
            if not ended:
                pending += [(after, written) for after in one.after]
        return True

    def better(self, name, source):
        """True if 'name', a copy of 'source', says more than it"""
        return not self.variables[source].param and plainness(source) > plainness(name)

    def renamed(self, old, new):
        """The variable 'old' called 'new', where the copy new = old is all 'new' ever is; False if it cannot be"""
        if sum(1 for atom in self.way.atoms for event in atom.events
               if event[0] != "use" and event[1] == new and atom.statement is not None
               and atom.statement.kind != "declare") != 1 or self.variables[new].param:
            return False
        for statement in self.function.body:
            for inner in statement.walk():
                for expression in inner.expressions:
                    for node in expression.walk():
                        if node.kind == "name" and node.value == old:
                            node.value = new
        self.strip_copies(new)
        return True

    def strip_copies(self, name):
        for atom in self.way.atoms:
            pair = self.assignment(atom)
            if pair and pair[0] == name and bare(pair[1]).kind == "name" and bare(pair[1]).value == name:
                self.gone.add(id(atom.statement))

    # ---- a copy of what is stepped ----

    def lists(self):
        """Where each statement is: {id: (the list it is in, its place there)}"""
        found = {}

        def visit(statements):
            for place, statement in enumerate(statements):
                found[id(statement)] = (statements, place)
                visit(statement.body)
                visit(statement.other)
        visit(self.function.body)
        return found

    def stepped(self):
        """"before = left; left = before - 1u; ... while (before != 1u);" is "left--; ... while (left != 0u);", and
        "at = list; list = at + 1u; ... BYTE(at) ..." is "... BYTE(list) ...; list++;": the step after what reads the
        value it had, where nothing in between looks at the variable or leaves"""
        lists = self.lists()
        for number, (atom, place) in enumerate(self.reached.definitions):
            pair = self.assignment(atom)
            if pair is None or atom.index not in self.reached.live or bare(pair[1]).kind != "name":
                continue
            old, name = pair[0], bare(pair[1]).value
            if name not in self.variables or name == old or self.variables[old].type != self.variables[name].type:
                continue
            around, at = lists[id(atom.statement)]
            if at + 1 >= len(around) or len(atom.after) != 1 or atom.after[0].statement is not around[at + 1]:
                continue
            step = atom.after[0]
            by = self.step_of(step, name, old)
            uses = self.reached.uses.get(number, [])
            if by is None or any(self.reached.reaching[one.index, spot] != 1 or one.events[spot][0] != "use"
                                 for one, spot in uses):
                continue
            slots = [one.events[spot][2] for one, spot in uses if one is not step]
            if not slots:
                continue
            mark, count = by
            tests = [self.moved_test(slot, mark, count, self.variables[name].type) for slot in slots]
            if None not in tests and self.stands(step, old, name):
                for slot, value in zip(slots, tests):
                    slot.path[-1].parts[1] = Expression("number", value, [], 0, 0)
                    slot.node.value = name
            else:
                last = self.last_reader(around, at + 2, slots, name)
                if last is None:
                    continue
                for slot in slots:
                    slot.node.value = name
                around.insert(last, around.pop(at + 1))    # (after 'last': the step is gone from before it)
            step.statement.expressions[0] = steps(name, mark, count)
            self.gone.add(id(atom.statement))
            self.count["stepped"] += 1
            return True
        return False

    def step_of(self, atom, name, old):
        """(mark, number) of the step "name = old + number;", or None"""
        pair = self.assignment(atom)
        if pair is None or pair[0] != name:
            return None
        value = bare(pair[1])
        if value.kind != "binary" or value.value not in ("+", "-") or bare(value.parts[1]).kind != "number" \
                or bare(value.parts[0]).kind != "name" or bare(value.parts[0]).value != old:
            return None
        return value.value, number_of(value.parts[1])

    @staticmethod
    def moved_test(slot, mark, count, type_):
        """What a "before == N" compares with once it looks at the variable after its step, or None"""
        if not slot.path or isinstance(slot.path[-1], Statement):
            return None
        outer = slot.path[-1]
        if outer.kind != "binary" or outer.value not in ("==", "!=") or outer.parts[0] is not slot.node:
            return None
        against = number_of(outer.parts[1])
        if against is None:
            return None
        against += count if mark == "+" else -count
        if not 0 <= against < 1 << UNSIGNED[type_]:
            return None
        return f"{against}u" if against < 10 else f"0x{against:X}u"

    def last_reader(self, statements, first, slots, name):
        """The place of the last of 'statements' that has one of 'slots', where all of them are there and nothing from
        'first' to it looks at 'name' or leaves; None otherwise"""
        wanted = {id(slot.statement) for slot in slots}
        last = None
        for place in range(first, len(statements)):
            inside_it = {id(inner) for inner in statements[place].walk()}
            if statements[place].kind == "case":
                break
            for inner in statements[place].walk():
                if inner.kind in ("return", "jump"):
                    inside_it = None
                    break
                for expression in inner.expressions:
                    if any(node.kind == "name" and node.value == name for node in expression.walk()):
                        inside_it = None
                        break
                if inside_it is None:
                    break
            if inside_it is None:
                break
            if wanted & inside_it:
                wanted -= inside_it
                last = place
            if not wanted:
                return last
        return None

    # ---- one variable for two ----

    def coalesce(self):
        live = self.liveness()
        writes = Counter(event[1] for atom in self.way.atoms for event in atom.events
                         if event[0] != "use" and not (atom.statement is not None and atom.statement.kind == "declare"))
        for atom in self.way.atoms:
            pair = self.assignment(atom)
            if pair is None or bare(pair[1]).kind != "name":
                continue
            one, other = pair[0], bare(pair[1]).value
            if other not in self.variables or one == other or self.variables[one].param or self.variables[other].param \
                    or self.variables[one].type != self.variables[other].type:
                continue
            if min(writes[one], writes[other]) > 1 and stem(one) != stem(other):
                continue
            if self.meet(one, other, live):
                continue
            kept, lost = (one, other) if (plainness(one), -writes[one]) <= (plainness(other), -writes[other]) \
                else (other, one)
            for statement in self.function.body:
                for inner in statement.walk():
                    for expression in inner.expressions:
                        for node in expression.walk():
                            if node.kind == "name" and node.value == lost:
                                node.value = kept
            self.strip_copies(kept)
            self.count["joined"] += 1
            return True
        return False

    def liveness(self):
        """What is read later, after each step: {atom's index: set of names}"""
        before = [set() for _ in self.way.atoms]
        changed = True
        while changed:
            changed = False
            for atom in reversed(self.way.atoms):
                live = set().union(*(before[after.index] for after in atom.after)) if atom.after else set()
                for event in reversed(atom.events):
                    if event[0] == "def":
                        live.discard(event[1])
                    else:
                        live.add(event[1])
                if live != before[atom.index]:
                    before[atom.index] = live
                    changed = True
        return before

    def meet(self, one, other, before):
        """True if one of the two is written, with something else, while the other is still to be read"""
        for atom in self.way.atoms:
            live = set().union(*(before[after.index] for after in atom.after)) if atom.after else set()
            pair = self.assignment(atom)
            copied = pair is not None and bare(pair[1]).kind == "name" and {pair[0], bare(pair[1]).value} == {one, other}
            for event in reversed(atom.events):
                if event[0] != "use" and not copied and not (atom.statement is not None
                                                             and atom.statement.kind == "declare"):
                    if event[1] == one and other in live or event[1] == other and one in live:
                        return True
                if event[0] == "def":
                    live.discard(event[1])
                else:
                    live.add(event[1])
        return False

    # ---- an answer tested where it comes ----

    def answers(self):
        done = 0
        for number, (atom, place) in enumerate(self.reached.definitions):
            pair = self.assigned(atom, place)
            uses = self.reached.uses.get(number, [])
            if pair is None or atom.index not in self.reached.live or len(uses) != 1 \
                    or not (ANSWERS.match(pair[0]) or pair[0] in self.apart):
                continue
            (use, at), = uses
            value = pair[1]
            if use.events[at][0] == "use" and self.reached.reaching[use.index, at] == 1 and atom.after == [use] \
                    and use.statement is not None and use.statement.kind == "if" and len(use.events) == 1 \
                    and use.statement.expressions[0] is use.events[at][2].node and self.plain(value) \
                    and bare(value).kind == "binary" and bare(value).value in OPPOSITE:
                use.statement.expressions[0] = bare(value)    # (a comparison only the if after it looks at)
                self.gone.add(id(atom.statement))
                done += 1
                continue
            if use.events[at][0] != "use" or self.reached.reaching[use.index, at] != 1 or use not in atom.after \
                    or value.kind != "call" or value.parts[0].kind != "name" \
                    or self.results.get(value.parts[0].value) != self.variables[pair[0]].type:
                continue
            slot = use.events[at][2]
            if len(slot.path) > 2 or len(use.events) != 1:
                continue
            if len(slot.path) == 2 and not (slot.path[1].kind == "binary" and slot.path[1].value in ("==", "!=")
                                            and number_of(slot.path[1].parts[1]) == 0):
                continue
            statement = slot.path[0]
            if not isinstance(statement, Statement) or statement.kind not in ("return", "if") or atom.after != [use]:
                continue
            if statement.kind == "return" and self.function.type != self.variables[pair[0]].type:
                continue
            slot.node.kind, slot.node.value, slot.node.parts = value.kind, value.value, value.parts
            self.gone.add(id(atom.statement))
            done += 1
        self.count["answers"] += done
        return bool(done)

    def only_use(self, number):
        """(step, slot) of the one read a write reaches, if nothing else reaches it, or None"""
        uses = self.reached.uses.get(number, [])
        if len(uses) != 1:
            return None
        (use, at), = uses
        if use.events[at][0] != "use" or self.reached.reaching[use.index, at] != 1:
            return None
        return use, use.events[at][2]

    def unpacked(self):
        """"saved = (negative << 7) | (zero << 6); ... (saved >> 6) & 1u" is "saved = zero; ... saved"."""
        for number, (atom, place) in enumerate(self.reached.definitions):
            pair = self.assigned(atom, place)
            uses = self.reached.uses.get(number, [])
            if pair is None or not uses or any(self.reached.reaching[one.index, at] != 1
                                               or one.events[at][0] != "use" for one, at in uses):
                continue
            terms = {}
            for term in alternatives(pair[1]):
                term = bare(term)
                if term.kind == "binary" and term.value == "<<" \
                        and (bare(term.parts[0]).kind == "name" or number_of(term.parts[0]) in (0, 1)) \
                        and number_of(term.parts[1]) is not None and number_of(term.parts[1]) not in terms:
                    terms[number_of(term.parts[1])] = bare(term.parts[0])
                else:
                    terms = {}
                    break
            if len(terms) < 2 or not all(number_of(term) is not None or self.yes_or_no(atom, term.value)
                                             for term in terms.values()):
                continue
            places, wanted = [], set()
            for one, at in uses:
                path = one.events[at][2].path
                around = [node for node in path if isinstance(node, Expression) and node.kind != "paren"][-2:]
                if len(around) != 2 or around[1].kind != "binary" or around[1].value != ">>" \
                        or around[0].kind != "binary" or around[0].value != "&" or number_of(around[0].parts[1]) != 1 \
                        or bare(around[0].parts[0]) is not around[1] or bare(around[1].parts[0]) is not one.events[at][2].node:
                    break
                wanted.add(number_of(around[1].parts[1]))
                places.append((around[0], one.events[at][2].node))
            if len(places) != len(uses) or len(wanted) != 1 or not wanted <= set(terms):
                continue
            atom.statement.expressions[0].parts[1] = terms[wanted.pop()]
            for node, name in places:
                node.kind, node.value, node.parts = name.kind, name.value, []
            self.count["unpacked"] += 1
            return True
        return False

    def yes_or_no(self, atom, name):
        """True if the variable read at 'atom' is 0 or 1 whatever set it"""
        if name not in self.variables:
            return False
        found = [one for one, (_, place) in enumerate(self.reached.definitions)
                 if self.reached.definitions[one][0].events[place][1] == name
                 and any(use is atom for use, _ in self.reached.uses.get(one, []))]
        for one in found:
            pair = self.assignment(self.reached.definitions[one][0])
            if pair is None:
                return False
            value = bare(pair[1])
            if not (number_of(value) in (0, 1) or value.kind == "binary" and value.value in OPPOSITE
                    or value.kind == "call" and said(value.parts[0]) == "parity8"
                    or value.kind == "binary" and value.value == ">>" and number_of(value.parts[1]) == 7
                    and bare(value.parts[0]).kind == "name" and bare(value.parts[0]).value in self.variables
                    and self.variables[bare(value.parts[0]).value].type == "uint8_t"):
                return False
        return bool(found)

    def wrapped(self):
        """The carry of a sum in place asked for after it: a sum that wrapped is less than what was added"""
        for number, (atom, place) in enumerate(self.reached.definitions):
            pair = self.assigned(atom, place)
            only = self.only_use(number)
            if pair is None or only is None or len(atom.after) != 1 or not ANSWERS.match(pair[0]):
                continue
            value = bare(pair[1])
            if value.kind != "binary" or value.value != "<" or value.parts[1].kind != "name":
                continue
            word = value.parts[1].value
            kind = self.variables[word].type if word in self.variables else None
            step = atom.after[0].statement
            if kind not in ("uint8_t", "uint16_t") or step is None or step.kind != "expression" \
                    or step.expressions[0].kind != "assign" or step.expressions[0].value != "+=" \
                    or said(step.expressions[0].parts[0]) != word:
                continue
            added = step.expressions[0].parts[1]
            if not number_of(added) or said(value.parts[0]) != f"({kind})({word} + {said(added)})" \
                    or number_of(added) >> UNSIGNED[kind]:
                continue
            use, slot = only
            now = atom.after[0]
            while now is not use:
                now = now.after[0] if len(now.after) == 1 else None
                if now is None or any(event[0] != "use" and event[1] == word for event in now.events):
                    break
            if now is not use:
                continue
            node, sign = slot.node, "<"
            above = slot.path[-1] if slot.path and isinstance(slot.path[-1], Expression) else None
            if above is not None:
                if above.kind != "binary" or above.value not in ("==", "!=") or number_of(above.parts[1]) != 0:
                    continue
                node, sign = above, ">=" if above.value == "==" else "<"
            elif not isinstance(slot.path[-1], Statement) or slot.path[-1].kind != "if":
                continue
            node.kind, node.value = "binary", sign
            node.parts = [Expression("name", word, [], 0, 0), added]
            self.gone.add(id(atom.statement))
            self.count["wrapped"] += 1
            return True
        return False

    def turned(self):
        """"carry = high & 1u; high = high >> 1; low = (low >> 1) | (carry << 7)": the byte below first, no carry"""
        for number, (atom, place) in enumerate(self.reached.definitions):
            pair = self.assigned(atom, place)
            only = self.only_use(number)
            if pair is None or only is None or not ANSWERS.match(pair[0]) or not self.plain(pair[1]) \
                    or len(atom.after) != 1 or atom.after[0].after != [only[0]]:
                continue
            between, use = atom.after[0], only[0]
            first, second = self.assignment(between), self.assignment(use)
            if first is None or second is None or first[0] == second[0] or not self.plain(first[1]) \
                    or not self.plain(second[1]) or mentions(first[1], second[0]) or mentions(second[1], first[0]) \
                    or mentions(first[1], pair[0]) or not mentions(pair[1], first[0]) or mentions(pair[1], second[0]):
                continue
            body, at = self.lists()[id(between.statement)]
            if at + 1 >= len(body) or body[at + 1] is not use.statement:
                continue
            node, value = only[1].node, bare(pair[1])
            node.kind, node.value, node.parts = "paren", None, [value]
            body[at], body[at + 1] = body[at + 1], body[at]
            self.gone.add(id(atom.statement))
            self.count["turned"] += 1
            return True
        return False

    def tested(self):
        """The test of what was just worked out for an answer ("found = height < floor; if (height < floor)") as one of the answer"""
        done = 0
        for atom in self.way.atoms:
            pair = self.assignment(atom)
            if pair is None or not ANSWERS.match(pair[0]) or len(atom.after) != 1 or not self.plain(pair[1]) \
                    or bare(pair[1]).kind != "binary" or bare(pair[1]).value not in OPPOSITE:
                continue
            test = atom.after[0].statement
            if test is None or test.kind != "if" or said(test.expressions[0]) != said(pair[1]) \
                    or any(event[1] == pair[0] for event in atom.after[0].events):
                continue
            test.expressions[0] = Expression("name", pair[0], [], 0, 0)
            done += 1
        self.count["tested"] += done
        return bool(done)

    def told_apart(self):
        """The answers one flag's variable keeps that have nothing to do with each other, a variable each"""
        if self.program is None:
            return False
        for name in sorted(self.variables):
            variable = self.variables[name]
            if not ANSWERS.match(name) or variable.param:
                continue
            groups = self.groups(name)
            taken = {node.value for statement in self.function.body for inner in statement.walk()
                     for expression in inner.expressions for node in expression.walk() if node.kind == "name"}
            taken |= set(self.variables) | {parameter for _, _, parameter, _, _ in self.function.params}
            named = []
            for definitions, uses in groups:
                called = self.called(name, definitions, uses)
                if called is not None and called not in taken and not self.program.taken(called):
                    named.append((called, definitions, uses))
            if not named:
                continue
            for called, definitions, uses in named:
                for atom, place in definitions + uses:
                    event = atom.events[place]
                    if len(event) > 2:
                        (event[2].node if isinstance(event[2], Slot) else event[2]).value = called
            for statement in self.function.body:
                if statement.kind == "declare":
                    for at, (one, stars, value) in enumerate(statement.names):
                        if one == name:
                            # (one that keeps what the variable starts from starts from it too)
                            first = {called for called, definitions, _ in named
                                     if any(atom.statement is statement for atom, _ in definitions)}
                            for called in sorted({called for called, _, _ in named}, reverse=True):
                                statement.names.insert(at + 1, (called, stars, value if called in first
                                                                else Expression("number", "0", [], 0, 0)))
                            break
            self.count["apart"] += len(named)
            self.apart |= {called for called, _, _ in named}
            return True
        return False

    def groups(self, name):
        """The writes of a variable that reach a same read, and those reads: [(writes, reads)] of (atom, event place).
        A routine handed the variable to write reads it too, unless it always writes it first"""
        parents = {}

        def top(one):
            while parents.setdefault(one, one) != one:
                one = parents[one]
            return one
        reads = {}
        for number, (atom, place) in enumerate(self.reached.definitions):
            if atom.events[place][1] != name or atom.index not in self.reached.live:
                continue
            top(number)
            for use, at in self.reached.uses.get(number, []):
                event = use.events[at]
                if event[0] == "both":
                    if len(event) > 3 and not self.program.keeps(event[3], event[4]):
                        continue
                    parents[top(number)] = top(self.reached.number[use.index, at])
                else:
                    first = reads.setdefault((use.index, at), (number, use, at))[0]
                    parents[top(number)] = top(first)
        found = {}
        for number in parents:
            found.setdefault(top(number), ([], []))[0].append(self.reached.definitions[number])
        for number, use, at in reads.values():
            found[top(number)][1].append((use, at))
        return [found[key] for key in sorted(found)]

    def called(self, name, definitions, uses):
        """What a group says: what every routine that gives it calls it, or the parameters that take it; None if they
        do not agree, or if it is what the function itself hands back"""
        given, taken = set(), set()
        for atom, place in definitions:
            event = atom.events[place]
            if atom.statement is not None and atom.statement.kind == "declare":
                if any(one == name and value is not None and number_of(value) != 0
                       for one, _, value in atom.statement.names):
                    return None
            elif len(event) > 3:
                given.add(self.program.parameter(event[3], event[4]))
            else:
                pair = self.assignment(atom)
                value = None if pair is None else bare(pair[1])
                if value is None:
                    return None
                if value.kind == "call":
                    given.add(self.program.answer(value, name))
                elif value.kind != "number":
                    given.add("")
        for use, at in uses:
            slot = use.events[at][2]
            if slot.path and isinstance(slot.path[0], Statement) and slot.path[0].kind == "return" \
                    or slot.path and isinstance(slot.path[0], Expression) and slot.path[0].kind == "assign":
                return None
            if slot.path and isinstance(slot.path[-1], Expression) and slot.path[-1].kind == "call":
                taken.add(self.program.parameter(slot.path[-1], slot.path[-1].parts.index(slot.node) - 1))
        for said_by in (given, taken):
            said_by.discard(None)
            if len(said_by) == 1 and "" not in said_by:
                called = next(iter(said_by))
                return None if ANSWERS.match(called) else called
        return None

    # ---- what nothing reads ----

    def plain(self, node):
        """True if working the expression out does nothing else and reads no memory"""
        return all(part.kind in ("number", "paren", "cast", "binary", "unary", "ternary")
                   and not (part.kind == "unary" and part.value in ("*", "&"))
                   or part.kind == "call" and said(part.parts[0]) == "parity8"
                   or part.kind == "name" and (part.value in self.variables or part.value == "parity8"
                                               or is_constant(part, self.variables))
                   for part in node.walk())

    def dead(self):
        done = 0
        for number, (atom, place) in enumerate(self.reached.definitions):
            pair = self.assignment(atom)
            if pair is not None and (not self.reached.uses.get(number) and atom.index in self.reached.live
                                     and self.plain(pair[1])
                                     or bare(pair[1]).kind == "name" and bare(pair[1]).value == pair[0]):
                self.gone.add(id(atom.statement))
                done += 1
        self.count["dead"] += done
        return bool(done)

    def in_place(self):
        """"left = left - 1u;", which a variable read where its copy was leaves behind, as "left--;\""""
        for statement in self.function.body:
            for inner in statement.walk():
                if inner.kind in ("if", "while", "do"):
                    inner.expressions[0] = once(inner.expressions[0])
                inner.expressions = [worked_out(expression) for expression in inner.expressions] \
                    if inner.kind not in ("declare", "case") else inner.expressions
                node = inner.expressions[0] if inner.kind == "expression" else None
                if node is None or node.kind != "assign" or node.value != "=" or node.parts[0].kind != "name" \
                        or node.parts[0].value not in self.variables:
                    continue
                value = bare(node.parts[1])
                if value.kind != "binary" or value.value not in ("+", "-", "&", "|", "^", ">>", "<<") \
                        or value.parts[0].kind != "name" or value.parts[0].value != node.parts[0].value:
                    continue
                if value.value in "+-" and number_of(value.parts[1]) is not None:
                    inner.expressions[0] = steps(node.parts[0].value, value.value, number_of(value.parts[1]))
                else:
                    inner.expressions[0] = Expression("assign", value.value + "=", [node.parts[0], value.parts[1]], 0, 0)

    def tidy(self):
        """The statements that are gone out of the tree, and what they leave empty"""
        self.in_place()
        self.function.body = self.cleaned(self.function.body)
        named = Counter(node.value for statement in self.function.body for inner in statement.walk()
                        if inner.kind != "declare" for expression in inner.expressions for node in expression.walk()
                        if node.kind == "name")
        named.update(node.value for statement in self.function.body for inner in statement.walk()
                     if inner.kind == "for" and inner.other for expression in inner.other[0].expressions
                     for node in expression.walk() if node.kind == "name")
        body = []
        for statement in self.function.body:
            if statement.kind == "declare":
                statement.names = [one for one in statement.names if named[one[0]]]
                statement.expressions = [value for _, _, value in statement.names if value is not None]
                if not statement.names:
                    continue
            body.append(statement)
        self.function.body = body
        self.gone = set()

    def cleaned(self, statements):
        found = []
        for statement in statements:
            if id(statement) in self.gone:
                continue
            kind = statement.kind
            if kind in ("block", "do", "while", "for", "switch"):
                had = bool(statement.body)
                statement.body = self.cleaned(statement.body)
                if had and kind != "block" and not statement.body:
                    if kind == "switch":
                        raise Unreadable("a switch left with nothing")
                    empty = Statement("block", 0)
                    statement.body = [empty]
                if kind == "block" and not statement.body:
                    continue
            elif kind == "if":
                statement.body = self.branch(statement.body)
                statement.other = self.branch(statement.other)
                if not statement.body and not statement.other:
                    if not self.quiet(statement.expressions[0]):
                        only = Statement("expression", 0)
                        only.expressions = [bare(statement.expressions[0])]
                        if only.expressions[0].kind != "call":
                            raise Unreadable("a condition that does something")
                        found.append(only)
                    continue
                if not statement.body:
                    statement.expressions[0] = opposite(statement.expressions[0])
                    statement.body, statement.other = statement.other, []
                    if statement.body[0].kind == "if":
                        statement.body = [block_of(statement.body)]
                if statement.other and statement.body[0].kind == "if":
                    statement.body = [block_of(statement.body)]
            found.append(statement)
        return found

    def branch(self, statements):
        """A branch of an if with what is gone out of it: braces only where the decompiler writes them"""
        left = self.cleaned(statements)
        if len(left) == 1 and left[0].kind == "block" and len(left[0].body) == 1 \
                and left[0].body[0].kind in ("expression", "return", "jump"):
            left = left[0].body
        return left

    def quiet(self, node):
        return self.plain(node)


def block_of(statements):
    node = Statement("block", 0)
    node.body = statements
    return node


OPPOSITE = {"==": "!=", "!=": "==", "<": ">=", ">=": "<", ">": "<=", "<=": ">"}


def opposite(node, told=False):
    """The condition that is true where 'node' is not, as the decompiler writes one; 'told': what is asked with no comparison
    is true or false (after flags.py), and its opposite is "!x" """
    inner = bare(node)
    if inner.kind == "binary" and inner.value in ("==", "!=") and number_of(inner.parts[1]) == 0 \
            and inner.parts[0].kind in ("name", "call"):
        if inner.value == "==":
            return inner.parts[0]
        return Expression("binary", "==", inner.parts, 0, 0)
    if inner.kind == "binary" and inner.value in OPPOSITE:
        return Expression("binary", OPPOSITE[inner.value], inner.parts, 0, 0)
    if inner.kind == "binary" and inner.value in ("&&", "||"):
        parts = [opposite(part, told) for part in inner.parts]
        if inner.value == "||":    # (not (a || b) is !a && !b: an && inside takes no parentheses, an || does)
            parts = [Expression("paren", None, [part], 0, 0) if bare(part).kind == "binary"
                     and bare(part).value == "||" and part.kind != "paren" else part for part in parts]
        return Expression("binary", "&&" if inner.value == "||" else "||", parts, 0, 0)
    if inner.kind == "unary" and inner.value == "!":
        return inner.parts[0]
    if told and inner.kind in ("name", "call", "member", "index"):
        return Expression("unary", "!", [inner], 0, 0)
    if inner.kind in ("name", "call"):
        return Expression("binary", "==", [inner, Expression("number", "0u", [], 0, 0)], 0, 0)
    if inner.kind in ("member", "index"):
        return Expression("binary", "==", [inner, Expression("number", "0u", [], 0, 0)], 0, 0)
    return Expression("binary", "==", [Expression("paren", None, [inner], 0, 0),
                                       Expression("number", "0u", [], 0, 0)], 0, 0)


def once(node):
    """A condition without a variable it asks twice in a row: "done || done || left" is "done || left" """
    if node.kind != "binary" or node.value not in ("||", "&&"):
        return node
    terms = []

    def gather(part):
        if part.kind == "binary" and part.value == node.value:
            gather(part.parts[0])
            gather(part.parts[1])
        else:
            terms.append(part)
    gather(node)
    kept = [term for place, term in enumerate(terms) if term.kind != "name"
            or not any(other.kind == "name" and other.value == term.value for other in terms[:place])]
    if len(kept) == len(terms):
        return node
    whole = kept[0]
    for term in kept[1:]:
        whole = Expression("binary", node.value, [whole, term], 0, 0)
    return whole


def constant(node):
    """The value of an expression made of numbers alone that has the type a number ends up with in one ("u", 32 bits):
    (value, how many operations it has), or None"""
    if node.kind == "paren":
        return constant(node.parts[0])
    if node.kind == "number":
        value = number_of(node)
        return (value, 0) if value is not None and node.value[-1] in "uU" else None
    if node.kind == "cast":
        inner = constant(node.parts[0])
        bits = UNSIGNED.get(node.value)
        return None if inner is None or bits is None else (inner[0] & (1 << bits) - 1, inner[1])
    if node.kind != "binary" or node.value not in ("<<", "|", "&"):
        return None
    one, other = constant(node.parts[0]), constant(node.parts[1])
    if node.value == "<<" and number_of(node.parts[1]) is not None:
        other = number_of(node.parts[1]), 0
    if one is None or other is None:
        return None
    left = bare(node.parts[0])
    if left.kind == "cast" and left.value != "uint32_t" and (node.value == "<<" or bare(node.parts[1]).kind == "cast"):
        return None    # (worked out as an int)
    value = {"<<": lambda a, b: a << b, "|": lambda a, b: a | b, "&": lambda a, b: a & b}[node.value](one[0], other[0])
    return value & 0xFFFFFFFF, one[1] + other[1] + 1


def worked_out(node, kept=False):
    """An expression with what numbers alone make in it as one number, and without the "| 0u" that leaves where its type
    does not count ('kept': what takes the expression's value keeps the bits it wants of it)"""
    value = constant(node) if node.kind in ("binary", "paren") else None
    if value is not None and value[1]:
        return Expression("number", f"{value[0]}u" if value[0] < 10 else f"0x{value[0]:X}u", [], 0, 0)
    given = node.kind == "assign" and node.value == "=" and node.parts[1].kind != "paren"
    for place, part in enumerate(node.parts):
        below = node.kind == "cast" and node.value in UNSIGNED or node.kind == "assign" and node.value in SUMS and place == 1 \
            or kept and (node.kind == "paren" or node.kind == "binary" and node.value in ("+", "|", "&", "^"))
        node.parts[place] = worked_out(part, below)
    if node.kind == "paren" and node.parts[0].kind in ("number", "name"):
        return node.parts[0]
    if kept and node.kind == "binary" and node.value in ("|", "+"):
        for zero, other in (node.parts, node.parts[::-1]):
            if number_of(zero) == 0:
                return other
    if given:
        node.parts[1] = bare(node.parts[1])
    return node


def steps(name, mark, count):
    """"name++", "name -= 4u" """
    left = Expression("name", name, [], 0, 0)
    if count == 1:
        return Expression("postfix", mark * 2, [left], 0, 0)
    return Expression("assign", mark + "=", [left, Expression("number", f"{count}u" if count < 10 else f"0x{count:X}u",
                                                              [], 0, 0)], 0, 0)


KEEPERS = re.compile(r"(?:saved|kept|old|passed)_|_(?:copy|back|before)$")
GENERIC = {"word", "value", "byte", "number", "address", "place", "data", "result"}


def plainness(name):
    """How little a name says: one of a flag, one that only says where the value is kept, one with a number"""
    return (4 if ANSWERS.match(name) else 0) + (2 if KEEPERS.search(name) else 0) \
        + (1 if re.search(r"_\d+$", name) else 0) + (1 if name in GENERIC else 0)


def stem(name):
    return re.sub(r"_\d+$", "", KEEPERS.sub("", name))


# ---- a program ----

BODY = re.compile(r"^\{\n.*?^\}\n?", re.M | re.S)


class Program:
    """What the functions of the program say of their parameters and answers"""

    def __init__(self, texts, answers=None):
        self.answers = answers or {}     # function -> {the flag's name: what its answer in that flag says}
        self.texts = {}
        for text in texts:
            found = re.search(r"^[A-Za-z_][^\n;{}]*?(\w+)\(([^\n;{}]*)\)\n\{\n", text, re.M)
            if found:
                self.texts[found[1]] = (found[2], text)
        self.known = {}
        self.words = {name for _, text in self.texts.values()
                      for name in re.findall(r"\b(?:ram|sound)\.(\w+)", text)} | set(self.texts)

    def taken(self, name):
        return name in self.words

    def parameter(self, call, place):
        """The name of what a call hands to a parameter (what a pointer points at), or None"""
        function = call.parts[0].value if call.parts[0].kind == "name" else None
        if function not in self.texts:
            return None
        words = [word.split() for word in self.texts[function][0].split(",")]
        if place >= len(words) or not words[place]:
            return None
        word = words[place][-1]
        name = word.lstrip("*")
        return re.sub(r"^p_", "", name) if word.startswith("*") else name

    def answer(self, call, flag):
        function = call.parts[0].value if call.parts[0].kind == "name" else None
        return self.answers.get(function, {}).get(re.sub(r"_?\d+$", "", flag))

    def keeps(self, call, place):
        """True if the routine can read, or leave as it is, what the pointer it is handed there points at"""
        function = call.parts[0].value if call.parts[0].kind == "name" else None
        if function not in self.texts:
            return True
        if (function, place) not in self.known:
            self.known[function, place] = True    # (while it is worked out: a routine that calls itself)
            self.known[function, place] = self.reads_first(function, place)
        return self.known[function, place]

    def reads_first(self, function, place):
        text = self.texts[function][1]
        found = BODY.search(text)
        base = text.rfind("\n", 0, found.start() - 1) + 1
        try:
            tree, = c_text.parse(text[base:found.end()])
            changes = Changes(tree)
            changes.look()
        except Unreadable:
            return True
        name = tree.params[place][2]
        written = set()
        for atom in changes.way.atoms:
            statement = atom.statement
            if statement is None:
                continue
            if statement.kind == "declare":
                for number, (one, at) in enumerate(changes.reached.definitions):
                    if one is atom and any(first == one.events[at][1] and value is not None and mentions(value, name)
                                           for first, _, value in statement.names):
                        # (what it held is kept in a variable: a read only if something reads it there)
                        for use, spot in changes.reached.uses.get(number, []):
                            event = use.events[spot]
                            if len(event) < 5 or self.keeps(event[3], event[4]):
                                return True
                continue
            if atom.number:
                node = statement.expressions[1]
            elif statement.expressions:
                node = statement.expressions[0]
            else:
                continue
            if node.kind == "assign" and node.value == "=" and said(node.parts[0]) == f"*{name}":
                if mentions(node.parts[1], name):
                    return True
                written.add(atom.index)
            else:
                for one in node.walk():
                    if one.kind == "call" and any(bare(part).kind == "name" and bare(part).value == name
                                                  for part in one.parts[1:]):
                        at = next(at for at, part in enumerate(one.parts[1:]) if mentions(part, name))
                        if self.keeps(one, at):
                            return True
                        written.add(atom.index)
                if atom.index not in written and mentions(node, name):
                    return True
        # (and a way through it on which nothing writes there leaves what the caller had)
        pending, seen = [changes.way.entry], {0}
        ends = {atom.index for atom in changes.way.ends}
        while pending:
            atom = pending.pop()
            if atom.index in written:
                continue
            if atom.index in ends:
                return True
            for after in atom.after:
                if after.index not in seen:
                    seen.add(after.index)
                    pending.append(after)
        return False


def alternatives(node):
    """The parts of an "a | b | c", in order"""
    node = bare(node)
    if node.kind == "binary" and node.value == "|":
        return alternatives(node.parts[0]) + alternatives(node.parts[1])
    return [node]


def mentions(node, name):
    return any(part.kind == "name" and part.value == name for part in node.walk())


def function_text(text, results=None, program=None):
    """(the C of one function without the copies that say nothing, what was done)"""
    found = BODY.search(text)
    if found is None:
        return text, Counter()
    base = text.rfind("\n", 0, found.start() - 1) + 1
    source = text[base:found.end()]
    function, = c_text.parse(source)
    if function.body is None:
        return text, Counter()
    ending = "\n" if found.group().endswith("\n") else ""
    if "{\n" + "\n".join(lines_of(function.body, 1)) + "\n}" + ending != found.group() and function.body:
        raise Unreadable("not written back as it was")
    changes = Changes(function, results, program)
    count = changes.run()
    if not sum(count.values()):
        return text, count
    lines = lines_of(function.body, 1)
    return text[:found.start()] + "{\n" + "".join(line + "\n" for line in lines) + "}" + ending \
        + text[found.end():], count


def result_types(texts):
    """What each function of the program returns: {name: type}, of the plain types"""
    found = {}
    for text in texts:
        for kind, name in re.findall(r"^(u?int\d+_t) (\w+)\(.*\)$", text, re.M):
            found[name] = kind
    return found


def tidy_texts(texts, answers=None, report=print):
    """The C of a program ({key: C of a function}) without the copies that say nothing. 'answers' {function's name: {the
    C name of a flag: what the answer it hands back in it says}}"""
    results = result_types(texts.values())
    program = Program(texts.values(), answers)
    total, left = Counter(), Counter()
    done = {}
    for key, text in texts.items():
        try:
            done[key], count = function_text(text, results, program)
            total.update(count)
        except Unreadable as problem:
            done[key] = text
            left[str(problem)] += 1
    report(f"copies:     {total['constant']} of a constant and {total['copy'] + total['renamed']} of a variable read "
           f"where they come, {total['stepped']} of one that steps, {total['joined']} pairs of variables made one, {total['answers']} answers tested where "
           f"they come, {total['apart']} kept in one variable told apart, "
           f"{total['unpacked'] + total['wrapped'] + total['turned']} flags kept from one step to a later one gone, {total['known']} set to what they were, {total['dead']} read by nothing")
    if left:
        report("            as they were: " + ", ".join(f"{count} functions ({why})" for why, count in left.most_common()))
    return done
