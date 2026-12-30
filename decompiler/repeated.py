# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        repeated.py
Description: the same code written several times, once, and the long functions in their parts
Version:     0.1.0
Created:     30-12-2026
Modified:    30-12-2026
Author:      Sebastian Toyos

A program for a small processor jumps to a tail that several branches share, and the decompiler writes that tail in each
of them; its routines were written from one another by copying. This pass writes each once. Inside a function (Joins):

  - guards()    "if (a) { T; return; } if (b) { T; return; }" is "if (a || b) { T; return; }".
  - tails()     "if (a) { X; T; return; } Y; T;" is "if (a) X; else Y; T;", where what is left is no deeper than it says.
  - branches()  "if (a) { X; T } else { Y; T }" is "if (a) X; else Y; T".
  - heads()     "if (a) { H; X } else { H; Y }" is "H; if (a) X; else Y;", where H changes nothing 'a' reads.
  - told()      "if (a) { ...; return; } if (!a) ..." : the second asks what is already known.
  - cases()     the cases of a switch that do the same are one, with their labels together.
  - falls()     "if (a) { if (b) { X; T; return; } } T;" is "if (a) { if (b) X; } T;".
  - ends()      a "return;" where the function ends anyway or another one follows, or a "continue;" at a loop's end, is not
                said.

None of these moves a statement over another that reads or writes what it does.

Among functions (Shared), a stretch of statements (Stretch) that is in several places is a function of its own, and each
place calls it:

  - of a function there already is: a stretch that is the whole of another function's body is a call of it. This needs
    nothing said, but TWINS says which of the functions with one body has it, where it is not the first, and APART those that
    stay as they are.
  - of a new one (the rules' NEW): its name, its comment and the functions it is in; the pass finds the longest stretch they
    have in common, what it is given and what it gives, and stops if there is none. With "takes" the stretches may differ in
    their numbers and tables, which are parameters by those names. With "asks" it is a question: what it works out first and
    the condition, wherever an 'if' asks that.
  - of a part of a long function (the rules' PARTS): the same, for a stretch that is in one place. With "tells" the part is a
    question too: every way through it ends the long function doing one of two things, and it is true for the one said.

What a new function is given is what the stretch reads and does not set; what it gives is what is read after it. One that
some ways through it end the caller says so: it is true where the caller has nothing left to do. A function of one file is
static, before the first that calls it, and has no prototype; any other has one.

Before that, AGAIN writes an endless loop with nothing but the function's parameters round it as the function called again,
and LAST what a switch's last case does after the switch, where that is what makes a function the same as its likes.
"""
import copy
import functools
import re
from collections import Counter, defaultdict

from . import copies
from .c_text import Expression, Statement
from .copies import bare, block_of, lines_of, said as written
from .leftovers import Unit
from .loops import Effects, Facts, Types, meet

opposite = functools.partial(copies.opposite, told=True)

LEAVES = ("return", "break", "continue")


def text_of(statements):
    return "\n".join(lines_of(statements, 0))


def size(statements):
    """How many statements there are, an if or a loop counted with what is in it"""
    return sum(size(one.body) if one.kind == "block" else 0 if one.kind == "case" else
               1 + size(one.body) + (size(one.other) if one.kind != "for" else 0) for one in statements)


def items(branch):
    """The statements of an if's branch or of a loop's body"""
    return list(branch[0].body) if len(branch) == 1 and branch[0].kind == "block" else list(branch)


def branch_of(statements):
    """Statements as an if's branch, in braces where the decompiler writes them"""
    if not statements or len(statements) == 1 and statements[0].kind in ("expression", "return", "jump", "block"):
        return list(statements)
    return [block_of(list(statements))]


def if_of(condition, body, other=()):
    """An if, with the branch that has something first"""
    node = Statement("if", 0)
    if not body:
        condition, body, other = opposite(condition), other, ()
    condition = copy.deepcopy(condition)
    node.expressions = [condition.parts[0] if condition.kind == "paren" else condition]
    node.body = branch_of(body)
    node.other = [other[0]] if len(other) == 1 and other[0].kind == "if" else branch_of(other)
    return node


def both(mark, one, other):
    """"one || other", each in parentheses where they are wanted"""
    wrapped = []
    for part in (one, other):
        part = copy.deepcopy(bare(part))
        if part.kind in ("ternary", "assign") or part.kind == "binary" and part.value in ("&&", "||") and part.value != mark:
            part = Expression("paren", None, [part], 0, 0)
        wrapped.append(part)
    return Expression("binary", mark, wrapped, 0, 0)


def leaves(statements):
    """True if nothing goes on after these statements"""
    if not statements:
        return False
    last = statements[-1]
    if last.kind == "return" or last.kind == "jump" and last.value in LEAVES:
        return True
    if last.kind == "expression":
        return written(last.expressions[0]) == "unreachable()"
    if last.kind == "block":
        return leaves(last.body)
    return last.kind == "if" and bool(last.other) and leaves(items(last.body)) and leaves(items(last.other))


class Joins:
    """What one function has several times, once"""

    def __init__(self, unit, facts, effects):
        self.unit, self.effects = unit, effects
        self.types = Types(facts, unit.function)
        self.count = Counter()

    def run(self):
        function = self.unit.function
        end = "return;" if (function.type, function.stars) == ("void", 0) else None
        for _ in range(200):
            before = sum(self.count.values())
            function.body = self.joined(function.body, end)
            if sum(self.count.values()) == before:
                break
        self.unit.changed = self.unit.changed or bool(self.count)
        return self.count

    def joined(self, statements, end):
        """A list of statements, joined; 'end': what coming to its end does ("return;", "continue;"), None if it goes on"""
        for at, statement in enumerate(statements):
            last = end if at == len(statements) - 1 else None
            if last is None and at + 1 < len(statements) and leaves(statements[at + 1:at + 2]):
                last = text_of(statements[at + 1:at + 2])
            if statement.kind == "if":
                statement.body = branch_of(self.joined(items(statement.body), last))
                other = self.joined(items(statement.other), last)
                statement.other = other if len(other) == 1 and other[0].kind == "if" else branch_of(other)
            elif statement.kind == "switch":
                statement.body[0].body = self.cases(statement.body[0].body, last)
            elif statement.kind in ("do", "while", "for") and statement.body:
                statement.body = [block_of(self.joined(items(statement.body), "continue;"))] \
                    if statement.body[0].kind == "block" else statement.body
            elif statement.kind == "block":
                statement.body = self.joined(statement.body, last)
        while True:
            for step in (self.ends, self.falls, self.told, self.guards, self.branches, self.heads, self.tails):
                found = step(statements, end)
                if found is not None:
                    self.count[step.__name__] += 1
                    statements = found
                    break
            else:
                return statements

    # ---- the steps: each gives the list changed, or None ----

    def ends(self, statements, end):
        if end is None or not statements:
            return None
        last = statements[-1]
        if text_of([last]) == end and len(statements) > 1:
            return statements[:-1]
        if last.kind == "if" and last.other and end in (text_of(items(last.body)), text_of(items(last.other))):
            one, other = ([] if text_of(items(each)) == end else items(each) for each in (last.body, last.other))
            made = self.choice(last.expressions[0], one, other)
            return None if made is None else statements[:-1] + made
        return None

    def falls(self, statements, end):
        """A branch that does what comes after it anyway, and leaves"""
        for at, statement in enumerate(statements[:-1]):
            if statement.kind != "if":
                continue
            rest = statements[at + 1:]
            out = leaves(rest) and text_of(rest[-1:])
            if out and out == end:
                rest = rest[:-1]
            if not rest or not out and end is None:
                continue
            many, said_ = len(rest) + (not out or out == end), [text_of([one]) for one in rest] + [end] * (not out or out == end)

            def search(one):
                """True if one of the ways to the end of the if was changed"""
                for name in ("body", "other"):
                    inner = items(getattr(one, name))
                    if len(inner) >= many and [text_of([each]) for each in inner[-many:]] == said_:
                        setattr(one, name, branch_of(inner[:-many]))
                        return True
                    if inner and inner[-1].kind == "if" and search(inner[-1]):
                        return True
                return False
            made = copy.deepcopy(statement)
            if search(made):
                body, other = items(made.body), items(made.other)
                changed = [made] if body and self.whole(made) else self.choice(made.expressions[0], body, other)
                if changed is not None:
                    return statements[:at] + changed + statements[at + 1:]
        return None

    @staticmethod
    def whole(statement):
        """True if no if in it has nothing to do"""
        return all(items(one.body) for one in statement.walk() if one.kind == "if")

    def told(self, statements, end):
        """What an if before that left has told"""
        for at, (one, other) in enumerate(zip(statements, statements[1:])):
            if one.kind != "if" or other.kind != "if" or one.other or not leaves(items(one.body)) \
                    or self.effects.does(one.expressions[0]):
                continue
            if written(bare(opposite(one.expressions[0]))) == written(bare(other.expressions[0])):
                then = items(other.body)
                return statements[:at + 1] + then + ([] if leaves(then) else statements[at + 2:])
        return None

    @staticmethod
    def lone(statement):
        """(condition, body) of an if with no else, one alone in another being one"""
        condition, body = statement.expressions[0], items(statement.body)
        while len(body) == 1 and body[0].kind == "if" and not body[0].other:
            condition, body = both("&&", condition, body[0].expressions[0]), items(body[0].body)
        return condition, body

    def guards(self, statements, end):
        for at, statement in enumerate(statements):
            if statement.kind != "if":
                continue
            follows = statement.other[0] if len(statement.other) == 1 and statement.other[0].kind == "if" else None
            if follows is not None:
                if text_of(items(statement.body)) == text_of(items(follows.body)):
                    condition = both("||", statement.expressions[0], follows.expressions[0])
                    return statements[:at] + [if_of(condition, items(follows.body), items(follows.other))] + statements[at + 1:]
                continue
            if statement.other or at + 1 == len(statements) or statements[at + 1].kind != "if" or statements[at + 1].other:
                continue
            (one, body), (other, then) = self.lone(statement), self.lone(statements[at + 1])
            if size(body) > 1 and leaves(body) and text_of(body) == text_of(then):
                return statements[:at] + [if_of(both("||", one, other), body)] + statements[at + 2:]
        return None

    @staticmethod
    def shared(one, other):
        """How many statements two lists end with alike"""
        many = 0
        while many < min(len(one), len(other)) and text_of([one[-1 - many]]) == text_of([other[-1 - many]]) \
                and one[-1 - many].kind != "declare":
            many += 1
        return many

    def branches(self, statements, end):
        for at, statement in enumerate(statements):
            if statement.kind != "if" or not statement.other:
                continue
            one, other = items(statement.body), items(statement.other)
            many = self.shared(one, other)
            if not many:
                continue
            tail, one, other = one[len(one) - many:], one[:len(one) - many], other[:len(other) - many]
            made = self.choice(statement.expressions[0], one, other)
            if made is not None:
                return statements[:at] + made + tail + ([] if leaves(tail) else statements[at + 1:])
        return None

    def choice(self, condition, one, other):
        """[if (condition) one; else other;], or nothing where there is nothing to choose; None if it cannot be so"""
        if not one and not other:
            return None if self.effects.does(condition) else []
        made = if_of(condition, one, other)
        if not made.other:
            condition, body = self.lone(made)
            if len(written(condition)) < 110:
                made = if_of(condition, body)
        return [made]

    def heads(self, statements, end):
        for at, statement in enumerate(statements):
            if statement.kind != "if" or self.effects.does(statement.expressions[0]):
                continue
            one, guard = items(statement.body), not statement.other
            other = statements[at + 1:] if guard else items(statement.other)
            if guard and not leaves(one):
                continue
            many = 0
            while many < min(len(one), len(other)) and text_of([one[many]]) == text_of([other[many]]) \
                    and one[many].kind == "expression" and self.apart(one[many], statement.expressions[0]):
                many += 1
            if not many or guard and many < 2 and len(one) - many > 1:
                continue
            head, one, other = one[:many], one[many:], other[many:]
            if guard:
                if text_of(one) == text_of(other) or not one:
                    continue
                return statements[:at] + head + [if_of(statement.expressions[0], one)] + other
            made = self.choice(statement.expressions[0], one, other)
            return statements[:at] + head + made + statements[at + 1:]
        return None

    def apart(self, statement, condition):
        """True if a statement can be before a condition that only reads as well as after it"""
        places, names = self.effects.written(statement.expressions[0], self.types)
        read, known = self.effects.read(condition, self.types)
        return not names & known and not any(meet(one, other) for one in places for other in read)

    def tails(self, statements, end):
        for at in range(len(statements) - 1, -1, -1):
            statement = statements[at]
            if statement.kind != "if" or statement.other:
                continue
            one, other = items(statement.body), statements[at + 1:]
            if not one or text_of(one[-1:]) not in ("return;", "continue;", "break;") and not leaves(one):
                continue
            # (what each ends with: the way out itself, or coming to the end of the list, which does the same)
            out, last = one[-1], []
            if other and text_of(other[-1:]) == text_of([out]):
                one, other, last = one[:-1], other[:-1], [out]
            elif text_of([out]) == end and not leaves(other):
                one = one[:-1]
            else:
                continue
            many = self.shared(one, other)
            if not many:
                continue
            tail, one, other = one[len(one) - many:], one[:len(one) - many], other[:len(other) - many]
            if not self.better(size(one), size(other), size(tail)):
                continue
            made = self.choice(statement.expressions[0], one, other)
            if made is not None:
                return statements[:at] + made + tail + last
        return None

    @staticmethod
    def better(one, other, tail):
        """True if "if (a) one; else other; tail" reads better than "if (a) { one; tail; return; } other; tail" """
        if not other:
            return True
        return other <= 4 * tail + 2 and (not one or tail >= 3 or max(one, other) <= 3)

    def cases(self, statements, end):
        """The body of a switch"""
        parts = []                      # [labels, statements] of each, in their order
        for statement in statements:
            if statement.kind == "case" and (not parts or parts[-1][1]):
                parts.append([[], []])
            if not parts:
                return statements
            parts[-1][statement.kind != "case"].append(statement)
        for part in parts:
            part[1] = self.joined(part[1], None)
        done, at = [], {}
        for number, (labels, body) in enumerate(parts):
            alone = leaves(body) and (number == 0 or leaves(parts[number - 1][1]))
            key = text_of(body) if alone else None
            if key in at and len(body) > 1:
                at[key][0].extend(labels)
                self.count["cases"] += 1
                continue
            done.append([labels, body])
            if alone:
                at[key] = done[-1]
        return [one for labels, body in done for one in labels + body]


# ---- stretches of several functions ----

class Unmatched(Exception):
    """A rule that finds nothing: all of them are said together"""


class Refused(Exception):
    """A stretch that cannot be a function, and why"""


UPPER = re.compile(r"[A-Z][A-Z0-9_]*$")
SIMPLE = ("|", "&", "+", "-", "^")


def steady(value):
    """True for a variable's first value that says nothing of what is around it"""
    return value.kind == "number" or value.kind == "name" and value.value == "NULL"


def lists(function):
    """(who has it, the name it has it by) of each list of statements of a function"""
    yield function, "body"
    for statement in function.body:
        for one in statement.walk():
            for name in ("body", "other"):
                inner = getattr(one, name)
                if inner and not (one.kind == "for" and name == "other") and not (len(inner) == 1 and inner[0].kind == "block"):
                    yield one, name


class Locals:
    """The variables of a function, {name: (type, stars, first value, True for a parameter)}, and its way with all of them"""

    def __init__(self, function):
        self.function = function
        self.names = {name: (kind, stars, None, True) for kind, stars, name, *_ in function.params}
        for statement in function.body:
            for name, stars, value in statement.names if statement.kind == "declare" else ():
                self.names[name] = statement.type, stars, value, False
        self.reached = None

    def look(self):
        if self.reached is None:
            way = copies.Way(self.function, {name: copies.Variable(name, kind, param)
                                             for name, (kind, _, _, param) in self.names.items()})
            self.reached = copies.Reached(way)
        return self.reached


class Shape:
    """What a stretch says but for the names of the variables, and ('loose') for its numbers and tables"""

    def __init__(self, statements, names, loose, tables):
        self.names, self.loose, self.tables = names, loose, tables
        self.order, self.constants, self.said = {}, [], []
        for statement in statements:
            self.statement(statement)
        self.key = " ".join(self.said)

    def statement(self, statement):
        self.said.append(f"{statement.kind}:{statement.value or ''}{{")
        for node in statement.expressions:
            self.expression(node, (statement,), statement.kind != "case")
        for inner in (statement.body, statement.other):
            self.said.append("[")
            # (a branch of one statement is the same in braces and without)
            for one in items(inner) if inner else ():
                self.statement(one)
            self.said.append("]")

    def constant(self, node):
        if node.kind == "number" or node.kind == "name" and node.value not in self.names \
                and (UPPER.match(node.value) or node.value in self.tables):
            return True
        if node.kind == "call" and node.parts[0].kind == "name" and node.parts[0].value in self.tables:
            return all(self.constant(part) for part in node.parts[1:])       # (PIXELS(3): a number in its unit)
        if node.kind == "binary" and node.value == "*":
            return all(self.constant(part) for part in node.parts)
        return node.kind in ("paren", "cast", "unary", "binary") and node.value not in ("&&", "||", "++", "--", "*") \
            and bool(node.parts) and all(self.constant(part) for part in node.parts)

    def expression(self, node, path, loose=True):
        if node.kind == "paren":
            self.expression(node.parts[0], path + (node,), loose)
            return
        if loose and self.loose and self.constant(node):
            self.constants.append((node, path))
            self.said.append("#")
            return
        if node.kind == "name" and node.value in self.names:
            self.said.append(f"${self.order.setdefault(node.value, len(self.order))}")
            return
        self.said.append(f"{node.kind}:{node.value or ''}(")
        parts = list(enumerate(node.parts))
        if node.kind == "binary" and node.value in ("+", "|", "&", "^") and self.constant(node.parts[0]) \
                and not self.constant(node.parts[1]):
            parts.reverse()             # ("1 + a" is "a + 1")
        for place, part in parts:
            self.expression(part, path + (node,), loose and not (node.kind == "call" and place == 0))
        self.said.append(")")


class Stretch:
    """The statements 'first' to 'last' (not in it) of one list of a function"""

    def __init__(self, unit, holder, first, last, own, loose, tables):
        self.unit, self.holder, self.first, self.last, self.own = unit, holder, first, last, own
        self.statements = getattr(*holder)[first:last]
        self.shape = Shape(self.statements, own.names, loose, tables)

    def work_out(self, sets=lambda name, number: False):
        """What goes in and out: 'given' and 'gives' (names), 'inside' {name: with its first value}, 'returns', 'ends'; 'sets'
        tells if a function always writes what one of its pointers leads to and never reads it"""
        reached = self.own.look()
        within = {id(one) for statement in self.statements for one in statement.walk()}
        atoms = reached.way.atoms
        inside, follows = set(), None
        for atom in reversed(atoms):         # (a loop's own step has no statement: it is where the next one is)
            follows = atom.statement if atom.statement is not None else follows
            if id(follows) in within and atom is not reached.way.entry:
                inside.add(atom.index)
        self.given, self.gives, first, seen = [], [], {}, set()

        def reaches(number, name):
            """A definition from outside that the stretch reads, or leaves as it was"""
            atom, _ = reached.definitions[number]
            if atom.index in inside:
                return
            seen.add(name)
            value = self.own.names[name][2]
            if atom.statement is not None and atom.statement.kind == "declare" and (value is None or steady(value)):
                first.setdefault(name, True)
            else:
                first[name] = False
        for number, uses in reached.uses.items():
            atom, place = reached.definitions[number]
            name = atom.events[place][1]
            for use, at in uses:
                event = use.events[at]
                if event[0] == "both" and len(event) == 5 and event[3].parts[0].kind == "name" \
                        and sets(event[3].parts[0].value, event[4]):
                    continue
                if use.index in inside and atom.index not in inside:
                    reaches(number, name)
                elif use.index not in inside and atom.index in inside and name not in self.gives:
                    self.gives.append(name)
        for name in self.gives:
            for atom in atoms:
                if atom.index not in inside or atom.index not in reached.live or all(one.index in inside for one in atom.after):
                    continue
                state = reached.states[atom.index]
                for place, event in enumerate(atom.events):
                    if event[0] != "use":
                        state = state & ~reached.masks[event[1]] | 1 << reached.number[atom.index, place]
                state &= reached.masks[name]
                while state:
                    low = state & -state
                    reaches(low.bit_length() - 1, name)
                    state ^= low
        self.given = [name for name in self.shape.order if name in seen and not first[name]]
        self.inside = [name for name in self.shape.order if name not in self.given]
        self.gives = [name for name in self.shape.order if name in self.gives]
        self.returns = [one for statement in self.statements for one in statement.walk() if one.kind == "return"]
        self.jumps(self.statements, ())
        self.ends = leaves(self.statements)
        self.tail = self.last_of_all()

    def jumps(self, statements, loops):
        for statement in statements:
            if statement.kind == "jump" and (statement.value == "break" and not loops
                                             or statement.value == "continue" and "loop" not in loops):
                raise Refused("it leaves a loop or a switch around it")
            if statement.kind == "case" and not loops:
                raise Refused("a case of a switch around it")
            around = loops + (("loop",) if statement.kind in ("do", "while", "for") else ("switch",)
                              if statement.kind == "switch" else ())
            self.jumps(statement.body, around)
            self.jumps(statement.other if statement.kind != "for" else [], around)

    def last_of_all(self):
        """True if the function has nothing left to do after the stretch"""
        function = self.unit.function

        def search(statements, last):
            for at, statement in enumerate(statements):
                rest = statements[at + 1:]
                over = last if not rest else rest[0].kind == "return" and not rest[0].expressions
                if any(one is statement for one in self.statements[-1:]):
                    return over
                if statement.kind in ("do", "while", "for"):
                    over = False
                if statement.kind == "switch":
                    block = statement.body[0].body
                    for place, inner in enumerate(block):
                        found = search([inner], place + 1 < len(block) and (
                            block[place + 1].kind == "return" and not block[place + 1].expressions
                            or block[place + 1].kind == "jump" and block[place + 1].value == "break" and over)
                            or place + 1 == len(block) and over)
                        if found is not None:
                            return found
                    continue
                for inner in (statement.body, statement.other if statement.kind != "for" else []):
                    found = search(inner, over)
                    if found is not None:
                        return found
            return None
        return bool(search(function.body, (function.type, function.stars) == ("void", 0)))

    def put(self, statements):
        """Others in the place of the stretch"""
        holder, name = self.holder
        whole = getattr(holder, name)
        # (nothing comes to what follows a way out)
        made = whole[:self.first] + statements + whole[self.last:]
        if holder.__class__ is Statement and holder.kind in ("if", "do", "while", "for"):
            made = branch_of(made) if holder.kind == "if" else [block_of(made)] if made[0].kind != "block" else made
            if holder.kind == "if" and name == "other" and len(made) == 1 and made[0].kind == "block" \
                    and len(made[0].body) == 1 and made[0].body[0].kind == "if":
                made = made[0].body
        setattr(holder, name, made)
        self.own.reached = None


def call_of(name, given):
    return Expression("call", None, [Expression("name", name, [], 0, 0), *given], 0, 0)


def statement_of(kind, *expressions):
    node = Statement(kind, 0)
    node.expressions = list(expressions)
    return node


def name_node(name):
    return Expression("name", name, [], 0, 0)


class Shared:
    """The program's functions, and those the rules make of what they have in common"""

    LEAST = 5                           # (statements a stretch has to be another function's body)

    def __init__(self, units, keys, facts, effects, parts, prototypes, said, report):
        self.units, self.keys, self.facts, self.effects = units, keys, facts, effects
        self.parts, self.prototypes, self.said, self.report = parts, list(prototypes), said, report
        self.entries = {name: key for key, name in keys.items()}
        self.tables = dict(facts.tables)
        for name, how in getattr(parts, "records", {}).items():
            self.tables[name] = f"const {how[0]}"
        # (the macros of units.py)
        self.tables.update({found[1]: None for found in (re.match(r"#define (\w+)\(n\) \(\(n\) \* ", line)
                                                         for line in parts.numbers) if found})
        self.files = {entry: path for path, _, entries in parts.files for entry in entries}
        self.own, self.known_sets = {}, {}
        self.new, self.comments, self.count, self.total = [], {}, Counter(), Counter()
        self.ways = None                # (what the caller of a part does when it is true, and when it is not)

    def locals(self, name):
        if name not in self.own:
            self.own[name] = Locals(self.units[name].function)
        return self.own[name]

    def sets(self, name, number):
        """True if a function writes what its pointer 'number' leads to on every way, and never reads it"""
        if (name, number) not in self.known_sets:
            self.known_sets[name, number] = False
            unit = self.units.get(name)
            if unit is not None and unit.same and number < len(unit.function.params):
                self.known_sets[name, number] = self.always_set(unit.function, unit.function.params[number][2])
        return self.known_sets[name, number]

    def always_set(self, function, pointer):
        def there(node):
            return node.kind == "unary" and node.value == "*" and node.parts[0].kind == "name" and node.parts[0].value == pointer

        def handed(node):
            return node.kind == "call" and node.parts[0].kind == "name" and any(
                part.kind == "name" and part.value == pointer and self.sets(node.parts[0].value, at)
                for at, part in enumerate(node.parts[1:]))
        many = good = 0
        written_ = False
        for number, statement in enumerate(function.body):
            for one in statement.walk():
                written_ = written_ or one.kind == "return" and number < len(function.body) - 1 and not good
                for node in one.expressions:
                    many += sum(each.kind == "name" and each.value == pointer for each in node.walk())
                    many -= node.kind == "assign" and node.value == "=" and there(node.parts[0])
                    many -= handed(node)
            node = statement.expressions[0] if statement.kind == "expression" else None
            good += node is not None and (node.kind == "assign" and node.value == "=" and there(node.parts[0]) or handed(node))
        return bool(good) and not many and not written_

    def stretches(self, name, least, loose=False, most=None):
        """Every stretch of a function of so many statements"""
        unit, own = self.units[name], self.locals(name)
        for holder in lists(unit.function):
            whole = getattr(*holder)
            sizes = [size([one]) for one in whole]
            for first, statement in enumerate(whole):
                many = 0
                for last in range(first, len(whole)):
                    if whole[last].kind in ("declare", "case"):
                        break
                    many += sizes[last]
                    if most is not None and many > most:
                        break
                    if many < least or whole[last].kind == "return" and not whole[last].expressions and last > first:
                        continue
                    yield many, Stretch(unit, holder, first, last + 1, own, loose, self.tables)

    # ---- what is made ready for a rule ----

    def called_again(self, name):
        """An endless loop with nothing but the function's parameters round it: the function, called again"""
        unit = self.units[name]
        function = unit.function
        at = next((at for at, one in enumerate(function.body) if one.kind == "for" and not one.expressions), None)
        body = items(function.body[at].body) if at is not None else []
        if any(one.kind != "declare" for one in function.body[:at]) or not body or text_of(body[-1:]) != "break;":
            raise Unmatched(f"REPEATED: AGAIN: {name} is no endless loop left at its end")
        params = [param[2] for param in function.params]

        def names(statement):
            return {node.value for one in statement.walk() for each in one.expressions for node in each.walk()
                    if node.kind == "name"}
        for local in self.locals(name).names.keys() - set(params):
            first = next((one for one in body if local in names(one)), None)
            node = first.expressions[0] if first is not None and first.kind == "expression" else None
            if first is not None and (node is None or node.kind != "assign" or node.value != "=" or node.parts[0].kind != "name"
                                      or node.parts[0].value != local or any(one.kind == "name" and one.value == local
                                                                             for one in node.parts[1].walk())):
                raise Unmatched(f"REPEATED: AGAIN: {name}: {local} goes round the loop")
        call = call_of(name, [name_node(param) for param in params])
        again = [statement_of("expression", call), statement_of("return")] \
            if (function.type, function.stars) == ("void", 0) else [statement_of("return", call)]

        def changed(statements, switch):
            made = []
            for one in statements:
                if one.kind == "jump" and one.value == "continue":
                    made += copy.deepcopy(again)
                    continue
                if one.kind == "jump" and not switch:
                    raise Unmatched(f"REPEATED: AGAIN: {name} is left in the middle")
                if one.kind not in ("do", "while", "for"):
                    one.body = changed(one.body, switch or one.kind == "switch")
                    one.other = changed(one.other, switch)
                    if one.kind == "if":
                        one.body, one.other = branch_of(one.body), branch_of(one.other) if len(one.other) > 1 else one.other
                made.append(one)
            return made
        function.body = function.body[:at] + changed(body[:-1], False) + function.body[at + 1:]
        unit.changed = True
        self.own.pop(name, None)

    def last_after(self, name):
        """A switch whose numbers are all there: what its last case does comes after it"""
        unit = self.units[name]
        body = unit.function.body
        block = body[-2].body[0].body if len(body) > 1 and body[-2].kind == "switch" and text_of(body[-1:]) == "unreachable();" \
            else []
        at = max((at for at, one in enumerate(block) if one.kind == "case"), default=None)
        if at is None or any(one.kind == "case" and not one.expressions for one in block) or not leaves(block[at + 1:]) \
                or any(each.kind == "jump" for one in block for each in one.walk()):
            raise Unmatched(f"REPEATED: LAST: {name} does not end in a switch with all its numbers")
        last = block[at + 1:]
        jump = Statement("jump", 0)
        jump.value = "break"
        body[-2].body[0].body = block[:at + 1] + [jump]
        body[-1:] = last[:-1] if last[-1].kind == "return" and not last[-1].expressions else last
        unit.changed = True
        self.own.pop(name, None)

    # ---- a new function ----

    def make(self, name, rule):
        """The function 'name' of the rules, and its calls where the stretch was"""
        if "asks" in rule:
            self.question(name, rule)
            return
        where = rule["in"] if isinstance(rule["in"], (list, tuple)) else (rule["in"],)
        missing = [one for one in where if one not in self.units]
        if missing or name in self.units:
            raise Unmatched(f"REPEATED: {name}: no function {', '.join(missing)}" if missing else f"REPEATED: {name}: it is there")
        loose = "takes" in rule
        places = [self.common(name, rule, where, loose)] if "part" not in rule else [self.part(name, rule, where[0])]
        copies_ = places[0]
        try:
            self.write(name, rule, copies_)
        except Refused as problem:
            raise Unmatched(f"REPEATED: {name}: {problem}\n" + text_of(copies_[0].statements)) from None
        finally:
            self.ways = None

    def common(self, name, rule, where, loose):
        """The longest stretch the functions have in common, in each place it is in"""
        found, wanted = None, rule.get("with", "")
        for one in dict.fromkeys(where):
            here = defaultdict(list)
            for many, stretch in self.stretches(one, rule.get("least", 4), loose, rule.get("most")):
                if found is None or stretch.shape.key in found:
                    here[many, stretch.shape.key].append(stretch)
            found = {key: found.get(key, []) + some if found else some for (_, key), some in here.items()
                     if len(self.disjoint(some)) >= sum(each == one for each in where)}
        found = sorted(((size(some[0].statements), key, some) for key, some in found.items()
                        if wanted in text_of(some[0].statements)), key=lambda one: -one[0])
        for _, _, some in found:
            some = self.disjoint(some)
            try:
                for one in some:
                    one.work_out(self.sets)
            except (Refused, copies.Unreadable) as problem:
                why = problem
                continue
            return some
        raise Unmatched(f"REPEATED: {name}: nothing in common in {', '.join(where)}" + (f" ({why})" if found else ""))

    def question(self, name, rule):
        """A function that does what 'asks' says and tells its last condition, called by each 'if' that has it before"""
        *lines, wanted = rule["asks"]
        variable = lines[0].split(" = ")[0]
        found = []
        for other, unit in self.units.items():
            if not unit.same or not all(line.split(" = ", 1)[-1] in unit.text() for line in lines[:1]):
                continue
            for holder in lists(unit.function):
                whole = getattr(*holder)
                for at in range(len(whole) - len(lines)):
                    node = whole[at].expressions[0] if whole[at].kind == "expression" else None
                    after = whole[at + len(lines)]
                    if node is None or node.kind != "assign" or node.parts[0].kind != "name" or after.kind != "if":
                        continue
                    mine = node.parts[0].value
                    here = [re.sub(rf"\b{re.escape(variable)}\b", mine, line) for line in rule["asks"]]
                    asked = after.expressions[0]
                    if [text_of([one]) for one in whole[at:at + len(lines)]] != here[:-1] \
                            or here[-1] not in (written(bare(asked)), written(bare(opposite(asked)))):
                        continue
                    look = self.locals(other).look()
                    numbers = [number for number, (atom, _) in enumerate(look.definitions)
                               if atom.statement is whole[at]]
                    if len(numbers) == 1 and all(use.statement is after for use, _ in look.uses.get(numbers[0], ())):
                        found.append((other, holder, at, after, here[-1] == written(bare(asked)), mine))
        if not any(one[0] == rule["in"] for one in found) or len(found) < 2:
            raise Unmatched(f"REPEATED: {name}: asked in {len(found)} places, " + ", ".join(one[0] for one in found))
        paths = {self.files[self.entries[one[0]]] for one in found}
        static = len(paths) == 1
        kind = next(self.locals(one[0]).names[one[-1]] for one in found if one[0] == rule["in"])[0]
        head = f"{'static ' * static}bool {name}(void)"
        self.add(name, comment_of(rule["comment"]) + head + f"\n{{\n\t{kind} {variable} = 0;\n\n\t"
                 + "\n\t".join(lines) + f"\n\treturn {wanted};\n}}\n", head, rule["in"], static, None)
        for other, holder, at, after, same, _ in reversed(found):
            call = call_of(name, [])
            after.expressions = [call if same else Expression("unary", "!", [call], 0, 0)]
            whole = getattr(*holder)
            at = next(place for place, one in enumerate(whole) if one is after) - len(lines)
            setattr(*holder, whole[:at] + whole[at + len(lines):])
        for other in {one[0] for one in found}:
            self.units[other].tidy()
            self.own.pop(other, None)
        self.count["new"] += 1
        self.count["calls"] += len(found)

    @staticmethod
    def disjoint(some):
        kept = []
        for one in some:
            mine = {id(each) for statement in one.statements for each in statement.walk()}
            if not any(id(each) in mine for other in kept if other.unit is one.unit
                       for statement in other.statements for each in statement.walk()):
                kept.append(one)
        return kept

    def part(self, name, rule, where):
        """The stretch of a long function from the statement that begins with a text to the one that begins with another"""
        first, last = rule["part"]
        found, self.ways = [], None
        for holder in lists(self.units[where].function):
            whole = getattr(*holder)
            for at, statement in enumerate(whole):
                if statement.kind == "case" and first.startswith(("case ", "default:")):
                    if text_of([statement]).startswith(first):
                        start = next(one for one in range(at, len(whole)) if whole[one].kind != "case")
                        end = next((one for one in range(start, len(whole)) if whole[one].kind == "case"), len(whole))
                        found.append((holder, start, end))
                elif statement.kind not in ("case", "declare") and text_of(whole[at:at + 4]).startswith(first):
                    end = next((one for one in range(at, len(whole)) if last and text_of([whole[one]]).startswith(last)), None)
                    if last == "":
                        end = len(whole) - 1
                    if end is not None:
                        found.append((holder, at, end + 1))
        if len(found) != 1:
            raise Unmatched(f"REPEATED: {name}: {len(found)} such parts in {where}")
        holder, start, end = found[0]
        whole = getattr(*holder)
        while end - start > 1 and (whole[end - 1].kind == "jump" and whole[end - 1].value == "break"
                                   or whole[end - 1].kind == "return" and not whole[end - 1].expressions):
            end -= 1
        if "tells" in rule:
            self.told_apart(name, rule["tells"].split("\n"), whole, start, where)
            end = len(whole)
        stretch = Stretch(self.units[where], holder, start, end, self.locals(where), False, self.tables)
        try:
            stretch.work_out(self.sets)
        except (Refused, copies.Unreadable) as problem:
            raise Unmatched(f"REPEATED: {name}: {problem}") from None
        return [stretch]

    def told_apart(self, name, wanted, whole, start, where):
        """Every way through a function's last part does one of two things and ends: 'wanted', which is now true, or
        another, now false"""
        function = self.units[where].function
        exits, marks = [], {}           # (each list that ends, but for its 'return'; {what stands for it: which it is})

        def search(statements, last):
            """The statements with their ends noted; 'last': nothing comes after them"""
            for at, one in enumerate(statements):
                if one.kind in ("switch", "do", "while", "for") and any(each.kind == "return" for each in one.walk()):
                    raise Unmatched(f"REPEATED: {name}: it ends inside a loop or a switch")
                if one.kind == "if":
                    for branch in ("body", "other"):
                        inner = items(getattr(one, branch))
                        if inner:
                            over = last and at == len(statements) - 1
                            made = search(inner, over)
                            setattr(one, branch, branch_of(made) if branch == "body" or made[0].kind != "if" else made)
            if leaves(statements[-1:]) and statements[-1].kind == "return":
                exits.append(statements[:-1])
            elif last and not (statements[-1].kind == "if" and leaves(statements[-1:])):
                exits.append(statements)
            else:
                return statements
            mark = statement_of("return")
            marks[id(mark)] = mark, exits[-1]
            return [mark]

        def filled(statements):
            made = []
            for one in statements:
                if id(one) in marks:
                    mine = filled(marks[id(one)][1])
                    kept, value = (len(mine) - len(wanted), "true") if ends_with(mine, wanted) else (len(mine) - len(other), "false")
                    made += mine[:kept] + [statement_of("return", name_node(value))]
                    continue
                if one.kind == "if":
                    one.body, one.other = branch_of(filled(one.body)), filled(one.other)
                    one.other = one.other if len(one.other) == 1 and one.other[0].kind == "if" else branch_of(one.other)
                elif one.kind == "block":
                    one.body = filled(one.body)
                made.append(one)
            return made

        def ends_with(statements, lines):
            return [text_of([one]) for one in statements[-len(lines):]] == lines
        found = search(whole[start:], True)
        others = [[text_of([one]) for one in some] for some in exits if not ends_with(some, wanted)]
        shared = 0
        while others and all(len(some) > shared and some[-1 - shared] == others[0][-1 - shared] for some in others):
            shared += 1
        if not shared or len(others) == len(exits):
            raise Unmatched(f"REPEATED: {name}: its ways do not end in two things")
        other = others[0][-shared:]
        ways = [copy.deepcopy(next(some[-len(lines):] for some in exits if ends_with(some, lines))) for lines in (wanted, other)]
        used = {node.value for way in ways for statement in way for one in statement.walk() for each in one.expressions
                for node in each.walk() if node.kind == "name"} & self.locals(where).names.keys()
        written_ = {node.parts[0].value for statement in whole[start:] for one in statement.walk() for each in one.expressions
                    for node in each.walk() if node.parts and node.parts[0].kind == "name"
                    and (node.kind == "assign" or node.value in ("&", "++", "--"))}
        if used & written_:
            raise Unmatched(f"REPEATED: {name}: {', '.join(used & written_)} changes before the end")
        self.ways = ways
        whole[start:] = filled(found)
        self.own.pop(where, None)

    def write(self, name, rule, places):
        first = places[0]
        for one in places[1:]:
            for mine, other in zip(first.shape.order, one.shape.order):
                if first.own.names[mine][:2] != one.own.names[other][:2]:
                    raise Refused(f"{mine} of {first.unit.name} and {other} of {one.unit.name} are of two types")
        order = list(first.shape.order)
        at = {id(one): list(one.shape.order) for one in places}
        given = [mine for number, mine in enumerate(order) if any(at[id(one)][number] in one.given for one in places)]
        gives = [mine for number, mine in enumerate(order) if any(at[id(one)][number] in one.gives for one in places)]
        # (a variable that only some places have set before: its first value, where the others have it so too)
        for number, mine in enumerate(order):
            if mine in given and any(at[id(one)][number] not in one.given for one in places):
                raise Refused(f"{mine} is given in some places only")
        valued = any(one.expressions for place in places for one in place.returns)
        partial = bool(first.returns) and not first.ends and not all(place.tail for place in places)
        if valued and not first.ends:
            raise Refused("a value handed back on some ways only")
        types = {(place.unit.function.type, place.unit.function.stars) for place in places}
        if valued and len(types) > 1:
            raise Refused("functions of two types")
        handed = gives[0] if len(gives) == 1 and not partial and not valued else None
        outs = [mine for mine in gives if mine != handed]
        if outs and not rule.get("outs"):
            raise Refused(f"it gives {', '.join(gives)}")
        result = ("bool", 0) if partial or self.ways else next(iter(types)) if valued else first.own.names[handed][:2] if handed \
            else ("void", 0)
        renamed = dict(rule.get("names", {}))
        unknown = [one for one in renamed if one not in order]
        if unknown:
            raise Unmatched(f"REPEATED: {name}: no variable {', '.join(unknown)} (there are {', '.join(order)})")
        constants, arguments = self.constants(name, rule, places)
        # (the records first, then the values; as the first function is given them, then in the order they come)
        params = [param[2] for param in first.unit.function.params]
        given.sort(key=lambda mine: (mine.startswith("p_") and first.own.names[mine][1] > 0,
                                     not (first.own.names[mine][1] and "struct" in first.own.names[mine][0]),
                                     params.index(mine) if mine in params else len(params)))
        body = copy.deepcopy([self.with_constants(statement, constants, first) for statement in first.statements]) \
            if constants else copy.deepcopy(first.statements)
        if partial:
            for one in (inner for statement in body for inner in statement.walk() if inner.kind == "return"):
                one.expressions = [name_node("true")]
            body.append(statement_of("return", name_node("false")))
        elif handed:
            body.append(statement_of("return", name_node(handed)))
        inside = [mine for mine in order if mine not in given]
        self.rename(body, renamed, outs)
        params = [(*first.own.names[mine][:2], renamed.get(mine, mine)) for mine in given if mine not in outs]
        params += [(kind, stars, said) for said, (kind, stars) in constants.values()]
        params += [(first.own.names[mine][0], first.own.names[mine][1] + 1, "p_" + renamed.get(mine, mine)) for mine in outs]
        if len({said for *_, said in params}) != len(params):
            raise Refused("two parameters of one name")
        declared = self.declarations(first, [mine for mine in inside if mine not in outs], renamed)
        paths = {self.files[self.entries[place.unit.name]] for place in places}
        static = len(paths) == 1 and not rule.get("file")
        head = f"{'static ' if static else ''}{result[0]} {'*' * result[1]}{name}(" + (", ".join(
            f"{kind} {'*' * stars}{said}" for kind, stars, said in params) or "void") + ")"
        text = comment_of(rule["comment"]) + head + "\n{\n" + "\n".join(lines_of(declared + body, 1)) + "\n}\n"
        self.add(name, text, head, places[0].unit.name, static, rule.get("file"))
        for number, place in reversed(list(enumerate(places))):
            names = dict(zip(order, at[id(place)]))
            call = call_of(name, [name_node(names[mine]) for mine in given if mine not in outs]
                           + [copy.deepcopy(arguments[key][number]) for key in constants]
                           + [Expression("unary", "&", [name_node(names[mine])], 0, 0) for mine in outs])
            self.call(place, call, names.get(handed) if handed else None, partial, valued)
        for unit in {id(place.unit): place.unit for place in places}.values():
            self.fold(unit, name)
            self.total.update(Joins(unit, self.facts, self.effects).run())
            unit.tidy()
            self.own.pop(unit.name, None)
        self.count["new"] += 1
        self.count["calls"] += len(places)

    def call(self, place, call, handed, partial, valued):
        """The call where the stretch was"""
        if self.ways:
            made = [if_of(call, self.ways[0] + [statement_of("return")]), *self.ways[1]]
        elif valued:
            made = [statement_of("return", call)]
        elif partial and not place.tail:
            made = [if_of(call, [statement_of("return")])]
        elif handed and handed in place.gives:
            made = [statement_of("expression", Expression("assign", "=", [name_node(handed), call], 0, 0))]
        else:
            made = [statement_of("expression", call)]
            whole = getattr(*place.holder)
            if place.ends and place.returns and not place.tail and not leaves(whole[place.last:place.last + 1]):
                made.append(statement_of("return"))
        place.put(made)

    def fold(self, unit, name):
        """A value that is only for the statement after it, one of the two the call of 'name': said in its place"""
        def named(node, wanted):
            return [one for one in node.walk() if one.kind == "name" and one.value == wanted]
        function = unit.function
        own = Locals(function)
        types = Types(self.facts, function)
        self.returned = function.type.replace("static ", ""), function.stars
        again = True
        while again:
            again = False
            uses = Counter(one.value for statement in function.body for each in statement.walk() for node in each.expressions
                           for one in node.walk() if one.kind == "name")
            for holder in lists(function):
                whole = getattr(*holder)
                for at, (one, after) in enumerate(zip(whole, whole[1:])):
                    node = one.expressions[0] if one.kind == "expression" else None
                    if node is None or node.kind != "assign" or node.value != "=" or node.parts[0].kind != "name" \
                            or after.kind not in ("expression", "return", "if") or not after.expressions:
                        continue
                    variable, value = node.parts[0].value, node.parts[1]
                    if own.names.get(variable, (0, 0, 0, True))[3] or uses[variable] != 2 \
                            or len(named(after.expressions[0], variable)) != 1 \
                            or not (name is None or named(value, name) or named(after.expressions[0], name)) \
                            or not self.foldable(after.expressions[0], variable, own.names[variable][:2], value, types):
                        continue
                    made = copy.deepcopy(after.expressions[0])
                    if made.kind == "name":
                        made = copy.deepcopy(value)
                    self.placed(made, variable, value)
                    if len(written(made)) > 90:
                        continue
                    after.expressions = [made]
                    if after.kind == "expression" and made.kind == "assign" and made.parts[0].kind == "name" \
                            and made.parts[0].value == variable:
                        continue
                    setattr(*holder, whole[:at] + whole[at + 1:])
                    again = True
                    break
                if again:
                    break

    @staticmethod
    def placed(node, variable, value):
        for at, part in enumerate(node.parts):
            if part.kind == "name" and part.value == variable:
                value = copy.deepcopy(value)
                node.parts[at] = value if node.kind == "call" or value.kind in ("name", "call", "member", "index", "number") \
                    or node.kind == "assign" else Expression("paren", None, [value], 0, 0)
            else:
                Shared.placed(part, variable, value)

    def foldable(self, node, variable, kind, value, types):
        """True if 'value' can be worked out where the variable is read: nothing before it there changes what it is, it
        changes nothing read there, and it is of the variable's type"""
        path = []

        def find(one):
            path.append(one)
            if one.kind == "name" and one.value == variable or any(find(part) for part in one.parts):
                return True
            path.pop()
            return False
        find(node)
        inside = {id(one) for one in path}
        calls = any(one.kind in ("call", "assign") or one.value in ("++", "--") for one in value.walk())
        for outer, inner in zip(path, path[1:]):
            if outer.value in ("&&", "||", "?") and outer.parts[0] is not inner or outer.kind == "conditional":
                return False
            for part in outer.parts:
                if part is inner or outer.kind == "assign" and part is outer.parts[0] and part.kind == "name":
                    continue
                for one in part.walk():
                    if one.kind in ("call", "assign") or one.value in ("++", "--") \
                            or calls and (one.kind in ("member", "index") or one.kind == "unary" and one.value == "*"):
                        return False
        if len(path) < 2:
            return tuple(kind) == self.returned
        outer = path[-2]
        if outer.kind == "call" and outer.parts[0].value in self.facts.takes:
            number = next(at for at, part in enumerate(outer.parts) if id(part) in inside) - 1
            return self.facts.takes[outer.parts[0].value][number] == kind
        found = types.type(value)
        return found is not None and tuple(found) == tuple(kind)

    def constants(self, name, rule, places):
        """({key: (name, type)}, {key: [the argument of each place]}) of the numbers the stretches differ in"""
        found, arguments = {}, {}
        self.spots = {}
        if "takes" not in rule:
            return found, arguments
        for number, (node, path) in enumerate(places[0].shape.constants):
            each = [place.shape.constants[number][0] for place in places]
            if len({self.tables[one.value] for one in each if one.kind == "name" and one.value in self.tables}) > 1:
                # (tables of two types: what takes both is what the call they are handed to makes of them)
                each = [place.shape.constants[number][1][-1] for place in places]
                if any(one.kind != "call" for one in each):
                    raise Refused(f"tables of two types: {', '.join(written(one) for one in each)}")
                node, path = path[-1], path[:-1]
            said = tuple(written(bare(one)) for one in each)
            if len(set(said)) == 1:
                continue
            try:
                kind = self.kind_of(node, path, places[0])
            except Refused:
                # (the rule says it: "uint16_t colour")
                told = [one.split()[0] for one in rule["takes"] if " " in one]
                if len(told) != 1:
                    raise
                kind = told[0], 0
            key = said, kind
            if key not in found:
                found[key] = None
                arguments[key] = [bare(one) for one in each]
            self.spots[id(node)] = key
        names = [one.split()[-1] for one in rule["takes"]]
        if len(names) != len(found):
            raise Unmatched(f"REPEATED: {name}: it takes {len(found)}: "
                             + "; ".join(f"{kind} {'*' * stars}of {', '.join(said)}" for said, (kind, stars) in found))
        return {key: (said, key[1]) for key, said in zip(found, names)}, arguments

    def with_constants(self, statement, constants, place):
        """A copy of a statement with the parameters where the numbers were"""
        def expression(node):
            if id(node) in self.spots:
                return name_node(constants[self.spots[id(node)]][0])
            made = Expression(node.kind, node.value, [expression(part) for part in node.parts], 0, 0)
            return made.parts[0] if made.kind == "paren" and made.parts[0].kind == "name" else made
        made = Statement(statement.kind, 0)
        made.value, made.type, made.names = statement.value, statement.type, statement.names
        made.expressions = [expression(node) for node in statement.expressions]
        made.body = [self.with_constants(one, constants, place) for one in statement.body]
        made.other = [self.with_constants(one, constants, place) for one in statement.other]
        return made

    def kind_of(self, node, path, place):
        """The type of a parameter that takes a number's place"""
        types = Types(self.facts, place.unit.function)
        if node.kind == "name" and node.value in self.tables:
            return self.tables[node.value], 1
        value = copies.constant(node)
        inner = node
        for outer in reversed(path):
            if isinstance(outer, Statement):
                break
            if outer.kind == "paren":
                pass
            elif outer.kind == "assign" and outer.parts[1] is inner:
                return self.fits(types.type(outer.parts[0]), node, value)
            elif outer.kind == "call" and outer.parts[0].kind == "name" and outer.parts[0].value in self.facts.takes:
                number = next(at for at, part in enumerate(outer.parts) if part is inner) - 1
                return self.fits(self.facts.takes[outer.parts[0].value][number], node, value)
            elif outer.kind == "binary" and outer.value in SIMPLE:
                pass
            elif outer.kind == "binary" and outer.value in ("==", "!=", "<", ">", "<=", ">="):
                other = types.type(outer.parts[outer.parts[0] is inner])
                if other is None or other[0].startswith("int") and any(one.value[-1] in "uU" for one in node.walk()
                                                                        if one.kind == "number"):
                    break
                return self.fits(other, node, value)
            elif outer.kind == "index" and outer.parts[1] is inner:
                return "uint8_t", 0
            else:
                break
            inner = outer
        raise Refused(f"no type for {written(node)} in {written(path[1] if len(path) > 1 else node)}")

    @staticmethod
    def fits(kind, node, value):
        found = re.fullmatch(r"u?int(8|16|32)_t", kind[0]) if kind and not kind[1] else None
        if kind is None or not kind[1] and found is None and kind[0] != "bool":
            raise Refused(f"no type for {written(node)}")
        if found and value is not None and value[0] >> int(found[1]):
            raise Refused(f"{written(node)} is no {kind[0]}")
        return kind

    @staticmethod
    def rename(statements, renamed, outs):
        """The variables by their new names, and those it gives by the pointers to them"""
        if not renamed and not outs:
            return

        def expression(node):
            if node.kind == "unary" and node.value == "&" and node.parts[0].kind == "name" and node.parts[0].value in outs:
                return name_node("p_" + renamed.get(node.parts[0].value, node.parts[0].value))
            if node.kind == "name" and node.value in outs:
                return Expression("unary", "*", [name_node("p_" + renamed.get(node.value, node.value))], 0, 0)
            if node.kind == "name":
                node.value = renamed.get(node.value, node.value)
            node.parts = [expression(part) for part in node.parts]
            return node
        for statement in statements:
            for one in statement.walk():
                one.expressions = [expression(node) for node in one.expressions]

    @staticmethod
    def declarations(place, names, renamed):
        """The declarations of what only the stretch uses, as its function has them"""
        found = []
        for statement in place.unit.function.body:
            if statement.kind == "declare":
                kept = [(renamed.get(name, name), stars, value) for name, stars, value in statement.names if name in names]
                if kept:
                    made = Statement("declare", 0)
                    made.type, made.names = statement.type, [
                        (name, stars, copy.deepcopy(value) if value is None or steady(value) else
                         name_node("NULL") if stars else Expression("number", "0", [], 0, 0)) for name, stars, value in kept]
                    made.expressions = [value for *_, value in made.names if value is not None]
                    found.append(made)
        return found

    def add(self, name, text, head, near, static, path):
        """A function of the program's more: its place, its prototype"""
        entry = near_entry = self.entries[near]
        while entry in self.keys or entry in self.files:
            entry += 1
        path = path or self.files[near_entry]
        if path not in [one for one, *_ in self.parts.files]:
            raise Unmatched(f"REPEATED: {name}: no file {path}")
        files = []
        for one, description, entries in self.parts.files:
            entries = list(entries)
            if one == path:
                at = entries.index(near_entry) if near_entry in entries else len(entries)
                entries.insert(at, entry)
            files.append((one, description, entries))
        self.parts.files = files
        self.files[entry], self.keys[entry], self.entries[name] = path, name, entry
        self.units[name] = unit = Unit(text)
        if not unit.same:
            raise Unmatched(f"REPEATED: {name}: not written back as it is\n{text}")
        last = unit.function.body[-1]
        if last.kind == "return" and last.expressions and last.expressions[0].kind == "name":
            self.fold(unit, None)
            unit.tidy()
        unit.changed = True
        self.new.append(name)
        function = unit.function
        self.facts.gives[name] = function.type.replace("static ", ""), function.stars
        self.facts.takes[name] = [(kind, stars) for kind, stars, *_ in function.params]
        if static:
            self.count["static"] += 1
            return
        # (by its file's others in the prototypes)
        beside = next((other for other in next(entries for one, _, entries in files if one == path)
                       if other != entry and other in self.keys and self.prototype(self.keys[other]) is not None), None)
        if beside is None:
            raise Unmatched(f"REPEATED: {name}: no prototype of {path}")
        near_at = self.prototype(near) if self.files[near_entry] == path else None
        self.prototypes.insert(near_at if near_at is not None else self.prototype(self.keys[beside]), head + ";")

    def prototype(self, name):
        wanted = re.compile(rf"^[a-z][^;(]*\b{re.escape(name)}\(")
        return next((at for at, line in enumerate(self.prototypes) if wanted.match(line)), None)

    # ---- a function there already is ----

    def bodies(self):
        """A stretch that is all of another function's body is a call of it"""
        known, sizes = defaultdict(list), set()
        order = {entry: at for at, entry in enumerate(entry for _, _, entries in self.parts.files for entry in entries)}
        twins, apart = self.said.get("TWINS", {}), set(self.said.get("APART", ()))
        used = self.twins(twins, apart, order)
        for name in sorted(self.units, key=lambda one: ("unused" in one, order.get(self.entries[one], 0))):
            unit = self.units[name]
            whole = [one for one in unit.function.body if one.kind != "declare"]
            if whole and whole[-1].kind == "return" and not whole[-1].expressions:
                whole.pop()
            if not unit.same or "(" in name or size(whole) < self.LEAST or name in apart:
                continue
            own = self.locals(name)
            first = next(at for at, one in enumerate(unit.function.body) if one.kind != "declare")
            stretch = Stretch(unit, (unit.function, "body"), first, first + len(whole), own, False, self.tables)
            known[stretch.shape.key].append((name, stretch))
            sizes.add(size(whole))
        for key, some in known.items():
            chosen = next((one for one in some if one[0] in twins), None)
            if chosen is not None:
                used.add(chosen[0])
                some.sort(key=lambda one: one is not chosen)
        unused = [name for name in twins if name not in used] + [name for name in apart if name not in self.units]
        if unused:
            raise SystemExit(f"REPEATED: TWINS or APART: no use of {', '.join(unused)}")
        least, most = min(sizes), max(sizes)
        for name, unit in list(self.units.items()):
            if not unit.same or "(" in name or not unit.function.body or size(unit.function.body) < least:
                continue
            again = True
            while again:
                again = False
                for many, stretch in sorted(self.stretches(name, least, most=most), key=lambda one: -one[0]):
                    if many not in sizes or stretch.shape.key not in known:
                        continue
                    other, body = known[stretch.shape.key][0]
                    if other == name or not self.callable(stretch, other, body):
                        continue
                    again = True
                    break

    def twins(self, wanted, apart, order):
        """The functions that are another one from their parameters on, whatever these are: the first keeps the body"""
        known, used = {}, set()
        for name in sorted(self.units, key=lambda one: (one not in wanted, "unused" in one, order.get(self.entries[one], 0))):
            unit = self.units[name]
            function = unit.function
            whole = [one for one in function.body if one.kind != "declare"]
            if not unit.same or "(" in name or size(whole) < self.LEAST - 1 or name in apart:
                continue
            said = {}
            key = re.sub(r"(?<![\w>.])[A-Za-z_]\w*", lambda word: f"${said.setdefault(word[0], len(said))}"
                         if word[0] in self.locals(name).names else word[0],
                         unit.text()[unit.text().index(f"{name}(") + len(name):])
            key = function.type.replace("static ", ""), function.stars, key
            other = known.setdefault(key, name)
            if other == name or self.units[other].function.type.startswith("static") \
                    and self.files[self.entries[name]] != self.files[self.entries[other]]:
                continue
            used.add(other)
            call = call_of(other, [name_node(param[2]) for param in function.params])
            function.body = [statement_of("expression" if key[:2] == ("void", 0) else "return", call)]
            unit.changed = True
            self.own.pop(name, None)
            self.count["bodies"] += 1
            self.calls_made.append((name, other))
        return used

    def callable(self, stretch, name, body):
        """True if the stretch is now a call of 'name', whose whole body it is"""
        unit = self.units[name]
        function = unit.function
        names = dict(zip(body.shape.order, stretch.shape.order))
        try:
            stretch.work_out(self.sets)
        except (Refused, copies.Unreadable):
            return False
        params = [param[2] for param in function.params]
        if any(param not in names for param in params) \
                or any(body.own.names[mine][:2] != stretch.own.names[other][:2] for mine, other in names.items()) \
                or any(other in stretch.given and mine not in params for mine, other in names.items()):
            return False
        valued = any(one.expressions for one in stretch.returns)
        if stretch.gives or valued and not (stretch.ends and (function.type, function.stars) == (
                stretch.unit.function.type, stretch.unit.function.stars)) \
                or not valued and (stretch.returns and not stretch.ends and not stretch.tail
                                   or (function.type.replace("static ", ""), function.stars) != ("void", 0)):
            return False
        if function.type.startswith("static") and self.files[self.entries[name]] != self.files[self.entries[stretch.unit.name]]:
            return False
        self.call(stretch, call_of(name, [name_node(names[param]) for param in params]), None, False, valued)
        stretch.unit.tidy()
        self.own.pop(stretch.unit.name, None)
        self.count["bodies"] += 1
        self.calls_made.append((stretch.unit.name, name))
        return True

    calls_made = []                     # (who calls whom, for a report)

    # ---- all of it ----

    def run(self):
        wrong = []
        for name in self.said.get("AGAIN", ()):
            self.called_again(name)
        for name in self.said.get("LAST", ()):
            self.last_after(name)
        for name, rule in {**self.said.get("NEW", {}), **self.said.get("PARTS", {})}.items():
            try:
                self.make(name, rule)
            except Unmatched as problem:
                wrong.append(str(problem))
        if wrong:
            raise SystemExit("\n".join(wrong))
        self.calls_made.clear()
        self.bodies()
        self.order()
        return self.parts, self.prototypes

    def order(self):
        """A file's own functions before the ones that call them"""
        statics = {name for name in self.new if self.units[name].function.type.startswith("static")}
        files = []
        for path, description, entries in self.parts.files:
            names = [self.keys.get(entry) for entry in entries]
            mine = [name for name in names if name in statics]
            words = {name: set(re.findall(r"\w+(?=\()", self.units[name].text())) for name in names if name in self.units}
            again = bool(mine)
            while again:
                again = False
                for name in mine:
                    first = next(at for at, one in enumerate(names) if one != name and name in words.get(one, ()))
                    at = names.index(name)
                    if at > first:
                        names.insert(first, names.pop(at))
                        entries = list(entries)
                        entries.insert(first, entries.pop(at))
                        again = True
            files.append((path, description, entries))
        self.parts.files = files


def comment_of(text, width=108):
    """A function's comment, as the others have it"""
    lines, line = [], "/*"
    for word in text.split():
        if len(line) + len(word) + 1 > width:
            lines.append(line)
            line = "  "
        line += " " + word
    return "\n".join(lines + [line + " */"]) + "\n"


def tidy(texts, prototypes, parts, opened, said, report=print):
    """The program's C and prototypes ({entry: text}), changed; see plainer.py"""
    facts = Facts(prototypes, parts, opened)
    units, keys, left = {}, {}, Counter()
    for key, text in texts.items():
        unit = Unit(text)
        units[unit.name], keys[key] = unit, unit.name
    effects = Effects(units, facts, said)
    total, done, count = Counter(), dict(texts), 0

    def join():
        for name, unit in units.items():
            if unit.same:
                total.update(Joins(unit, facts, effects).run())
    join()
    shared = Shared(units, keys, facts, effects, parts, prototypes, said, report)
    parts, prototypes = shared.run()
    total.update(shared.total)
    join()
    for key, name in keys.items():
        if units[name].changed:
            done[key] = units[name].text()
            count += done[key] != texts.get(key)
    report(f"repeated:   {total['guards']} conditions of one body, {total['tails'] + total['branches']} tails and "
           f"{total['heads']} heads of branches once, {total['told']} questions already answered, {total['ends']} ways out that "
           f"were the end, {total['cases']} cases with "
           f"another's; {shared.count['new']} functions of what others had in common, in {shared.count['calls']} places "
           f"({shared.count['static']} of one file); {shared.count['bodies']} calls of a function in the place of its body; "
           f"{count} functions")
    return done, prototypes
