# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        declared.py
Description: variables declared where they are first set, and none for a value used once
Version:     0.1.0
Created:     30-12-2026
Modified:    30-12-2026
Author:      Sebastian Toyos

The last of the passes over the C (see plainer.py). A function comes with every variable at its top, set to nothing; it leaves
with each declared as a person does it. No value changes: only where a variable is known, and what it is called.

  a variable for each thing   the writes that reach a same read are one variable; the parts that have nothing to do with each
                              other are taken apart, and are one again at the end where both are known in one place and
                              neither has a name of its own (Declarer.webs, split, joined)
  none that nobody needs      one that nothing sets is the 0 it has; one that is another's copy is that other; a value read
                              once, a little later, with nothing between that changes it, goes where it is read, if the line
                              is still easy to read (never, shared, copied, mirrored, inlined)
  where it is first set       in the innermost block that holds every use, by the statement that sets it: "int16_t x = ...;",
                              "for (uint8_t count = 0u; ...)". With no value before an if whose sides set it, or a call that
                              is handed its place. With its first value (0 or NULL) only if some way reads it, or a call that
                              is handed its place may leave it as it was (home, placed)
  its name                    the game's rules' first (NAMES, PARTS); a part's, by the field it is read from; no _2 where the
                              plain one is free or what it is read from or goes to gives a better one (told, parted, better)

What a call does to a variable it is handed the place of is worked out over the whole program (Outs): where it always sets it
before reading it the variable needs no first value; where some way of it does not, the variable keeps the one it has.

The game's rules (plain_rules/declared.py): CALM and BANKS, as loops.py has them; NAMES {(function, variable): name}; PARTS
{(function, variable): (the name of each of its parts, in order)}. A rule for no function, no variable or another number of
parts stops, and so does a name that is taken. A function with two parts that have a value each at one time and no name each
is left as it was, and the report says so.
"""
import re
from collections import Counter

from . import copies, loops
from .board_calls import Locals
from .c_text import Expression, Statement
from .copies import bare, block_of, number_of
from .leftovers import Unit

STEPS = {"+", "-", "*", "/", "%", "&", "|", "^", "<<", ">>"}
APART = "__"                        # (what tells the variables made of one apart until each has its name)


def nought(value):
    """True for the 0, the NULL or the false a variable is declared with"""
    return value is not None and (number_of(value) == 0 or value.kind == "name" and value.value in ("NULL", "false"))


def nothing(stars, kind=""):
    return Expression("name", "NULL" if stars else "false", [], 0, 0) if stars or kind == "bool" else Expression("number", "0", [], 0, 0)


def declaration(kind, names):
    new = Statement("declare", 0)
    new.type, new.names = kind, names
    new.expressions = [value for _, _, value in names if value is not None]
    return new


def without(body, name):
    """A function's statements without the declaration of a variable"""
    for statement in body:
        if statement.kind == "declare":
            statement.names = [one for one in statement.names if one[0] != name]
    return [one for one in body if one.kind != "declare" or one.names]


def assignment(name, value):
    new = Statement("expression", 0)
    new.expressions = [Expression("assign", "=", [Expression("name", name, [], 0, 0), value], 0, 0)]
    return new


# ---- the variables and the way ----

class Misnamed(Exception):
    """A name of the game's rules that is for nothing there, or is another's"""


class Look(Locals):
    """Every variable of a function, pointers too, and what is set and read at each step. A call that always sets what it
    is handed the place of sets it, and reads nothing"""

    def __init__(self, function, outs):
        super().__init__(function)
        self.outs = outs

    def look(self):
        self.variables = {name: copies.Variable(name, (kind, stars), True) for kind, stars, name, *_ in self.function.params}
        for statement in self.function.body:
            for name, stars, _ in statement.names if statement.kind == "declare" else ():
                self.variables[name] = copies.Variable(name, (statement.type, stars), False)
        self.way = copies.Way(self.function, self.variables)
        for atom in self.way.atoms:
            atom.events = [self.settled(atom, event) for event in atom.events]
        self.reached = copies.Reached(self.way)

    def settled(self, atom, event):
        if event[0] != "both" or len(event) < 4 or self.tangled(atom, event) or not self.outs.sets(event[3], event[4]):
            return event
        return ("def",) + event[1:]

    @staticmethod
    def tangled(atom, event):
        """True if the step reads the variable outside the call that is handed its place: before it or after, who knows"""
        inside = {id(node) for part in event[3].parts for node in part.walk()}
        return any(one[0] == "use" and one[1] == event[1] and id(one[2].node) not in inside
                   or one[0] == "both" and one[1] == event[1] and one is not event for one in atom.events)


class Outs:
    """Which functions of the program always set what a pointer they are given leads to, before they read it"""

    def __init__(self, functions):
        self.functions, self.known, self.ways = functions, {}, {}
        for name, function in functions.items():
            for at, (kind, stars, *_) in enumerate(function.params):
                if stars and not kind.startswith("const") and (stars > 1 or not kind.startswith("struct")) or stars > 1:
                    self.known[name, at] = True
        # (each is taken to until something in it says no: one that calls itself does what the rest of it does)
        pending = True
        while pending:
            pending = [key for key, sets in self.known.items() if sets and not self.always(*key)]
            self.known.update(dict.fromkeys(pending, False))

    def sets(self, call, at):
        return self.known.get((loops.called(call), at), False)

    def way(self, name):
        if name not in self.ways:
            function = self.functions[name]
            try:
                self.ways[name] = copies.Way(function, {param[2]: copies.Variable(param[2], None, True)
                                                        for param in function.params})
            except copies.Unreadable:
                self.ways[name] = None
        return self.ways[name]

    def always(self, name, at):
        way, param = self.way(name), self.functions[name].params[at][2]
        if way is None:
            return False
        ends = {atom.index for atom in way.ends}
        seen, pending = {0}, [way.entry]
        while pending:
            atom = pending.pop()
            does = self.does(atom, param)
            if does == "reads" or does is None and atom.index in ends:
                return False
            for after in atom.after if does is None else ():
                if after.index not in seen:
                    seen.add(after.index)
                    pending.append(after)
        return True

    def does(self, atom, param):
        """What a step does to what the parameter leads to: "sets", "reads" (or may), or None"""
        found = None
        for event in atom.events:
            if event[1] != param or event[0] == "def" and atom.index == 0:
                continue
            if event[0] != "use":
                return "reads"
            path = [node for node in event[2].path if isinstance(node, Expression)]
            outer = path[-1] if path else None
            if outer is not None and outer.kind == "unary" and outer.value == "*" and len(path) == 2 \
                    and path[0].kind == "assign" and path[0].value == "=" and path[0].parts[0] is outer:
                found = "sets"
            elif outer is not None and outer.kind == "call" and self.sets(outer, next(
                    number for number, part in enumerate(outer.parts) if part is event[2].node) - 1) \
                    and not any(node.kind == "ternary" or node.kind == "binary" and node.value in ("&&", "||")
                                for node in path):
                found = "sets"
            else:
                return "reads"
        return found


class Types(loops.Types):
    def type(self, node):
        inner = bare(node)
        if loops.called(inner) in ("DATA_OF", "LIST_OF"):
            return "const " + inner.parts[2].value, 1
        return super().type(node)


class Function(Unit):
    """A function whose variables are all declared at its top while it is worked on"""
    outs, zero = None, "0"

    def look(self):
        look = Look(self.function, self.outs)
        look.look()
        return look


def raised(unit):
    """The declarations with a value, or inside a block, as a plain one at the top and an assignment: each variable by a name
    of its own"""
    function = unit.function
    taken = {param[2] for param in function.params}
    top = []

    def fresh(name):
        number = 1
        while (new := name if number == 1 else f"{name}{APART}{number}") in taken:
            number += 1
        taken.add(new)
        return new

    def renamed(node, names):
        for one in node.walk():
            if one.kind == "name" and one.value in names:
                one.value = names[one.value]

    def visit(statements, names):
        found, names = [], dict(names)
        for statement in statements:
            if statement.kind == "declare":
                for name, stars, value in statement.names:
                    if value is not None:
                        renamed(value, names)
                    names[name] = fresh(name)
                    top.append((statement.type, names[name], stars))
                    if value is not None and not (nought(value) and statements is function.body
                                                  and all(one.start == -1 for one in found)):
                        found.append(assignment(names[name], value))
                        found[-1].start = -1
                continue
            inner = names
            if statement.kind == "for" and statement.other:
                first = visit(statement.other, names)
                inner = dict(names)
                for (_, new, _) in top:
                    if new.split(APART)[0] in [one[0] for one in statement.other[0].names]:
                        inner[new.split(APART)[0]] = new
                if len(first) != 1:
                    raise copies.Unreadable("a for with more than a counter")
                statement.other = first
            for node in statement.expressions:
                renamed(node, inner)
            statement.body = visit(statement.body, inner)
            if statement.kind != "for":
                statement.other = visit(statement.other, inner)
            found.append(statement)
        return found
    body = visit(function.body, {})
    function.body = [declaration(kind, [(name, stars, nothing(stars, kind))]) for kind, name, stars in top] + body


def cased(statements, wrap):
    """What each case of a switch does in a block of its own ('wrap'), or out of it where the block declares nothing"""
    for statement in statements:
        for inner in statement.walk():
            if inner.kind != "switch":
                continue
            found, group = [], []
            for one in inner.body[0].body + [None]:
                if one is not None and one.kind != "case":
                    if wrap or one.kind != "block" or any(part.kind == "declare" for part in one.body):
                        group.append(one)
                    else:
                        group += one.body
                    continue
                found += [block_of(group)] if wrap and len(group) > 1 else group
                group = []
                found += [one] if one is not None else []
            inner.body[0].body = found


# ---- one function ----

class Home:
    """Where a variable is declared: 'path' is [(a list of statements, a place in it)] down to it, 'how' what is there:
    "set" (the statement that sets it), "for" (the start of that loop), "bare" (before it, with no value), "first" (before
    it, with its first value, which some way reads)"""

    def __init__(self, path, how):
        self.path, self.how = path, how

    def holds(self, other):
        """True if the variable declared here is known where the other is declared"""
        depth = len(self.path) - 1
        if len(other.path) <= depth or any(one[0] is not two[0] or one[1] != two[1]
                                           for one, two in zip(self.path[:depth], other.path)):
            return False
        (one, at), (two, there) = self.path[depth], other.path[depth]
        if one is not two:
            return False
        if self.how == "for":
            return there == at and (len(other.path) > depth + 1 or other.how == "for")
        return there >= at

    def meets(self, other):
        return self.holds(other) or other.holds(self)


class Declarer(loops.Tidier):
    """One function's variables, where a person declares them"""

    def __init__(self, unit, facts, effects, said):
        super().__init__(unit, facts, effects)
        self.said = said
        self.origin, self.chosen = {}, set()

    def look(self):
        super().look()
        self.types = Types(self.facts, self.unit.function)

    def run(self):
        cased(self.unit.function.body, True)
        self.look()
        self.split()
        while self.never() or self.shared() or self.copied() or self.mirrored() or self.inlined():
            self.look()
        self.told()
        self.parted()
        self.joined()
        self.better()
        self.joined()
        self.stepped()
        self.placed()
        cased(self.unit.function.body, False)
        self.unit.changed = True
        return self.count

    # ---- a variable for each thing ----

    def webs(self, name):
        """The writes of a variable that reach a same read, and those reads: [[(step, event)]], in order"""
        parents = {}

        def top(one):
            while parents.setdefault(one, one) != one:
                one = parents[one]
            return one
        reached = self.reached
        spots = {}
        for number, (atom, place) in enumerate(reached.definitions):
            if atom.events[place][1] != name:
                continue
            top((atom.index, place))
            spots[atom.index, place] = atom
            for use, at in reached.uses.get(number, []):
                spots[use.index, at] = use
                parents[top((atom.index, place))] = top((use.index, at))
        for atom in self.atoms:
            same = [at for at, event in enumerate(atom.events) if event[1] == name]
            for at in same:
                if (atom.index, at) not in spots:
                    raise copies.Unreadable("a read nothing reaches")
            if any(atom.events[at][0] == "both" and len(atom.events[at]) > 3 for at in same):
                for at in same[1:]:
                    parents[top((atom.index, at))] = top((atom.index, same[0]))
        found = {}
        for key in sorted(spots):
            found.setdefault(top(key), []).append((spots[key], spots[key].events[key[1]]))
        return list(found.values())

    def first_value(self, atom, event):
        """True for a variable's declaration, or a parameter's value"""
        return event[0] == "def" and (atom.index == 0 or atom.statement is not None and atom.statement.kind == "declare")

    def split(self):
        """Each thing a variable holds that has nothing to do with the others it holds, by a name of its own"""
        taken = set(self.types.names)
        new = []
        for name, variable in sorted(self.look_at.variables.items()):
            webs = [web for web in self.webs(name) if len(web) > 1 or not self.first_value(*web[0]) or variable.param]
            for web in webs[1:]:
                number = 2
                while (other := f"{name}{APART}{number}") in taken:
                    number += 1
                taken.add(other)
                self.origin[other] = self.origin.get(name, name)
                new.append(declaration(variable.type[0], [(other, variable.type[1], nothing(variable.type[1], variable.type[0]))]))
                for atom, event in web:
                    if not self.first_value(atom, event):
                        (event[2].node if event[0] == "use" else event[2]).value = other
                self.count["split"] += 1
        self.unit.function.body = new + self.unit.function.body
        if new:
            self.unit.tidy()
        self.look()

    # ---- the variables nobody needs ----

    def never(self):
        """A variable nothing sets, handed to a function or kept somewhere: the 0 it has"""
        for order, (atom, at) in enumerate(self.reached.definitions):
            name = atom.events[at][1]
            uses = self.reached.uses.get(order, [])
            if not self.first_value(atom, atom.events[at]) or self.look_at.variables[name].param or not uses:
                continue
            slots = [one.events[spot][2] for one, spot in uses if one.events[spot][0] == "use"
                     and self.reached.reaching[one.index, spot] == 1]
            outer = [slot.path[-1] for slot in slots if slot.path]
            if len(slots) != len(uses) or any(isinstance(one, Statement) or one.kind != "call" and not (
                    one.kind == "assign" and one.value == "=") for one in outer):
                continue
            for slot in slots:
                self.put(slot, Expression("name", "NULL", [], 0, 0) if self.look_at.variables[name].type[1]
                         else Expression("number", self.unit.zero, [], 0, 0))
            return self.done("never")
        return False

    def copied(self):
        """A variable that is only another name of one, wherever it is read"""
        for atom, name, value, uses in self.definitions():
            other = bare(value)
            if other.kind != "name" or other.value not in self.look_at.variables or other.value == name \
                    or self.types.names[name] != self.types.names[other.value] \
                    or not self.clear(atom, name, uses, (set(), {other.value})):
                continue
            for _, slot in uses:
                self.put(slot, other)
            return self.done("copied", atom, *(one for one in self.atoms if self.same(one, other.value)))
        return False

    def mirrored(self):
        """Two variables with one value from a step on: "old = now; now = old - step;" is "now -= step;", and in
        "now = old; if (old == 0)" it is the new one that is looked at, so nobody needs the first any more"""
        known = list(self.definitions())
        for atom in self.atoms:
            pair = self.look_at.assignment(atom)
            other = bare(pair[1]) if pair else None
            if pair is None or other.kind != "name" or other.value not in self.look_at.variables or other.value == pair[0] \
                    or self.types.names[pair[0]] != self.types.names[other.value]:
                continue
            for start, name, _, uses in known:
                if start is atom:
                    for one, slot in uses:
                        step = self.look_at.assignment(one)
                        if step is not None and step[0] == other.value and bare(step[1]).kind == "binary" \
                                and bare(bare(step[1]).parts[0]) is slot.node \
                                and self.clear(atom, name, [(one, slot)], (set(), {other.value})):
                            self.put(slot, other)
                            return self.done("copied")
                elif name == other.value and len(uses) > 1 and any(one is atom for one, _ in uses) \
                        and not self.without(start, atom, name):
                    uses = [(one, slot) for one, slot in uses if one is not atom]
                    # (up to each nothing gives either another value)
                    if self.clear(atom, "", uses, (set(), {pair[0], name})):
                        for _, slot in uses:
                            self.put(slot, Expression("name", pair[0], [], 0, 0))
                        return self.done("copied")
        return False

    def stepped(self):
        """ "x = x + 1;" is "x += 1;" """
        for statement in self.unit.statements():
            for node in statement.expressions if statement.kind == "expression" else ():
                value = bare(node.parts[1]) if node.kind == "assign" and node.value == "=" else None
                if value is not None and value.kind == "binary" and value.value in STEPS and node.parts[0].kind == "name" \
                        and node.parts[0].value in self.look_at.variables and bare(value.parts[0]).kind == "name" \
                        and bare(value.parts[0]).value == node.parts[0].value:
                    node.value, node.parts = value.value + "=", [node.parts[0], bare(value.parts[1])]
        self.look()

    def shared(self):
        """Two variables one of which is set to the other, of one type and never in use with two values: one, where a name
        that says something is not lost"""
        alive = self.wanted()
        parts = Counter(self.original(name) for name in self.look_at.variables)
        for copy_ in self.atoms:
            pair = self.look_at.assignment(copy_)
            other = bare(pair[1]) if pair else None
            if pair is None or other.kind != "name" or other.value not in self.look_at.variables or other.value == pair[0] \
                    or any(self.look_at.variables[name].param for name in (pair[0], other.value)) \
                    or self.types.names[pair[0]] != self.types.names[other.value]:
                continue
            name, other = pair[0], other.value
            if copies.stem(self.original(name)) == copies.stem(self.original(other)):
                keep, gone = sorted((name, other), key=lambda one: (copies.plainness(self.original(one)), APART in one, one))
            elif parts[self.original(other)] > 1 and self.sets(name) == 1:
                keep, gone = name, other
            else:
                continue
            if all(self.apart(atom, {name, other}, alive) for atom in self.atoms):
                self.unit.function.body = without(self.unit.function.body, gone)
                self.rename(gone, keep)
                return self.done("shared", *(atom for atom in self.atoms if self.same(atom, keep)))
        return False

    def sets(self, name):
        return sum(event[0] != "use" and event[1] == name and not self.first_value(atom, event)
                   for atom in self.atoms for event in atom.events)

    @staticmethod
    def same(atom, name):
        """True for the step "name = name;" """
        node = atom.statement.expressions[0] if atom.statement is not None and atom.statement.kind == "expression" else None
        return node is not None and node.kind == "assign" and node.value == "=" \
            and all(bare(part).kind == "name" and bare(part).value == name for part in node.parts)

    def apart(self, atom, both, alive):
        """True if no step gives one of two variables a value while something may read what the other has"""
        after = frozenset().union(*(alive[one.index] for one in atom.after))
        pair = self.look_at.assignment(atom)
        if pair is not None and {pair[0], getattr(bare(pair[1]), "value", None)} == both and bare(pair[1]).kind == "name":
            return True
        sets = [event[1] for event in atom.events if event[0] != "use" and event[1] in both
                and not self.first_value(atom, event)]
        if len(set(sets)) > 1 or atom.index == 0 and both <= after:
            return False
        return not sets or not (both - {sets[0]}) & after

    def kept(self, slot, kind, value):
        if not kind[1]:
            return super().kept(slot, kind, value)
        value = bare(value)
        now = self.types.type(value)
        # (a pointer is what it points at by its type, and the program's are never mixed)
        return now == kind or value.kind in ("index", "member", "name") or value.kind == "call" and (now or ("void",))[0] != "void"

    def clear(self, start, name, uses, read, last=()):
        """As loops.py has it; and in the very next step what is written is written once the place it goes to is known, so
        "PLAYER_VALUES(ram.running)->lives--" does not change what it reads"""
        if super().clear(start, name, uses, read, last):
            return True
        root = self.expression_of(uses[0][0]) if len(uses) == 1 and start.after == [uses[0][0]] else None
        if root is None or self.effects.target(root) is None or not any(one is root for one in uses[0][1].path):
            return False
        effects = [self.effects.written(part, self.types) for part in root.parts]
        return not any(self.hit(effect, *read) for effect in effects)

    def inlined(self):
        """A value read once, a little later, where it is read"""
        for atom, name, value, uses in self.definitions():
            if len(uses) != 1:
                continue
            (use, slot), = uses
            statement = slot.path[0] if isinstance(slot.path[0], Statement) else use.statement
            if statement is None or id(statement) not in self.loops or statement.kind == "for" \
                    or self.loops[id(statement)] != self.loops[id(atom.statement)]:
                continue
            kind, whole = self.types.names[name], bare(value)
            if not self.fine(atom, name, whole, statement, slot, False) or not self.kept(slot, kind, whole):
                continue
            if self.effects.does(value):
                if atom.after != [use] or not self.first(slot, statement, value):
                    continue
            elif not self.clear(atom, name, uses, self.look_up(value)):
                continue
            if self.too_long(use, slot, whole):
                continue
            self.put(slot, whole)
            return self.done("inlined", atom)
        return False

    def fine(self, atom, name, value, statement, slot, direct):
        around, at = self.lists[id(atom.statement)]
        top = next((place for place in range(at + 1, len(around))
                    if any(inner is statement for inner in around[place].walk())), None)
        if top is None or top - at > 4:
            return False
        own, outer = loops.operations(value), slot.path[-1]
        direct = statement.kind in ("expression", "return") and (isinstance(outer, Statement) or len(slot.path) == 1
                                                                 and outer.kind == "assign" and outer.value == "=")
        if direct:
            return True
        around = sum(loops.operations(node) for node in statement.expressions)
        if own == 0:
            return around <= 5
        # (what a parameter is called says what the variable did)
        takes = isinstance(outer, Expression) and outer.kind == "call" and not loops.macro(loops.called(outer) or "x")
        return takes and own <= 3 and around <= 3 or own <= 1 and around <= 3

    def original(self, name):
        return self.origin.get(name, name).split(APART)[0]

    # ---- where it is declared ----

    def homes(self):
        """{variable: its Home}"""
        where = {}

        def visit(statements, path):
            for at, statement in enumerate(statements):
                here = path + [(statements, at)]
                if statement.kind == "declare":
                    continue
                for node in statement.expressions:
                    for one in node.walk():
                        if one.kind == "name" and one.value in self.look_at.variables:
                            where.setdefault(one.value, []).append((here, statement))
                if statement.kind == "for" and statement.other:
                    for one in statement.other[0].expressions[0].walk():
                        if one.kind == "name" and one.value in self.look_at.variables:
                            where.setdefault(one.value, []).append((here, statement))
                visit(statement.body, here)
                if statement.kind != "for":
                    visit(statement.other, here)
        visit(self.unit.function.body, [])
        self.alive = self.wanted()
        return {name: self.home(name, places) for name, places in where.items()
                if not self.look_at.variables[name].param}

    def wanted(self):
        """At each step, the variables something may read from there on before they are set"""
        alive = [frozenset() for _ in self.atoms]
        before = {}
        for atom in self.atoms:
            for after in atom.after:
                before.setdefault(after.index, []).append(atom)
        pending = list(self.atoms)
        while pending:
            atom = pending.pop()
            now = set().union(*(alive[after.index] for after in atom.after))
            for event in reversed(atom.events):
                if event[0] != "def":
                    now.add(event[1])
                elif not self.first_value(atom, event) or self.look_at.variables[event[1]].param:
                    now.discard(event[1])
            if now != alive[atom.index]:
                alive[atom.index] = frozenset(now)
                pending += before.get(atom.index, [])
        return alive

    def turn(self, loop):
        """The variables a turn of a loop may read before it sets them"""
        test = next(atom for atom in self.atoms if atom.statement is loop and atom.number == 0)
        starts = test.after if test.when is None else test.when.get(True, [])
        return frozenset().union(*(self.alive[atom.index] for atom in starts))

    def home(self, name, places):
        paths = [path for path, _ in places]
        depth = 0
        while all(len(path) > depth + 1 for path in paths) \
                and all(path[depth][0] is paths[0][depth][0] and path[depth][1] == paths[0][depth][1]
                        and path[depth + 1][0] is paths[0][depth + 1][0] for path in paths):
            depth += 1
        # (a body with no braces is no place for a declaration, nor the block of a switch; a turn that reads what the one
        # before left has it outside the loop)
        while depth and (not self.is_block(paths[0], depth) or any(
                name in self.turn(paths[0][level][0][paths[0][level][1]]) for level in range(depth)
                if paths[0][level][0][paths[0][level][1]].kind in ("do", "while", "for"))):
            depth -= 1
        around = paths[0][depth][0]
        first = min(path[depth][1] for path in paths)
        path, statement = paths[0][:depth] + [(around, first)], around[first]
        if name in self.alive[0]:
            return Home(path, "first")
        if statement.kind == "expression" and statement.expressions[0].kind == "assign" \
                and statement.expressions[0].value == "=" and statement.expressions[0].parts[0].kind == "name" \
                and statement.expressions[0].parts[0].value == name \
                and not copies.mentions(statement.expressions[0].parts[1], name):
            return Home(path, "set")
        if statement.kind == "for" and statement.other and all(path[depth][1] == first for path in paths):
            node = statement.other[0].expressions[0]
            if node.kind == "assign" and node.value == "=" and node.parts[0].kind == "name" and node.parts[0].value == name:
                return Home(path, "for")
        return Home(path, "bare")

    @staticmethod
    def is_block(path, depth):
        """True if the list of statements at 'depth' is a block's, in braces, and no switch's"""
        around, at = path[depth - 1]
        outer = around[at]
        if outer.kind != "block" or outer.body is not path[depth][0]:
            return False
        return depth < 2 or path[depth - 2][0][path[depth - 2][1]].kind != "switch"

    # ---- the names ----

    def field(self, value):
        """The name of the field (or of what a pointer of the function's leads to) a value is read from, or None"""
        value = bare(value)
        while value.kind == "cast":
            value = bare(value.parts[0])
        if value.kind == "call" and len(value.parts) == 2 and loops.macro(loops.called(value) or "x"):
            value = bare(value.parts[1])
        if value.kind == "member":
            return re.sub(r"^\W+", "", value.value)
        if value.kind == "unary" and value.value == "*" and bare(value.parts[0]).kind == "name":
            return re.sub(r"^p_", "", bare(value.parts[0]).value)
        return None

    def sources(self, name):
        """What a variable is read from: names of fields, None for anything else that is no number nor worked out from it"""
        found = set()
        for atom in self.atoms:
            for event in atom.events:
                if event[1] != name or event[0] == "use" or self.first_value(atom, event):
                    continue
                pair = self.look_at.assignment(atom) if len(event) < 4 else None
                if pair is None:
                    if len(event) > 3:
                        found.add(None)
                elif bare(pair[1]).kind != "number" and not copies.mentions(pair[1], name):
                    found.add(self.field(pair[1]))
        return found

    def goes(self, name):
        """What a variable goes to, most often first: the parameters it is handed to, the fields it is kept in"""
        found = Counter()
        for atom in self.atoms:
            for event in atom.events:
                if event[1] != name:
                    continue
                if event[0] == "use":
                    outer = event[2].path[-1] if event[2].path else None
                    node = event[2].node
                    if isinstance(outer, Statement) or outer is None:
                        continue
                    if outer.kind == "call" and loops.called(outer) in self.effects.units:
                        at = next(number for number, part in enumerate(outer.parts) if part is node) - 1
                        found[self.effects.units[loops.called(outer)].function.params[at][2]] += 1
                    elif outer.kind == "assign" and outer.value == "=" and outer.parts[1] is node and self.field(outer.parts[0]):
                        found[self.field(outer.parts[0])] += 1
                elif len(event) > 3 and loops.called(event[3]) in self.effects.units:
                    param = self.effects.units[loops.called(event[3])].function.params[event[4]][2]
                    found[re.sub(r"^p_", "", param)] += 1
        return [one for one, _ in found.most_common()]

    def free(self, name, homes, called, but=()):
        """True if a variable can be called so where it is known; 'but' are to be called so too"""
        variables = self.look_at.variables
        return not (called in variables and variables[called].param or called in self.effects.units
                    or called in self.facts.tables or called in self.facts.gives or called in ("ram", "NULL")
                    or loops.macro(called) or called in copies.GENERIC and called != self.original(name)) \
            and not any(other != name and other not in but and self.original(other) == called
                        and homes[other].meets(homes[name]) for other in homes)

    def told(self):
        """What the game's rules call a variable, or each of the parts it is in"""
        parts = {}
        for name in sorted(self.look_at.variables, key=lambda name: (self.original(name), int((name.split(APART) + ["1"])[1]))):
            if any(event[1] == name and not self.first_value(atom, event) for atom in self.atoms for event in atom.events):
                parts.setdefault(self.original(name), []).append(name)
        for table in ("PARTS", "NAMES"):
            for (function, called), new in self.said.get(table, {}).items():
                if function != self.unit.name:
                    continue
                mine = parts.get(called, [])
                if not mine or table == "PARTS" and len(mine) != len(new):
                    raise Misnamed(f"{table}: {function}: {called} is in {len(mine)} parts")
                named = dict(zip(mine, new)) if table == "PARTS" else dict.fromkeys(mine, new)
                self.origin.update(named)
                self.chosen.update(named)
        homes = self.homes()
        for name in self.chosen:
            if not self.free(name, homes, self.original(name), self.chosen):
                raise Misnamed(f"{self.unit.name}: the name {self.original(name)} is another's")

    def parted(self):
        """The parts of a variable that are known in one place and are read from two fields: each by its field's name, if it is
        an object or its own name already says that and more"""
        homes = self.homes()
        sources = {name: self.sources(name) for name in homes}
        first = {}
        for name in homes:
            first.setdefault(self.original(name), []).append(name)
        for called, names in first.items():
            if len(names) < 2 and not self.look_at.variables.get(called, copies.Variable("", None, False)).param:
                continue
            for name in names:
                field = next(iter(sources[name])) if len(sources[name]) == 1 else None
                beside = [other for other in names if other != name and homes[other].meets(homes[name])]
                if field in (None, called) or not beside or any(sources[other] == {field} for other in beside) \
                        or not (self.look_at.variables[name].type == ("struct object", 1)
                                or set(field.split("_")) <= set(called.split("_"))) \
                        or not self.free(name, homes, field):
                    continue
                self.origin[name] = field
                self.chosen.add(name)
                self.count["named"] += 1

    def better(self):
        """The variables with a number at the end of their name because another had it: by it where it is free, or by what they
        are read from or go to; or they are the other one, where the two never have a value at one time"""
        homes = self.homes()
        for name in homes:
            called = self.original(name)
            if name in self.chosen or not re.search(r"\d$", called):
                continue
            goes = self.goes(name)
            if re.match(r"ignored\d", called):
                names = [f"ignored_{one}" for one in goes if len(goes) == 1] + ["ignored"]
            elif not re.search(r"_\d$", called):
                continue
            else:
                sources = self.sources(name)
                names = [copies.stem(called)] + ([next(iter(sources))] if len(sources) == 1 else []) + goes
            found = next((one for one in names if one and not re.search(r"\d$", one) and self.free(name, homes, one)), None) \
                or self.twin(name, copies.stem(called), homes)
            if found is not None:
                self.origin[name] = found
                self.count["named"] += 1

    def twin(self, name, called, homes):
        """'called' if every variable of that name that is known beside this one can be the same as it"""
        others = [other for other in homes if self.original(other) == called and homes[other].meets(homes[name])]
        types = self.look_at.variables
        return called if others and all(types[other].type == types[name].type and all(
            self.apart(atom, {name, other}, self.alive) for atom in self.atoms) for other in others) else None

    # ---- the ones that are one after all ----

    def rename(self, old, new):
        for statement in self.unit.statements():
            statement.names = [(new if one[0] == old else one[0], *one[1:]) for one in statement.names]
            for node in statement.expressions:
                for one in node.walk():
                    if one.kind == "name" and one.value == old:
                        one.value = new

    def crossed(self, homes):
        """Stops at two parts of a variable that have a value each at one time: they need a name each"""
        by = {}
        for name in self.look_at.variables:
            by.setdefault(self.original(name), []).append(name)
        for names in by.values():
            for at, one in enumerate(names):
                for two in names[at + 1:]:
                    if not all(self.apart(atom, {one, two}, self.alive) for atom in self.atoms):
                        raise copies.Unreadable(f"{one} and {two} at one time")

    def joined(self):
        """Two parts of one variable known in the same place are one again"""
        while True:
            homes = self.homes()
            self.crossed(homes)
            names = sorted(homes, key=lambda name: (name.count(APART), name))
            pair = next(((one, two) for at, one in enumerate(names) for two in names[at + 1:]
                         if self.original(one) == self.original(two) and homes[one].meets(homes[two])), None)
            if pair is None:
                param = next((name for name in names if self.original(name) in self.look_at.variables
                              and self.look_at.variables[self.original(name)].param), None)
                if param is None:
                    return
                pair = self.original(param), param
            self.count["split"] -= 1
            self.unit.function.body = without(self.unit.function.body, pair[1])
            self.rename(pair[1], pair[0])
            self.look()

    # ---- the declarations ----

    def placed(self):
        homes, variables = self.homes(), self.look_at.variables
        old = [statement for statement in self.unit.function.body if statement.kind == "declare"]
        before = {}
        for name, home in homes.items():
            around, at = home.path[-1]
            kind, stars = variables[name].type
            self.count[home.how] += 1
            if home.how in ("set", "for"):
                statement = around[at] if home.how == "set" else around[at].other[0]
                new = declaration(kind, [(name, stars, statement.expressions[0].parts[1])])
                if home.how == "set":
                    around[at] = new
                else:
                    around[at].other = [new]
            else:
                kinds = before.setdefault((id(around), at), (around, {}))[1]
                kinds.setdefault((kind, home.how), []).append((name, stars, nothing(stars, kind) if home.how == "first" else None))
        for (_, at), (around, kinds) in sorted(before.items(), key=lambda one: -one[0][1]):
            around[at:at] = [declaration(kind, names) for (kind, _), names in kinds.items()]
        self.unit.function.body = [one for one in self.unit.function.body if not any(one is each for each in old)]
        for name in homes:
            if self.original(name) != name:
                self.rename(name, self.original(name))


def tidy(texts, prototypes, parts, opened, said, report=print):
    """The program's C and prototypes ({entry: text}), changed; see plainer.py"""
    # (a file's own functions are in no header)
    own = [found[1] + ";" for found in (re.search(r"^static ([a-z][^\n;]*\))$", text, re.M) for text in texts.values()) if found]
    return tidied(texts, loops.Facts([*prototypes, *own], parts, opened), said, report), prototypes


def tidied(texts, facts, said, report=print):
    units, keys, left = {}, {}, Counter()
    for key, text in texts.items():
        unit = Function(text)
        if not unit.same:
            left["not written back as it was"] += bool(unit.function.body)
        else:
            raised(unit)
            units[unit.name], keys[key] = unit, unit.name
    lost = {function for table in ("PARTS", "NAMES") for function, _ in said.get(table, {})} - set(units)
    if lost:
        raise SystemExit("declared: names for no function: " + ", ".join(sorted(lost)))
    # (the program's numbers say they are unsigned or they do not: see literals.py)
    Function.zero = max(("0", "0u"), key=lambda zero: sum(len(re.findall(rf"[(=,] ?{zero}[,);]", text)) for text in texts.values()))
    Function.outs = Outs({name: unit.function for name, unit in units.items()})
    effects = loops.Effects(units, facts, said)
    total, done, count, wrong = Counter(), dict(texts), 0, []
    for key, name in keys.items():
        unit = units[name]
        try:
            one = Declarer(unit, facts, effects, said)
            total.update(one.run())
        except copies.Unreadable as problem:
            left[f"{problem}: {name}"] += 1
            continue
        except Misnamed as problem:
            wrong.append(str(problem))
            continue
        done[key] = unit.text()
        count += done[key] != texts[key]
    if wrong:
        raise SystemExit("declared:\n  " + "\n  ".join(wrong))
    report(f"declared:   {total['set']} variables declared with their value, {total['for']} in their loop, {total['bare']} "
           f"before what sets them, {total['first']} with a first value something reads, {total['split']} made apart, "
           f"{total['inlined']} read once, {total['copied'] + total['shared']} copies and {total['never']} never set gone, "
           f"{total['named']} named anew; "
           f"{count} functions")
    if sum(left.values()):
        report("            as they were: " + ", ".join(why for why, many in left.most_common() if many))
    return done
