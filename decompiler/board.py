# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        board.py
Description: what the C still does for the arcade's board: the bank it chose, the video memory by its places, block copies
Version:     0.1.0
Created:     30-12-2026
Modified:    30-12-2026
Author:      Sebastian Toyos

  Kept        a variable of the state that says something of the board (which bank of the data is there) and that nothing
              of the game asks: only the state is compared with the original's, once a frame, and what is copied from it
              into the state. Followed over the whole program: what a function found and put back is not touched at all, a
              value nothing looks at before the next one is not written, nor one that is there already.
  Screen      the two halves of a cell of the screen, its tile and its colour, are a cell drawn, or erased; a loop over the
              cells of a row, one run of them; one that goes down a row each turn counts the rows; a place is said where it
              is drawn at, by its layer, its column and its row, when it is only that.
  Memory      a stretch of bytes cleared or copied by its place and its length: a whole record, the variables that have a
              name together (VARIABLES, fields of the struct of the variables), or a record's fields from one to another; the
              same, right on a computer of either byte order. And a word written over two fields: the fields it is.
  shifts      a shift of what is shifted already: one shift.

Every step proves its case in the C it is given, and leaves what it cannot prove. The rules (plain_rules/board.py), each
apart, so that a game without one of them has nothing done of it:
  KEPT         {"variable": the variable, "start": the routine that lets the frames run, "apart": {struct: why no pointer
               to one is at the variable, or at what is copied from it}, "never": {function: (the ones that would run it,
               why they do not)}}
  SCREEN       the functions that draw, the layers' places and sizes: see the rules themselves
  VARIABLES    {name: (address, kind, how many)}: the stretches of variables cleared together
  MEMORY       {"PLACES": {a macro that is a place: the address}, "LINKS": {a field that keeps a record's place: its kind}}
  FUNCTIONS    {function: [(old C, new C, why[, how many times])]}: what no general step can tell (board_calls.py's rules);
               several old ones, (one, other), where a pass before this one may have said it otherwise
  HEADS        {function: (its old parameters, the new ones)}
  NUMBERS      #define lines the new C needs
A rule that finds nothing, or not as many times as it says, stops the pass.
"""
import re
from collections import Counter, defaultdict

from . import copies, pointers
from .board_calls import Rewriting, Rule, expression_of, statements_of
from .c_text import Expression, Statement
from .copies import bare, number_of, said
from .leftovers import Unit
from .loops import Effects, Facts, Types, called, macro, meet
from .open_ram import Field

FRAME = "next_frame"
ENTRY, ANY = "(what it finds)", "(any)"


class BoardError(SystemExit):
    def __init__(self, what):
        super().__init__(f"BOARD: {what}")


def expressions_of(atom):
    """What a step of a function works out (copies.Way)"""
    statement = atom.statement
    if statement is None:
        return []
    if statement.kind == "declare":
        return [value for _, _, value in statement.names if value is not None]
    if statement.kind == "for":
        return statement.expressions[atom.number:atom.number + 1]
    return statement.expressions


def without(unit, gone, functions):
    """The expressions of 'gone', statements by themselves, out of a function, and what only they read"""
    unit.tidy({id(statement) for statement in unit.statements() if statement.kind == "expression"
               and id(statement.expressions[0]) in gone})
    names = {one for statement in unit.statements() if statement.kind == "declare" for one, _, _ in statement.names}
    while True:
        read, idle = Counter(), set()
        for statement in unit.statements():
            for one in Effects.expressions(statement):
                target = one.parts[0] if one.kind == "assign" and one.value == "=" else None
                read.update(node.value for node in one.walk() if node.kind == "name" and node is not target)
        for statement in unit.statements():
            one = statement.expressions[0] if statement.kind == "expression" else None
            if one is not None and one.kind == "assign" and one.parts[0].kind == "name" and one.parts[0].value in names \
                    and not read[one.parts[0].value] and not any(does(node, functions) for node in one.parts[1].walk()):
                idle.add(id(statement))
        if not idle:
            return
        unit.tidy(idle)


def does(node, functions):
    """True if working out this part of an expression may do something"""
    return Effects.target(node) is not None or node.kind == "call" and (
        called(node) is None or called(node) in functions or not called(node).isupper())


# ---- a variable only the state keeps ----

class Kept:
    """What the program does with one variable of the state, step by step: ("read"), ("write", the assignment) and
    ("call", a function), each with whether it is always done"""

    def __init__(self, units, facts, rules, handlers):
        self.units, self.facts = units, facts
        self.name, self.start = rules["variable"], rules["start"]
        self.handlers = [name for name in handlers if name in units]
        self.first = [name for name in self.handlers if any(self.names(units[name], FRAME))]
        if len(self.first) != 1:
            raise BoardError(f"the frames are waited for in {self.first}")
        self.each_frame = [name for name in self.handlers if name not in self.first]
        self.apart, self.never = rules.get("apart", {}), rules.get("never", {})
        self.count = Counter()
        self.ways, self.events, self.callers = {}, {}, defaultdict(set)
        self.cases = {}
        self.used = set()
        for name in units:
            self.look(name)
        for kind in ("apart", "never"):
            left = set(rules.get(kind, {})) - self.used
            if kind == "never" and left:
                raise BoardError(f"never: no call is as this rule says: {sorted(left)}")

    @staticmethod
    def names(unit, function):
        return [node for statement in unit.statements() for one in statement.expressions for node in one.walk()
                if called(node) == function]

    def look(self, name):
        way = self.ways[name] = copies.Way(self.units[name].function, {})
        self.here = name
        self.saves = self.kept_in(self.units[name]) if self.name in "".join(copies.lines_of(
            self.units[name].function.body, 1)) else set()
        self.events[name] = [[event for one in expressions_of(atom) for event in self.of(one, True)] for atom in way.atoms]
        for statement in self.units[name].statements():
            if statement.kind == "for" and statement.other and any(
                    True for one in statement.other[0].expressions for _ in self.of(one, True)):
                raise BoardError(f"{name}: a for starts with what the pass does not follow")
        for events in self.events[name]:
            for kind, what, _ in events:
                if kind == "call":
                    self.callers[what].add(name)

    def kept_in(self, unit):
        """The variables of a function that only keep what was there, to put it back"""
        found, others = set(), set()
        for statement in unit.statements():
            for one in Effects.expressions(statement):
                if one.kind == "assign" and one.value == "=" and one.parts[0].kind == "name" and said(one.parts[1]) == self.name:
                    found.add(one.parts[0].value)
                elif not (one.kind == "assign" and said(one.parts[0]) == self.name and one.parts[1].kind == "name"):
                    others |= {node.value for node in one.walk() if node.kind == "name"}
        return found - others

    def of(self, node, always):
        """What an expression does, in its order"""
        if node.kind == "assign" and node.parts[0].kind == "name" and node.parts[0].value in self.saves:
            yield "save", node.parts[0].value, always
        elif node.kind == "assign" and said(node.parts[0]) == self.name:
            yield from self.of(node.parts[1], always)
            if node.value != "=":
                raise BoardError(f"{said(node)}: a step of what is only kept")
            yield "write", node, always
        elif node.kind == "binary" and node.value in ("&&", "||") or node.kind == "ternary":
            yield from self.of(node.parts[0], always)
            for part in node.parts[1:]:
                yield from self.of(part, False)
        elif node.kind == "member" and said(node) == self.name:
            yield "read", node, always
        else:
            if node.kind == "unary" and node.value == "&" and said(node.parts[0]) == self.name:
                raise BoardError(f"{said(node)}: the address of what is only kept")
            for part in node.parts:
                yield from self.of(part, always)
            if node.kind == "call" and (called(node) in self.units or called(node) == FRAME):
                if self.here in self.never.get(called(node), ("",))[0]:
                    self.used.add(called(node))
                else:
                    yield "call", called(node), always

    def started(self, name):
        """The steps of the function that waits for the frames that may come once they run"""
        way = self.ways[name]
        pending = [atom for atom in way.atoms if any(called(node) == self.start for one in expressions_of(atom)
                                                     for node in one.walk())]
        if not pending:
            raise BoardError(f"{self.start}: {name} does not call it")
        found = set()
        while pending:
            for after in pending.pop().after:
                if after.index not in found:
                    found.add(after.index)
                    pending.append(after)
        return found

    def run_at(self, name, index, what):
        """The functions a call runs: a frame, those of each frame, once they are let run"""
        if what != FRAME:
            return (what,)
        if name not in self.first:
            raise BoardError(f"{name} waits for a frame")
        return tuple(self.each_frame) if index in self.frames else ()

    # -- what is found and put back --

    def put_back(self, name):
        """True if the function leaves the variable as it found it, whatever it does with it between, and nothing it calls
        looks at it there"""
        way, unit = self.ways[name], self.units[name]
        if any(kind == "call" and self.may_write(what) for events in self.events[name] for kind, what, _ in events):
            return False
        saves = {}
        for atom in way.atoms:
            for one in expressions_of(atom):
                if one.kind == "assign" and one.value == "=" and said(one.parts[1]) == self.name:
                    saves[said(one.parts[0])] = bare(one.parts[0])
        if not saves:
            return False
        types = Types(self.facts, unit.function)
        places = {save: types.place(node) for save, node in saves.items()}
        local = {save for save, node in saves.items() if node.kind == "name"}
        # the state: (the variable's value, each save's): ENTRY or ANY
        order = sorted(saves)
        states = {way.entry.index: (ENTRY, *(ANY for _ in order))}
        pending = [way.entry]
        while pending:
            atom = pending.pop()
            now, *held = states[atom.index]
            for one in expressions_of(atom):
                for node in self.in_order(one):
                    target = Effects.target(node)
                    if target is not None:
                        what = said(target)
                        given = now if said(node.parts[-1]) == self.name else \
                            held[order.index(said(node.parts[-1]))] if said(node.parts[-1]) in saves else ANY
                        if what == self.name:
                            now = given
                            continue
                        place = types.place(target)
                        for number, save in enumerate(order):
                            if what == save:
                                held[number] = given
                            elif save not in local and bare(target).kind != "name" and (
                                    place is None or places[save] is None
                                    or place[0][0] not in self.apart and meet(place[0], places[save][0])):
                                held[number] = ANY
                    elif node.kind == "member" and said(node) == self.name:
                        if now != ENTRY and not self.is_save(node, one):
                            return False
                    elif node.kind == "call" and called(node) in self.units:
                        if now != ENTRY and self.reads[called(node)]:
                            return False
                        held = [value if save in local else ANY for save, value in zip(order, held)]
                    elif called(node) == FRAME:
                        return False
            for after in atom.after:
                old = states.get(after.index)
                new = (now, *held) if old is None else tuple(a if a == b else ANY for a, b in zip(old, (now, *held)))
                if new != old:
                    states[after.index] = new
                    pending.append(after)
            if atom in way.ends and now != ENTRY:
                return False
        return True

    def is_save(self, node, one):
        return one.kind == "assign" and one.parts[1] is node

    @staticmethod
    def in_order(node):
        """The parts of an expression, each after what it is made of"""
        for part in node.parts:
            yield from Kept.in_order(part)
        yield node

    def may_write(self, name):
        return name in self.writers or name == FRAME

    def reached(self):
        """The functions that write the variable, themselves or through what they call; those where a read may find what was
        there when they were called"""
        self.writers = {name for name, events in self.events.items() if any(kind == "write" for each in events
                                                                           for kind, _, _ in each)}
        pending = list(self.writers)
        while pending:
            for caller in self.callers[pending.pop()] - self.writers:
                self.writers.add(caller)
                pending.append(caller)
        self.frames = self.started(self.first[0])
        touching = {name for name, events in self.events.items() if any(kind != "call" for each in events
                                                                        for kind, _, _ in each)} | set(self.first)
        pending = list(touching)
        while pending:
            for caller in self.callers[pending.pop()] - touching:
                touching.add(caller)
                pending.append(caller)
        self.touching = sorted(touching)
        self.passes = {name: True for name in self.units}        # a way through it that writes nothing
        self.passes.update({name: False for name in self.touching})
        while any([self.look_through(name) for name in self.touching]):
            pass
        self.reads, self.by_case, self.cases = {name: False for name in self.units}, {}, {}
        while any([self.look_reads(name) for name in self.touching]):
            pass
        self.look_cases()
        self.reads = {name: False for name in self.units}
        while any([self.look_reads(name) for name in self.touching]):
            pass

    def look_through(self, name):
        if self.passes[name]:
            return False
        way = self.ways[name]
        seen, pending = {way.entry.index}, [way.entry]
        while pending:
            atom = pending.pop()
            if any(always and (kind == "write" or kind == "call" and what != FRAME and not self.passes[what])
                   for kind, what, always in self.events[name][atom.index]):
                continue
            if atom in way.ends:
                self.passes[name] = True
                return True
            for after in atom.after:
                if after.index not in seen:
                    seen.add(after.index)
                    pending.append(after)
        return False

    def look_reads(self, name):
        if self.reads[name] or self.name not in self.wanted(name, False)[self.ways[name].entry.index]:
            return False
        self.reads[name] = True
        return True

    def asked(self, name, index, position, what):
        """Whether a function looks at what it finds, called where it is; one that goes by a variable of the state, by what
        that was given just before"""
        if self.reads[what] and what in self.by_case:
            variable, looks = self.by_case[what]
            given = self.given_before(name, index, variable)
            if given in looks:
                return looks[given]
        return self.reads[what]

    def given_before(self, name, index, variable):
        """The name a variable of the state was given on the only way to a step, with no call between, or None"""
        if (name, index, variable) not in self.cases:
            way, before = self.ways[name], defaultdict(list)
            for atom in way.atoms:
                for after in atom.after:
                    before[after.index].append(atom)
            found, here = None, index
            while found is None and len(before[here]) == 1:
                atom = before[here][0]
                here = atom.index
                for one in expressions_of(atom):
                    if one.kind == "assign" and one.value == "=" and said(one.parts[0]) == variable:
                        found = said(bare(one.parts[1]))
                if any(kind == "call" for kind, _, _ in self.events[name][here]):
                    break
            self.cases[name, index, variable] = found
        return self.cases[name, index, variable]

    def look_cases(self):
        """{function that begins with a switch on a variable of the state, or only calls one: (the variable, {case: whether
        what it does then looks at what is there})}"""
        self.by_case = {}
        for name in self.touching:
            body = [one for one in self.units[name].function.body if one.kind != "declare"]
            at = next((number for number, one in enumerate(body) if one.kind == "switch"), None)
            if at is None or not said(body[at].expressions[0]).startswith("ram.") \
                    or any(one.kind != "expression" or self.events_in(one) for one in body[:at]):
                continue
            way, looks = self.ways[name], {}
            statement = body[at]
            labels, first = [], {}
            for inner in statement.body[0].body:
                if inner.kind == "case":
                    labels.append(said(inner.expressions[0]) if inner.expressions else None)
                else:
                    for label in labels:
                        first[label] = inner
                    labels = []
            wanted = self.wanted(name, False)
            for label, inner in first.items():
                inner = inner.body[0] if inner.kind == "block" and inner.body else inner
                atom = next((atom for atom in way.atoms if atom.statement is inner), None)
                looks[label] = atom is None or self.name in wanted[atom.index]
            self.by_case[name] = said(statement.expressions[0]), looks
        for name in self.touching:
            body = [one for one in self.units[name].function.body if one.kind != "declare"]
            if len(body) == 1 and body[0].kind in ("return", "expression") and body[0].expressions:
                what = called(bare(body[0].expressions[0]))
                if what in self.by_case and len(self.events_in(body[0])) == 1:
                    self.by_case[name] = self.by_case[what]

    def events_in(self, statement):
        return [event for one in statement.expressions for event in self.of(one, True)]

    def before(self, name, atom, wanted, told=None):
        """What something looks at before a step (the variable, the ones that keep it), by what it does after it"""
        for position, (kind, what, always) in reversed(list(enumerate(self.events[name][atom.index]))):
            if kind == "read":
                wanted = wanted | {self.name}
            elif kind == "save":
                if what in wanted:
                    wanted = wanted - ({what} if always else set()) | {self.name}
            elif kind == "write":
                here = self.name in wanted
                if told is not None:
                    told(what, here)
                if always:
                    wanted = wanted - {self.name}
                source = bare(what.parts[1])
                if here and source.kind == "name" and not source.value.isupper():
                    wanted = wanted | {source.value}
            else:
                after = self.name in wanted
                for one in reversed(self.run_at(name, atom.index, what)):
                    if told is not None:
                        told(one, after)
                    after = self.asked(name, atom.index, position, one) or after and (self.passes[one] or not always)
                if what == FRAME or after:
                    wanted = wanted | {self.name}
                else:
                    wanted = wanted - {self.name}
        return wanted

    def wanted(self, name, at_end):
        """[what something looks at from before each step on]"""
        way = self.ways[name]
        nothing, ending = frozenset(), frozenset((self.name,)) if at_end else frozenset()
        found, again = [nothing] * len(way.atoms), True
        while again:
            again = False
            for atom in reversed(way.atoms):
                now = frozenset(self.before(name, atom, self.after_step(atom, found, way, ending)))
                if not now <= found[atom.index]:
                    found[atom.index] = found[atom.index] | now
                    again = True
        return found

    @staticmethod
    def after_step(atom, found, way, ending):
        return frozenset().union(ending if atom in way.ends else (), *(found[one.index] for one in atom.after))

    # -- what is there --

    def values(self):
        """{assignment: the values that may be there before it}, and {(function, called): those a call finds}"""
        self.leaves, self.states = {name: frozenset() for name in self.units}, {}
        changed = True
        while changed:
            changed = False
            for name in self.touching:
                now = self.through(name)
                if now != self.leaves[name]:
                    self.leaves[name] = now
                    changed = True
        for name in self.units:
            if name not in self.touching:
                self.leaves[name] = frozenset((ENTRY,))
        found, sites = {}, defaultdict(set)
        for name in self.touching:
            self.through(name, found, sites)
        finds = {name: set() for name in self.units}
        finds[self.first[0]].add(ANY)
        changed = True
        while changed:
            changed = False
            for (caller, one), values in sites.items():
                more = {value for value in values if value != ENTRY} | (finds[caller] if ENTRY in values else set())
                if not more <= finds[one]:
                    finds[one] |= more
                    changed = True
        self.finds = finds
        return {key: {value for value in values if value != ENTRY} | (finds[name] if ENTRY in values else set())
                for key, (name, values) in found.items()}

    def through(self, name, found=None, sites=None):
        """The values a function leaves, ENTRY what it finds"""
        way = self.ways[name]
        states, pending, ends = {way.entry.index: frozenset((ENTRY,))}, [way.entry], frozenset()
        while pending:
            atom = pending.pop()
            now = states[atom.index]
            for kind, what, always in self.events[name][atom.index]:
                if kind == "write":
                    new = self.value(what)
                elif kind == "call":
                    new = now
                    for one in self.run_at(name, atom.index, what):
                        new = self.after(one, new)
                    if what == FRAME:
                        new = new | now
                else:
                    continue
                now = new if always else now | new
            if atom in way.ends:
                ends |= now
            self.states[name] = states
            for after in atom.after:
                old = states.get(after.index)
                if old is None or not now <= old:
                    states[after.index] = now | (old or frozenset())
                    pending.append(after)
        if found is not None:
            for atom in way.atoms:
                now = states.get(atom.index)
                if now is None:
                    continue
                for kind, what, always in self.events[name][atom.index]:
                    if kind == "write":
                        found[id(what)] = name, now
                        new = self.value(what)
                    elif kind == "call":
                        new = now
                        for one in self.run_at(name, atom.index, what):
                            sites[name, one] |= new
                            new = self.after(one, new)
                        if what == FRAME:
                            new = new | now
                    else:
                        continue
                    now = new if always else now | new
        return ends

    def after(self, name, now):
        left = self.leaves[name]
        return left - {ENTRY} | now if ENTRY in left else left

    @staticmethod
    def value(assignment):
        value = bare(assignment.parts[1])
        return frozenset((said(value) if value.kind == "number" or value.kind == "name" and value.value.isupper() else ANY,))

    # -- the changes --

    def take_out(self, name, gone):
        """The assignments of 'gone' out of a function, and what only they read"""
        without(self.units[name], gone, self.units)
        self.cases = {}
        self.look(name)

    def writes(self):
        return [(name, what) for name, events in self.events.items() for each in events for kind, what, _ in each
                if kind == "write"]

    def run(self):
        before = len(self.writes())
        changed = True
        while changed:
            changed = False
            self.reached()
            for name in sorted(self.touching):
                gone = {id(what) for each in self.events[name] for kind, what, _ in each if kind == "write"}
                if gone and self.put_back(name):
                    self.take_out(name, gone)
                    self.count["found and put back"] += len(gone)
                    changed = True
            if changed:
                continue
            there = self.values()
            gone = defaultdict(set)
            for name, what in self.writes():
                if there.get(id(what)) == set(self.value(what)) and ANY not in there[id(what)]:
                    gone[name].add(id(what))
            self.count["there already"] += sum(len(one) for one in gone.values())
            if not gone:
                gone = self.unread()
                self.count["that nothing looked at"] += sum(len(one) for one in gone.values())
            for name, each in gone.items():
                self.take_out(name, each)
            changed = bool(gone) or self.known_by_callers() or self.once_inside()
        self.count["before"], self.count["left"] = before, len(self.writes())

    def known_by_callers(self):
        """An assignment that does nothing wherever its function is called: the value is there already, or nothing looks at
        it after"""
        done = False
        for name, what in self.writes():
            value = self.value(what)
            here, now = next((atom, now) for atom, now in self.at_writes(name) if atom[1] is what)
            if value == {ANY} or now != {ENTRY} or self.looked_at_in(name, here[0], what) \
                    or not self.fine(name, value, set()):
                continue
            self.take_out(name, {id(what)})
            self.count["there already, or not looked at, wherever it is called"] += 1
            done = True
            self.reached()
            self.values()
            self.unread()
        return done

    def at_writes(self, name):
        """((step, assignment), the values there before it, ENTRY what the function finds)"""
        found = {}
        self.through(name, found, defaultdict(set))
        return [((atom, what), set(found[id(what)][1])) for atom in self.ways[name].atoms
                for kind, what, _ in self.events[name][atom.index] if kind == "write" and id(what) in found]

    def looked_at_in(self, name, atom, what):
        """True if something in the function itself looks at what the assignment leaves"""
        found = self.wanted(name, False)
        looks = {}
        self.before(name, atom, self.after_step(atom, found, self.ways[name], frozenset()),
                    lambda one, wanted: looks.__setitem__(id(one) if not isinstance(one, str) else one, wanted))
        return looks[id(what)]

    def fine(self, name, value, seen):
        """True if at every call of a function the value is there before it, or nothing looks at what it leaves"""
        if name in seen:
            return True
        seen.add(name)
        if name in self.handlers or not self.callers[name]:
            return False
        for caller in self.callers[name]:
            way, at_end = self.ways[caller], self.at_end[caller]
            found = self.wanted(caller, at_end)
            ending = frozenset((self.name,)) if at_end else frozenset()
            for atom in way.atoms:
                if not any(kind == "call" and name in self.run_at(caller, atom.index, what)
                           for kind, what, _ in self.events[caller][atom.index]):
                    continue
                if len(self.events[caller][atom.index]) != 1:
                    return False
                if self.name not in self.after_step(atom, found, way, ending):
                    continue
                now = self.states[caller].get(atom.index, frozenset())
                if now - {ENTRY} <= value and (ENTRY not in now or self.fine(caller, value, seen)):
                    continue
                return False
        return True

    def once_inside(self):
        """What several callers of a function leave there for it, all the same, once in the function itself"""
        for name in self.touching:
            finds = self.finds[name]
            if len(finds) != 1 or finds == {ANY} or not self.reads[name] or name in self.handlers:
                continue
            those = [caller for caller in self.callers[name] if any(
                kind == "write" and self.value(what) == finds for each in self.events[caller] for kind, what, _ in each)]
            if len(those) < 2:
                continue
            unit, body = self.units[name], self.units[name].function.body
            first = Statement("expression", 0)
            left, right = self.name.split(".")
            first.expressions = [Expression("assign", "=", [
                Expression("member", "." + right, [Expression("name", left, [], 0, 0)], 0, 0),
                Expression("name", next(iter(finds)), [], 0, 0)], 0, 0)]
            place = next((number for number, one in enumerate(body) if one.kind != "declare"), len(body))
            body.insert(place, first)
            self.look(name)
            self.reached()
            gone = self.unread()
            many = sum(len(one) for one in gone.values())
            if many > 1:
                unit.changed = True
                for one, each in gone.items():
                    self.take_out(one, each)
                self.count["said once in what they call"] += many - 1
                return True
            body.pop(place)
            self.look(name)
            self.reached()
            self.values()
        return False

    def unread(self):
        """{function: the assignments whose value nothing looks at}"""
        at_end = {name: False for name in self.units}
        changed = True
        while changed:
            changed, self.lookers = False, {}

            def told(what, wanted):
                nonlocal changed
                if isinstance(what, str):
                    if wanted and not at_end[what]:
                        at_end[what] = changed = True
                else:
                    self.lookers[id(what)] = self.lookers.get(id(what), False) or wanted
            for name in self.touching:
                way, ending = self.ways[name], frozenset((self.name,)) if at_end[name] else frozenset()
                found = self.wanted(name, at_end[name])
                for atom in way.atoms:
                    self.before(name, atom, self.after_step(atom, found, way, ending), told)
        self.at_end, gone = at_end, defaultdict(set)
        for name, what in self.writes():
            if not self.lookers.get(id(what), False):
                gone[name].add(id(what))
        return gone


# ---- the pass ----


# ---- the screen ----

def become(node, new):
    """'node' of a tree, another expression from now on"""
    node.kind, node.value, node.parts = new.kind, new.value, new.parts


def name_of(node):
    node = bare(node)
    return node.value if node.kind == "name" else None


def split(node, number=number_of):
    """(the C of an expression, a number added to it)"""
    node, more = bare(node), 0
    while node.kind == "binary" and node.value in ("+", "-") and number(node.parts[1]) is not None:
        more += number(node.parts[1]) if node.value == "+" else -number(node.parts[1])
        node = bare(node.parts[0])
    return said(node), more


class Screen:
    """What one function draws, said of the cells of the screen: a tile and its colour, written one after the other, are a
    cell drawn; one with nothing in it is a cell erased; a loop over the cells of a row is one run of them, and one over
    the rows counts them"""

    def __init__(self, unit, facts, rules, count):
        self.unit, self.rules, self.count = unit, rules, count
        self.types, self.effects = Types(facts, unit.function), Effects({}, facts, {})
        self.halves = {}                # function that writes half of a cell -> (which half, how many cells)
        for cells, (tile, colour) in rules["HALVES"].items():
            self.halves[tile], self.halves[colour] = ("tile", cells), ("colour", cells)
        self.named = {name: number for number, name in rules["NUMBERS"].items()}

    # -- reading --

    @staticmethod
    def call(statement):
        """The call a statement is, or None"""
        node = bare(statement.expressions[0]) if statement.kind == "expression" else None
        return node if node is not None and node.kind == "call" and called(node) else None

    def number(self, node):
        """The number an expression always is, or None: the screen's places and its named numbers too"""
        node = bare(node)
        if node.kind == "name":
            return self.named.get(node.value)
        if number_of(node) is not None:
            return number_of(node)
        if node.kind == "call" and called(node) in self.rules["LAYERS"]:
            column, row = (self.number(part) for part in node.parts[1:])
            return None if None in (column, row) else self.rules["LAYERS"][called(node)] + row * self.columns + column
        if node.kind == "call" and called(node) in self.rules["PLACES"]:
            at = self.number(node.parts[1])
            return None if at is None else at * self.rules["PLACES"][called(node)]
        if node.kind == "binary":
            left, right = (self.number(part) for part in node.parts)
            if left is not None and right is not None and (node.value != "/" or right):
                return {"+": left + right, "-": left - right, "*": left * right,
                        "/": left // right if right else None}.get(node.value)
        return None

    @property
    def columns(self):
        return self.rules["COLUMNS"]

    def written(self, number):
        """A count of cells, by its name if it has one"""
        name = self.rules["NUMBERS"].get(number)
        return Expression("name", name, [], 0, 0) if name else Expression("number", f"{number}u", [], 0, 0)

    # -- a tile and its colour --

    def cells(self, statements):
        """Each half of a cell, with the other one of the same cell further on where nothing between them minds"""
        at = 0
        while at < len(statements):
            one = self.call(statements[at])
            half = self.halves.get(called(one)) if one is not None else None
            other = self.other_half(statements, at, one, half) if half else None
            if other is None:
                at += 1
                continue
            two = self.call(statements[other])
            tile, colour = (one, two) if half[0] == "tile" else (two, one)
            new = self.drawn(one.parts[1], tile.parts[2], colour.parts[2], half[1])
            if new is None:
                at += 1
                continue
            statements[other].expressions = [new]
            del statements[at]
            self.count["cells"] += 1

    def drawn(self, place, tile, colour, cells):
        if cells == 1:
            return self.cell(place, tile, colour, None)
        values = [number_of(tile), number_of(colour)]
        if None in values or any(value & 0xFF != value >> 8 for value in values):
            return None                  # (two tiles, each its own)
        parts = [Expression("number", f"0x{value & 0xFF:X}u" if value & 0xFF > 9 else f"{value & 0xFF}u", [], 0, 0)
                 for value in values]
        return self.cell(place, *parts, self.written(cells))

    def cell(self, place, tile, colour, cells):
        """The call that draws a cell, or 'cells' of them"""
        rules = self.rules
        if number_of(tile) == rules["BLANK"][0] and number_of(colour) == 0:
            name, given = rules["ERASE"][cells is not None], [place]
        else:
            name, given = rules["DRAW"][cells is not None], [place, tile, colour]
        return Expression("call", None, [Expression("name", name, [], 0, 0), *given] + ([cells] if cells else []), 0, 0)

    def other_half(self, statements, at, one, half):
        names, places = set(), set()
        for part in one.parts[1:]:
            read, known = self.effects.read(part, self.types)
            places |= read
            names |= known
        for number in range(at + 1, len(statements)):
            two = self.call(statements[number])
            other = self.halves.get(called(two)) if two is not None else None
            if other and other[1] == half[1] and other[0] != half[0] and said(two.parts[1]) == said(one.parts[1]):
                return number
            if not self.apart(statements[number], one, names, places):
                return None
        return None

    def cells_of(self, call):
        """How many cells a call writes, or None"""
        name = called(call)
        if name in self.halves:
            return self.halves[name][1]
        if name in (self.rules["DRAW"][0], self.rules["ERASE"][0]):
            return 1
        return self.number(call.parts[-1]) if name in (self.rules["DRAW"][1], self.rules["ERASE"][1]) else None

    def apart(self, statement, one, names, places):
        """True if 'one', which draws half a cell and reads 'names' and 'places', can be done after a statement"""
        if statement.kind not in ("expression", "if"):
            return False
        if statement.kind == "if" and not all(self.apart(inner, one, names, places) for part in (statement.body, statement.other)
                                              for each in part for inner in (each.body if each.kind == "block" else [each])):
            return False
        call = self.call(statement)
        cells = self.cells_of(call) if call is not None else None
        if cells is not None:
            mine, other = split(one.parts[1], self.number), split(call.parts[1], self.number)
            return mine[0] == other[0] and (mine[1] + self.cells_of(one) <= other[1] or other[1] + cells <= mine[1])
        for node in statement.expressions[0].walk():
            target = Effects.target(node)
            if target is not None:
                target = bare(target)
                if target.kind == "name":
                    if target.value in names:
                        return False
                else:
                    place = self.types.place(target)
                    if place is None or any(meet(place[0], each) for each in places):
                        return False
            elif node.kind == "call" and not macro(called(node) or "x"):
                return False
        return True

    # -- the cells of a row --

    def steps(self, name):
        return self.rules["RUNS"].get(name)

    def run_of(self, body):
        """(the place's variable, how many cells or colours a turn, the calls) of a loop's body that draws and steps on"""
        if len(body) != 2:
            return None
        call = self.call(body[0])
        rule = self.steps(called(call)) if call is not None else None
        place = name_of(call.parts[1]) if rule else None
        if place is None:
            return None
        step, whole, many = rule
        given, turns = call.parts[2:], 1
        if many:
            turns, given = self.number(given[-1]), given[:-1]
        if turns is None or self.step_of(body[1], place) != turns * step:
            return None
        if any(node.kind not in ("name", "number") or node.value == place for one in given for node in one.walk()):
            return None
        return place, turns, whole, given

    def step_of(self, statement, name):
        """How far a statement takes a variable on, or None"""
        node = bare(statement.expressions[0]) if statement.kind == "expression" else None
        if node is None or Effects.target(node) is None or name_of(Effects.target(node)) != name:
            return None
        if node.kind != "assign":
            return 1 if node.value == "++" else None
        if node.value == "+=":
            return self.number(node.parts[1])
        value = bare(node.parts[1])
        if node.value == "=" and value.kind == "binary" and value.value == "+" and name_of(value.parts[0]) == name:
            return self.number(value.parts[1])
        return None

    def counter_of(self, loop, body):
        """(the variable that counts a loop down to none, the statements of its body without its own step), or None"""
        test = bare(loop.expressions[0])
        if test.kind != "binary" or test.value != "!=" or number_of(test.parts[1]) != 0 or name_of(test.parts[0]) is None:
            return None
        name = name_of(test.parts[0])
        if name not in self.types.names:
            return None
        if loop.kind == "for":
            step = bare(loop.expressions[1])
        else:
            step = bare(body[-1].expressions[0]) if body and body[-1].kind == "expression" else None
            body = body[:-1]
        if step is None or step.kind not in ("postfix", "unary") or step.value != "--" or name_of(step.parts[0]) != name:
            return None
        return name, body

    def given_before(self, statements, at, name):
        """What a variable is given before the statement 'at' of a list, nothing in between touching it; or None"""
        for statement in reversed(statements[:at]):
            node = statement.expressions[0] if statement.kind == "expression" else None
            if node is not None and node.kind == "assign" and node.value == "=" and name_of(node.parts[0]) == name:
                return node.parts[1]
            if statement.kind not in ("expression", "for", "do", "while", "if") or any(
                    one.kind == "name" and one.value == name for inner in statement.walk()
                    for expression in inner.expressions + ([e for each in inner.other if inner.kind == "for"
                                                            for e in each.expressions])
                    for one in expression.walk()):
                return None
        return None

    def runs(self, statements):
        """Each loop that draws cell after cell: one call"""
        at = 0
        while at < len(statements):
            loop = statements[at]
            made = self.one_run(statements, at, loop) if loop.kind in ("for", "do") and loop.expressions else None
            if made is not None:
                statements[at:at + 1] = made
                self.count["runs"] += 1
            at += 1

    def one_run(self, statements, at, loop):
        body = loop.body[0].body if len(loop.body) == 1 and loop.body[0].kind == "block" else loop.body
        found = self.counter_of(loop, body)
        if found is not None:
            counter, body = found
            start = self.given_before(statements, at, counter) if loop.kind == "do" else self.first_of(loop, counter)
            times = self.number(start) if start is not None else None
            run = self.run_of(body) if times else None
            after = [f"{counter} = 0u;"]
        else:
            # (up to a place)
            test, run = bare(loop.expressions[0]), self.run_of(body) if loop.kind == "do" else None
            if run is None or test.kind != "binary" or test.value != "!=" or name_of(test.parts[0]) != run[0]:
                return None
            start, end = self.given_before(statements, at, run[0]), self.number(test.parts[1])
            start = self.number(start) if start is not None else None
            step = run[1] * next(rule[0] for rule in self.rules["RUNS"].values() if rule[1] == run[2])
            if start is None or end is None or end <= start or (end - start) % step:
                return None
            times, after = (end - start) // step, []
        if run is None:
            return None
        place, turns, whole, given = run
        end = said(test.parts[1]) if found is None else None
        cells = times * turns
        call = Expression("call", None, [Expression("name", whole, [], 0, 0), Expression("name", place, [], 0, 0), *given,
                                         self.written(cells)], 0, 0)
        first = Statement("expression", 0)
        first.expressions = [call]
        step = cells * next(rule[0] for rule in self.rules["RUNS"].values() if rule[1] == whole)
        return [first] + statements_of(" ".join([f"{place} = {end};" if end else f"{place} = {place} + {step}u;"] + after))

    @staticmethod
    def first_of(loop, name):
        """What a for gives its counter first, or None"""
        node = loop.other[0].expressions[0] if loop.other and loop.other[0].kind == "expression" else None
        return node.parts[1] if node is not None and node.kind == "assign" and node.value == "=" \
            and name_of(node.parts[0]) == name else None

    # -- the variables the runs leave with little to do --

    def swept(self):
        """What is given and never read, gone; a place read once, said where it is read"""
        unit, done = self.unit, True
        while done:
            done, look = False, unit.look()
            holders = {id(statement): body for body in self.bodies() for statement in body}
            for number, (atom, place) in enumerate(look.reached.definitions):
                statement = atom.statement
                if statement is None or statement.kind != "expression" or atom.index not in look.reached.live:
                    continue
                node, uses = statement.expressions[0], look.reached.uses.get(number, [])
                name = atom.events[place][1]
                own = [one for one in uses if one[0] is atom]
                if Effects.target(node) is None or name_of(Effects.target(node)) != name \
                        or any(does(part, ()) for part in node.parts[1:] for part in part.walk()):
                    continue
                if len(uses) == len(own):
                    gone = statement
                elif node.kind == "assign" and node.value == "=" and len(uses) == 1 and self.stands(
                        look, holders, statement, node.parts[1], *uses[0]):
                    event = uses[0][0].events[uses[0][1]]
                    become(event[2].node, node.parts[1])
                    gone = statement
                else:
                    continue
                unit.tidy({id(gone)})
                done = True
                break

    def stands(self, look, holders, statement, value, atom, place):
        """True if a value can be said where the variable it is given to is read"""
        event = atom.events[place]
        if event[0] != "use" or look.reached.reaching[atom.index, place] != 1:
            return False
        if self.number(value) is not None:
            return True
        # (another variable of the function, that nothing changes on the way, in the same list)
        other = name_of(value)
        body = holders[id(statement)]
        if other is None or other not in look.variables or not any(one is atom.statement for one in body):
            return False
        first, last = (next(at for at, one in enumerate(body) if one is each) for each in (statement, atom.statement))
        return first < last and not any(
            Effects.target(node) is not None and name_of(Effects.target(node)) == other for one in body[first + 1:last]
            for inner in one.walk() for expression in inner.expressions for node in expression.walk())

    def bodies(self):
        """Every list of statements that follow one another"""
        def visit(statements):
            yield statements
            for statement in statements:
                if statement.body:
                    yield from visit(statement.body)
                if statement.other and statement.kind != "for":
                    yield from visit(statement.other)
        yield from visit(self.unit.function.body)

    # -- the rows --

    def rows(self, statements):
        """A loop that takes a place a row down each time: the rows counted, and the place by its column and its row"""
        for at, loop in enumerate(statements):
            if loop.kind != "for" or len(loop.expressions) != 2:
                continue
            body = loop.body[0].body if len(loop.body) == 1 and loop.body[0].kind == "block" else loop.body
            found = self.counter_of(loop, body)
            if found is None or len(body) < 2:
                continue
            counter, last = found[0], bare(body[-1].expressions[0]) if body[-1].kind == "expression" else None
            place = name_of(Effects.target(last)) if last is not None and Effects.target(last) is not None else None
            start = self.given_before(statements, at, place) if place in self.types.names else None
            times = self.number(self.first_of(loop, counter)) if self.first_of(loop, counter) is not None else None
            if start is None or not times or bare(start).kind != "call" or called(bare(start)) not in self.rules["LAYERS"] \
                    or self.step_of(body[-1], place) != self.columns:
                continue
            look = self.unit.look()
            inside = {id(inner) for one in body for inner in one.walk()} | {id(loop)}
            changed = [node for one in body[:-1] for inner in one.walk() for expression in inner.expressions
                       for node in expression.walk() if Effects.target(node) is not None
                       and name_of(Effects.target(node)) in (place, counter)]
            reads = [node for one in body[:-1] for inner in one.walk() for expression in inner.expressions
                     for node in expression.walk() if node.kind == "name" and node.value == counter]
            outside = [use for number, (atom, event) in enumerate(look.reached.definitions)
                       if atom.events[event][1] in (place, counter) and id(atom.statement) in inside
                       for use in look.reached.uses.get(number, ()) if id(use[0].statement) not in inside]
            layer, column, row = (called(bare(start)), *(self.number(part) for part in bare(start).parts[1:]))
            if changed or reads or outside or None in (column, row) or self.rules["ROW"] in self.types.names \
                    and self.rules["ROW"] not in self.made:
                continue
            for one in body[:-1]:
                for inner in one.walk():
                    for expression in inner.expressions:
                        self.by_row(expression, place, layer, column, row)
            new = statements_of(f"for ({self.rules['ROW']} = 0u; {self.rules['ROW']} < {said(self.written_rows(times))}; "
                                f"{self.rules['ROW']}++) ;")[0]
            loop.other, loop.expressions = new.other, new.expressions
            loop.body = body[:-1] if len(body) == 2 and body[0].kind == "expression" else [copies.block_of(body[:-1])]
            self.made.add(self.rules["ROW"])
            self.count["rows"] += 1

    def written_rows(self, number):
        return Expression("name", self.rules["ROWS"][1], [], 0, 0) if number == self.rules["ROWS"][0] else \
            Expression("number", f"{number}u", [], 0, 0)

    def by_row(self, node, place, layer, column, row):
        """The place, and one so many cells to its right, by its column and its row"""
        def visit(node):
            base, more = split(node)
            if base == place and node.kind in ("name", "binary") and 0 <= column + more < self.columns:
                counted = self.rules["ROW"] if not row else f"{self.rules['ROW']} + {row}"
                become(node, expression_of(f"{layer}({column + more}, {counted})"))
                return
            for part in node.parts:
                visit(part)
        visit(node)

    # -- one expression at a time --

    def plainer(self):
        """What the screen does by itself, not done before; a row by its name"""
        masks, blank = self.rules["MASKS"], self.rules["BLANK"]
        tiles = self.rules["TILES"]
        for statement in self.unit.statements():
            for expression in Effects.expressions(statement):
                for node in expression.walk():
                    name = called(node) if node.kind == "call" else None
                    for number, mask in masks.get(name, {}).items():
                        given = bare(node.parts[number + 1])
                        if given.kind == "binary" and given.value == "&" and number_of(given.parts[1]) is not None \
                                and number_of(given.parts[1]) & mask == mask:
                            node.parts[number + 1] = bare(given.parts[0])
                            self.count["masks"] += 1
                    if name in tiles and number_of(node.parts[tiles[name] + 1]) == blank[0]:
                        node.parts[tiles[name] + 1] = Expression("name", blank[1], [], 0, 0)
                        self.count["blanks"] += 1
                    if node.kind == "assign" and node.value == "+=" and bare(node.parts[1]).kind == "cast":
                        # (the rest of a row, after a picture's columns: the original adds a byte with its sign)
                        inner = bare(bare(node.parts[1]).parts[0])
                        if bare(node.parts[1]).value == "int8_t" and inner.kind == "binary" and inner.value == "-" \
                                and number_of(inner.parts[0]) == self.columns and said(inner.parts[1]) in self.rules["WIDTHS"]:
                            node.parts[1] = Expression("binary", "-", [
                                Expression("name", self.rules["NUMBERS_OF_A_ROW"], [], 0, 0), inner.parts[1]], 0, 0)
                            self.count["widths"] += 1

    def blanks(self):
        """The variables that are only ever drawn, and what is given to them where there is nothing to draw"""
        tiles, blank = self.rules["TILES"], self.rules["BLANK"]
        drawn, read, given = Counter(), Counter(), {}
        for statement in self.unit.statements():
            for expression in Effects.expressions(statement):
                for node in expression.walk():
                    if node.kind == "call" and called(node) in tiles:
                        drawn[name_of(node.parts[tiles[called(node)] + 1])] += 1
                    if node.kind == "binary" and node.value in ("==", "!=") and number_of(node.parts[1]) == 0:
                        read[name_of(node.parts[0])] -= 1
                    if node.kind == "assign" and node.value == "=" and name_of(node.parts[0]) in self.types.names:
                        read[name_of(node.parts[0])] -= 1
                        given.setdefault(name_of(node.parts[0]), []).append(node)
                    if node.kind == "name":
                        read[node.value] += 1
        for name, some in given.items():
            if drawn[name] and drawn[name] == read[name]:
                for node in some:
                    if number_of(node.parts[1]) == blank[0]:
                        node.parts[1] = Expression("name", blank[1], [], 0, 0)
                        self.count["blanks"] += 1

    def run(self):
        text = self.unit.text()
        if not self.rules["ASKS"].search(text):
            return
        self.made = set()
        for body in list(self.bodies()):
            self.cells(body)
        before = -1
        while before != self.count["runs"]:
            before = self.count["runs"]
            for body in list(self.bodies()):
                self.runs(body)
            for statement in self.unit.statements():
                if statement.kind != "for" and len(statement.body) > 1 and statement.kind not in ("block", "switch"):
                    statement.body = [copies.block_of(statement.body)]
                elif statement.kind == "for" and len(statement.body) > 1:
                    statement.body = [copies.block_of(statement.body)]
                if statement.kind == "if" and len(statement.other) > 1:
                    statement.other = [copies.block_of(statement.other)]
            if before != self.count["runs"]:
                self.swept()
        for body in list(self.bodies()):
            self.rows(body)
        if self.made:
            Rewriting(self.unit.function).declare(statements_of(f"uint8_t {self.rules['ROW']} = 0;")[0])
        self.plainer()
        self.blanks()
        if self.unit.text() != text:
            self.swept()
            self.unit.tidy()


# ---- stretches of the memory ----

class Memory:
    """What the original did with a stretch of its memory, said of what is there: a whole record, the variables that are
    cleared together (a field of the memory's structure has them all), a record's fields from one to another; two bytes
    written as one word, each by its name"""
    FILLS = {"fill_bytes": 1, "fill_words": 2}

    def __init__(self, units, facts, rules, count):
        self.units, self.facts, self.rules, self.count = units, facts, rules, count
        self.whole = {(address, size): name for name, (address, size, _, many) in facts.ram.items() if many}

    def bytes_of(self, struct):
        return pointers.STRUCTS.get(struct.replace("const ", "").replace("struct ", ""))

    def fields(self, struct, families):
        """{(first byte, bytes) of the record as the game has it: the field there}, a family's own before the others'"""
        size, found = self.bytes_of(struct), {}

        def take(fields, path, at):
            for name, (start, long, kind, inner) in fields.items():
                if inner:
                    if name in families:
                        take(inner, path + name + ".", at + start)
                elif not name.startswith("pad_"):
                    key = size - at - start - long, long
                    if key not in found or path:
                        found[key] = path + name
        take(self.facts.structs[struct], "", 0)
        return found

    def record(self, node, types):
        """(the pointer, its structure, how far in) of a place in a record: ADDRESS(p) + n, or a link's number; or None"""
        node, more = bare(node), 0
        if node.kind == "binary" and node.value == "+" and number_of(node.parts[1]) is not None:
            node, more = bare(node.parts[0]), number_of(node.parts[1])
        if called(node) == "ADDRESS":
            pointer = bare(node.parts[1])
            type_ = types.type(pointer)
        else:
            struct = self.rules.get("LINKS", {}).get(bare(node).value.lstrip("->.")) if node.kind == "member" else None
            if struct is None:
                return None
            pointer = Expression("call", None, [Expression("name", struct.upper(), [], 0, 0), node], 0, 0)
            type_ = f"struct {struct}", 1
        if type_ is None or type_[1] != 1 or not self.bytes_of(type_[0]):
            return None
        return pointer, type_[0], more

    def variables(self, node):
        """The address of a place among the variables, or None"""
        node, more = bare(node), 0
        if node.kind == "binary" and node.value == "+" and number_of(node.parts[1]) is not None:
            node, more = bare(node.parts[0]), number_of(node.parts[1])
        if node.kind == "name" and node.value in self.rules["PLACES"]:
            return self.rules["PLACES"][node.value] + more
        inner = bare(node.parts[1]) if called(node) == "ADDRESS" else None
        if inner is None or inner.kind != "unary" or inner.value != "&" or not said(inner.parts[0]).startswith("ram."):
            return None
        known = self.facts.ram.get(said(inner.parts[0])[4:])
        return None if known is None else known[0] + more

    def run(self):
        for name, unit in self.units.items():
            changed = set()
            for statement in list(unit.statements()):
                node = bare(statement.expressions[0]) if statement.kind == "expression" else None
                if node is None:
                    continue
                new = None
                if node.kind == "call" and called(node) in ("fill_bytes", "fill_words", "copy_bytes"):
                    new = self.stretch(unit, node)
                elif node.kind == "assign" and node.value == "=" and called(bare(node.parts[0])) == "ACROSS16":
                    new = self.across(unit, bare(node.parts[0]), node.parts[1])
                if new is not None:
                    statement.expressions = [expression_of(new)] if isinstance(new, str) else [new]
                    changed.add(id(statement))
            if changed:
                self.counters(unit, changed)
                unit.tidy()

    def counters(self, unit, cleared):
        """What the original counted its own clearing with, given a number that nothing looks at before the 0 it ends in"""
        def visit(statements):
            for statement in statements:
                visit(statement.body)
                if statement.kind != "for":
                    visit(statement.other)
            for at, statement in enumerate(statements):
                variable = given(statement) if number_of(bare(value_of(statement))) is not None else None
                if variable is None or not variable.startswith("ram."):
                    continue
                past = False
                for after in statements[at + 1:]:
                    if given(after) == variable and past and not reads(value_of(after), variable):
                        gone.add(id(statement))
                    past = past or id(after) in cleared
                    if after.kind != "expression" or given(after) == variable or reads(after.expressions[0], variable) \
                            or id(after) not in cleared and any(one.kind == "call" and not macro(called(one) or "x")
                                                                for one in after.expressions[0].walk()):
                        break

        def given(statement):
            node = bare(statement.expressions[0]) if statement.kind == "expression" else None
            return said(node.parts[0]) if node is not None and node.kind == "assign" and node.value == "=" else None

        def value_of(statement):
            return statement.expressions[0].parts[1] if given(statement) else Expression("name", "none", [], 0, 0)

        def reads(node, variable):
            return any(one.kind == "member" and said(one) == variable for one in node.walk())
        gone = set()
        visit(unit.function.body)
        if gone:
            self.count["counters"] += len(gone)
            unit.tidy(gone)

    def stretch(self, unit, node):
        types = Types(self.facts, unit.function)
        name, given = called(node), node.parts[1:]
        long = number_of(given[2])
        if long is None:
            return None
        if name == "copy_bytes":
            one, other = self.record(given[0], types), self.record(given[1], types)
            if one is None or other is None or one[1:] != other[1:]:
                return None
            ends = self.ends(unit, one[1], one[2], long)
            if ends is None:
                return None
            self.count["fields"] += 1
            return f"COPY_FIELDS({said(one[0])}, {said(other[0])}, {', '.join(ends)})"
        long *= self.FILLS[name]
        if number_of(given[1]) != 0:
            return None
        address = self.variables(given[0])
        if address is not None:
            field = self.whole.get((address, long))
            if field is None:
                return None
            self.count["variables"] += 1
            return f"memset(ram.{field}, 0, sizeof(ram.{field}))"
        found = self.record(given[0], types)
        if found is None:
            return None
        pointer, struct, more = found
        if more == 0 and long == self.bytes_of(struct):
            self.count["records"] += 1
            return f"memset({said(pointer)}, 0, sizeof(*{said(pointer)}))"
        ends = self.ends(unit, struct, more, long)
        if ends is None:
            return None
        self.count["fields"] += 1
        return f"CLEAR_FIELDS({said(pointer)}, {', '.join(ends)})"

    def ends(self, unit, struct, first, long):
        """The first and the last field of a stretch of a record"""
        inside = self.facts.structs[struct]
        used = Counter(node.value[1:] for statement in unit.statements() for one in Effects.expressions(statement)
                       for node in one.walk() if node.kind == "member" and inside.get(node.value[1:], (0, 0, 0, None))[3])
        fields = self.fields(struct, {name for name, _ in used.most_common(1)})
        start = [name for (at, _), name in fields.items() if at == first]
        end = [name for (at, size), name in fields.items() if at + size == first + long]
        return (start[0], end[0]) if start and end else None

    def across(self, unit, target, value):
        """A word written over two fields that follow one another, "ACROSS16(p->one, 0) = 0u;" """
        types, field = Types(self.facts, unit.function), bare(target.parts[1])
        found, number = types.field(field) if field.kind == "member" else None, number_of(value)
        if found is None or number is None or number_of(target.parts[2]) != 0:
            return None
        (space, first, size), *_ = found
        if space == "ram":
            other = next((name for name, (address, long, _, many) in self.facts.ram.items()
                          if address == first and long == 2 and not many), None)
            self.count["words"] += other is not None
            return f"ram.{other} = {said(value)}" if other else None
        struct = space.replace("array ", "")
        at = self.bytes_of(struct) - first - size
        # (the byte after it, that no field of any kind has: nothing gives it but 0, and it is cleared with the record)
        if size != 1 or number or any(start <= at + 1 < start + long for start, long in self.fields(struct, self.kinds(struct))):
            return None
        self.count["words"] += 1
        return Expression("assign", "=", [field, value], 0, 0)

    def kinds(self, struct):
        return {name for name, (*_, inner) in self.facts.structs[struct].items() if inner}


def shifts(unit, count):
    """One shift after another, "(x << 3) << 8", as one; with a byte kept in between, "(uint8_t)(x >> 1) >> 2", as the bits
    it leaves, "(x >> 3) & 0x3Fu" """
    def visit(node):
        node.parts = [visit(part) for part in node.parts]
        if node.kind == "paren" and node.parts[0].kind == "paren":
            return node.parts[0]
        more = number_of(node.parts[1]) if node.kind == "binary" and node.value in ("<<", ">>") else None
        if more is None:
            return node
        inner = bare(node.parts[0])
        if inner.kind == "binary" and inner.value == node.value and number_of(inner.parts[1]) is not None \
                and more + number_of(inner.parts[1]) < 32:
            count["shifts"] += 1
            return Expression("binary", node.value, [inner.parts[0], Expression(
                "number", str(more + number_of(inner.parts[1])), [], 0, 0)], 0, 0)
        byte = bare(inner.parts[0]) if inner.kind == "cast" and inner.value == "uint8_t" else None
        if node.value == ">>" and byte is not None and byte.kind == "binary" and byte.value == ">>" \
                and number_of(byte.parts[1]) is not None and more + number_of(byte.parts[1]) <= 8:
            count["shifts"] += 1
            return Expression("paren", None, [Expression("binary", "&", [
                Expression("paren", None, [Expression("binary", ">>", [byte.parts[0], Expression(
                    "number", str(more + number_of(byte.parts[1])), [], 0, 0)], 0, 0)], 0, 0),
                Expression("number", f"0x{0xFF >> more:X}u", [], 0, 0)], 0, 0)], 0, 0)
        return node
    before = count["shifts"]
    for statement in unit.statements():
        if statement.kind not in ("declare", "case"):
            statement.expressions = [visit(one) for one in statement.expressions]
            if count["shifts"] > before:
                statement.expressions = [one.parts[0] if one.kind == "paren" else one for one in statement.expressions]
                for one in statement.expressions:
                    if one.kind == "assign" and one.parts[1].kind == "paren":
                        one.parts[1] = one.parts[1].parts[0]
    unit.changed = unit.changed or count["shifts"] > before


def declare(opened, variables):
    """The stretches of variables the game clears together, as fields of the memory's structure"""
    fields = opened.structure.fields
    for name, (address, kind, many) in variables.items():
        known = fields.get(name)
        bits, record = (8, kind[1]) if isinstance(kind, tuple) else (int(kind[1:]), None)
        if known is not None and (known.address, known.bits) != (address, bits):
            raise BoardError(f"{name}: a variable of another place or type")
        field = fields[name] = Field(address, name, bits, isinstance(kind, str) and kind[0] == "s", many, None)
        field.record = record
        field.size = (pointers.STRUCTS[record] if record else bits // 8) * (many or 1)
        if known is not None:
            field.families = known.families


# ---- the whole program ----

class Program:
    def __init__(self, texts, prototypes, parts, opened, rules, report=print):
        self.texts, self.prototypes, self.parts, self.rules, self.report = texts, list(prototypes), parts, rules, report
        declare(opened, rules.get("VARIABLES", {}))
        self.facts = Facts(prototypes, parts, opened)
        self.units, self.keys = {}, {}
        for key, text in texts.items():
            unit = Unit(text)
            self.units[unit.name], self.keys[key] = unit, unit.name

    def run(self):
        if "KEPT" in self.rules:
            kept = Kept(self.units, self.facts, self.rules["KEPT"], self.parts.handlers)
            kept.run()
            count = kept.count
            self.report(f"board:      {self.rules['KEPT']['variable']} written in {count.pop('before')} places, now "
                        f"{count.pop('left')}; gone: " + ", ".join(f"{many} {what}" for what, many in count.most_common()))
            self.kept = kept
        count = Counter()
        self.by_rule(count)
        if "MEMORY" in self.rules:
            Memory(self.units, self.facts, self.rules["MEMORY"], count).run()
        if "SCREEN" in self.rules:
            for unit in self.units.values():
                if self.rules["SCREEN"]["ASKS"].search(unit.text()):
                    Screen(unit, self.facts, self.rules["SCREEN"], count).run()
        for unit in self.units.values():
            shifts(unit, count)
        self.report("board:      " + ", ".join(f"{count[what]} {said_}" for what, said_ in (
            ("cells", "cells drawn at once"), ("runs", "loops over a row's cells one call"), ("rows", "loops counted by rows"),
            ("blanks", "blank tiles by name"), ("masks", "masks the screen has of its own"),
            ("widths", "rests of a row"), ("records", "whole records cleared"), ("variables", "stretches of variables cleared"),
            ("fields", "stretches of a record's fields"), ("words", "words written over two fields"),
            ("counters", "counts of a clearing"),
            ("shifts", "shifts of a shift"), ("rules", "places by the game's rules"))))
        done = {key: self.units[name].text() if self.units[name].changed else self.texts[key]
                for key, name in self.keys.items()}
        return done, self.prototypes

    def by_rule(self, count):
        """What no general step can tell (FUNCTIONS, HEADS, NUMBERS)"""
        problems = []
        for name, some in self.rules.get("FUNCTIONS", {}).items():
            if name not in self.units:
                problems.append(f"no function named {name}")
                continue
            unit = self.units[name]
            rewriting = Rewriting(unit.function)
            for old, *rest in some:
                rules = [Rule(one, *rest) for one in ((old,) if isinstance(old, str) else old)]
                times = sum(rewriting.apply(rule) for rule in rules)
                if times != (rules[0].times or 1):
                    problems.append(f"{name}: {times} times, not {rules[0].times or 1}, what its rule says: {old!r}")
                count["rules"] += times
            unit.tidy()
        for name, (old, new) in self.rules.get("HEADS", {}).items():
            self.units[name].set_head(old, new)
            self.units[name].function.params = Unit(self.units[name].text()).function.params
            hits = [at for at, line in enumerate(self.prototypes) if re.search(rf"\b{name}\(", line)]
            if len(hits) != 1 or self.prototypes[hits[0]].count(old) != 1:
                problems.append(f"{name}: its prototype is not as expected")
                continue
            self.prototypes[hits[0]] = self.prototypes[hits[0]].replace(old, new)
        if problems:
            raise BoardError("\n  ".join(["", *problems]))
        self.parts.numbers = [*self.parts.numbers, *self.rules.get("NUMBERS", ())]


def tidy(texts, prototypes, parts, opened, said):
    """The program's C and prototypes ({entry: text}), changed; see plainer.py"""
    return Program(texts, prototypes, parts, opened, said).run()
