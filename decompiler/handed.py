# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        handed.py
Description: what carried.py left in a global variable because a routine leaves it in a register for another, handed over
             as a parameter where the C shows who gives it to whom; and the variable gone
Version:     0.1.0
Created:     30-12-2026
Modified:    30-12-2026
Author:      Sebastian Toyos

A game's profile turns it on (HANDED: {the global variable: {"names": {function: name}}}). It is a step over the C the
decompiler has written, after leftovers.py's. The routines are followed in the order the C runs them, with what each
call can leave in the variable:

  - a routine that reads what was there when it was called takes it as a parameter, and so does whoever only passes it on;
  - in every other place the variable is one of the routine's own, and what nothing reads any more goes;
  - a routine that would read what an earlier one left (not its caller: one that ran before) has no C of its own: the step
    stops and names it, and the profile says what the value is (LEFTOVERS, functions) with the reason.

"names" says how the variable is called in a routine, where the C has no better name for it: a parameter, or a variable
of its own; one the routine already has is made one with it if the two never hold different things.
"""
import copy
import re
from collections import Counter

from . import copies
from .c_text import Expression, Statement
from .copies import bare
from .leftovers import Copied, Unit, quiet

WORD = "uint16_t"
ENDS = {"unreachable", "invalid_jump"}         # calls that do not come back
IN = "in"                                      # what the caller had there


def named(node, name):
    return node.kind == "name" and node.value == name


class Events:
    """The reads, writes and calls of the variable in a function, each with what can have been left there before"""

    def __init__(self, unit, name, left):
        self.name, self.left = name, left      # left: {function: (what it can leave there, whether it can leave it as it was)}
        self.reads, self.calls = {}, {}        # id of the node -> (the node, the values that reach it)
        self.out = set()
        end = self.sequence(unit.function.body, {IN}, [], [])
        self.out |= end or set()

    def expression(self, node, state):
        if node.kind == "name":
            if node.value == self.name:
                self.reads[id(node)] = node, self.reads.get(id(node), (node, set()))[1] | state
            return state
        if node.kind == "assign" and named(node.parts[0], self.name):
            if node.value != "=":
                state = self.expression(node.parts[0], state)
            self.expression(node.parts[1], state)
            return {id(node)}
        if node.kind == "assign":
            return self.expression(node.parts[0], self.expression(node.parts[1], state))
        if node.kind == "call":
            for part in node.parts[1:]:
                state = self.expression(part, state)
            if node.parts[0].kind != "name":
                return self.expression(node.parts[0], state)
            function = node.parts[0].value
            self.calls[id(node)] = node, self.calls.get(id(node), (node, set()))[1] | state
            if function in self.left:
                values, through = self.left[function]
                state = ({("left by", function)} if values else set()) | (state if through else set())
            return state
        if node.kind == "binary" and node.value in ("&&", "||"):
            state = self.expression(node.parts[0], state)
            return state | self.expression(node.parts[1], state)
        if node.kind == "ternary":
            state = self.expression(node.parts[0], state)
            return self.expression(node.parts[1], state) | self.expression(node.parts[2], state)
        for part in node.parts:
            state = self.expression(part, state)
        return state

    def sequence(self, statements, state, breaks, continues):
        for statement in statements:
            state = self.statement(statement, state, breaks, continues)
        return state

    @staticmethod
    def join(*states):
        states = [state for state in states if state is not None]
        return set().union(*states) if states else None

    def around(self, turn, state):
        """A loop: 'turn(state)' gives (the state at its start again, the state after it), until nothing changes"""
        while True:
            again, after = turn(set(state))
            new = self.join(state, again)
            if new == state:
                return after
            state = new

    def statement(self, statement, state, breaks, continues):
        """The state after the statement; None where nothing comes after it"""
        kind, nodes = statement.kind, statement.expressions
        if state is None and kind != "case":
            return None
        if kind in ("expression", "declare"):
            for node in nodes:
                state = self.expression(node, state)
            node = nodes[0] if kind == "expression" else None
            ends = node is not None and node.kind == "call" and node.parts[0].kind == "name" and node.parts[0].value in ENDS
            return None if ends else state
        if kind == "return":
            for node in nodes:
                state = self.expression(node, state)
            self.out |= state
            return None
        if kind == "block":
            return self.sequence(statement.body, state, breaks, continues)
        if kind == "if":
            state = self.expression(nodes[0], state)
            return self.join(self.sequence(statement.body, set(state), breaks, continues),
                             self.sequence(statement.other, set(state), breaks, continues))
        if kind in ("while", "do", "for"):
            for first in statement.other if kind == "for" else ():
                state = self.statement(first, state, breaks, continues)

            def turn(now):
                out, back = [], []
                if kind == "do":
                    end = self.join(self.sequence(statement.body, now, out, back), *back)
                    end = self.expression(nodes[0], end) if end is not None else None
                    return end, self.join(end, *out)
                forever = not nodes or nodes[0].kind == "number"
                now = self.expression(nodes[0], now) if nodes else now
                end = self.join(self.sequence(statement.body, set(now), out, back), *back)
                if end is not None and len(nodes) > 1:
                    end = self.expression(nodes[1], end)
                return end, self.join(None if forever else now, *out)
            return self.around(turn, state)
        if kind == "switch":
            state = self.expression(nodes[0], state)
            out, now, default = [], None, False
            for inner in statement.body[0].body:
                if inner.kind == "case":
                    now = self.join(now, set(state))
                    default = default or not inner.expressions
                else:
                    now = self.statement(inner, now, out, continues)
            return self.join(now, None if default else state, *out)
        if kind == "jump" and statement.value in ("break", "continue"):
            (breaks if statement.value == "break" else continues).append(state)
            return None
        if kind == "case":
            return state
        raise SystemExit(f"HANDED: a {kind} is not followed")


def follow(units, name):
    """{function: its Events}, with what every call can leave in the variable"""
    left = {one: (False, False) for one in units}
    # (only where a call can change it, or passes on what is there, does a function have to be followed again)
    while True:
        found = {one: Events(unit, name, left) for one, unit in units.items()}
        new = {one: (bool(events.out - {IN}), IN in events.out) for one, events in found.items()}
        if new == left:
            return found
        left = new


def readers(found, frame):
    """The functions that read what was there when they were called, or call one that does; and what is wrong"""
    takes = {one for one, events in found.items() if any(IN in values for _, values in events.reads.values())}
    while True:
        more = {one for one, events in found.items() if one not in takes
                and any(node.parts[0].value in takes and IN in values for node, values in events.calls.values())}
        if not more:
            break
        takes |= more
    problems = [f"{one}: runs by itself, and reads what an earlier routine left there" for one in frame if one in takes]
    for one, events in found.items():
        for node, values in [*events.reads.values(), *((node, values) for node, values in events.calls.values()
                                                       if node.parts[0].value in takes)]:
            for value in values:
                if isinstance(value, tuple):
                    problems.append(f"{one}: what {value[1]} left there is read"
                                    + (f" by {node.parts[0].value}" if node.kind == "call" else ""))
    return takes, sorted(set(problems))


def handed_texts(texts, prototypes, table, handlers, report=print):
    """The C of the program ({key: C of a function}, its prototypes) with none of the variables of 'table' (the profile's
    HANDED). 'handlers': the functions nothing of the program calls"""
    units, keys = {}, {}
    for key, text in texts.items():
        unit = Unit(text)
        units[unit.name], keys[unit.name] = unit, key
        if not unit.same and unit.function.body:
            raise SystemExit(f"HANDED: {unit.name}: not written back as it was")
    changed = set()
    for name, said in table.items():
        found = follow(units, name)
        takes, problems = readers(found, handlers)
        if problems:
            raise SystemExit(f"HANDED: {name}:\n  " + "\n  ".join(problems))
        count = Counter()
        touched = []
        for one, unit in units.items():
            mine = any(named(node, name) for statement in unit.statements() for expression in statement.expressions
                       for node in expression.walk())
            gives = [node for node, _ in found[one].calls.values() if node.parts[0].value in takes]
            if not mine and not gives and one not in takes:
                continue
            for node in gives:
                node.parts.append(Expression("name", name, [], 0, 0))
                count["calls"] += 1
            if one in takes:
                prototypes = parameter(unit, name, prototypes)
            else:
                declare(unit, name)
            touched.append(unit)
            count["writes"] += sum(node.kind == "assign" and named(node.parts[0], name) for statement in unit.statements()
                                   for expression in statement.expressions for node in expression.walk())
        texts_now = [unit.text() for unit in units.values()]
        results, program = copies.result_types(texts_now), copies.Program(texts_now)
        names, unsaid = dict(said.get("names", {})), []
        for unit in touched:
            plain(unit, name)
            unread(unit, name)
            clean(unit, results, program)
            while in_place(unit, name) or at_once(unit, name):
                unread(unit, name)
                clean(unit, results, program)
            now = names.pop(unit.name, None)
            if any(named(node, name) for statement in unit.statements() for expression in statement.expressions
                   for node in expression.walk()) or unit.name in takes:
                now = now or own_name(unit, name)
                if now is None:
                    unsaid.append(f"{unit.name}: needs a name for {name}")
                    continue
                prototypes = rename(unit, name, now, prototypes)
                clean(unit, results, program)
            elif now is not None:
                unsaid.append(f"{unit.name}: has no {name} to name {now}")
            unit.changed = True
            changed.add(unit.name)
        unsaid += [f"{one}: a name nothing uses" for one in names]
        if unsaid:
            raise SystemExit("HANDED:\n  " + "\n  ".join(unsaid))
        report(f"handed:     {name} is a parameter of {len(takes)} functions, given in {count['calls']} calls; "
               f"{count['writes']} times it was written, for nothing to read in most")
    return {key: units[one].text() if one in changed else texts[key] for one, key in keys.items()}, prototypes


def clean(unit, results, program):
    """What the change leaves with nothing to do, and the copies it leaves, gone"""
    unit.tidy()
    kept = copy.deepcopy(unit.function)
    try:
        look = copies.Changes(unit.function, results, program)
        look.look()
        if any(one.type not in copies.UNSIGNED for one in look.variables.values()):
            raise copies.Unreadable("a signed variable")    # (casts.py's; copies.py knows none)
        look.run()
    except copies.Unreadable:
        unit.function = kept
        Copied(unit.function, results, program).run()
    unit.tidy()


def plain(unit, name):
    """"(uint16_t)name" is "name\""""
    def visit(node):
        node.parts = [visit(part) for part in node.parts]
        if node.kind == "cast" and node.value == WORD and named(bare(node.parts[0]), name):
            return bare(node.parts[0])
        return node
    for statement in unit.statements():
        if statement.kind != "declare":
            statement.expressions = [visit(node) for node in statement.expressions]


def unread(unit, name):
    """What is put in the variable for nothing to read, gone; a call that does something stays, alone"""
    while True:
        look, gone = unit.look(), []
        for number, (atom, _) in enumerate(look.reached.definitions):
            pair = look.assignment(atom)
            if pair is None or pair[0] != name or look.reached.uses.get(number):
                continue
            if quiet(pair[1]):
                gone.append(id(atom.statement))
            else:
                atom.statement.expressions = [bare(pair[1])]
                unit.changed = True
        if not gone:
            return
        unit.tidy(gone)


def fixed(node):
    """True for what is the same wherever it is worked out: a number, the place of the program's data, a sum of them"""
    node = bare(node)
    if node.kind in ("binary", "unary", "cast"):
        return node.value not in ("++", "--", "*", "&") and all(fixed(part) for part in node.parts)
    return node.kind == "number" or node.kind == "name" and node.value.endswith("_ADDRESS")


def in_place(unit, name):
    """What a call is given in the variable, said in the call: a constant, or what the statement just before works out"""
    look = unit.look()
    before = {}
    for statement in unit.statements():
        for some in (statement.body, statement.other):
            before.update((id(after), one) for one, after in zip(some, some[1:]))
    before.update((id(after), one) for one, after in zip(unit.function.body, unit.function.body[1:]))
    given = {}
    for number, uses in look.reached.uses.items():
        for atom, place in uses:
            if atom.events[place][1] == name:
                given.setdefault((atom.index, place), (atom, []))[1].append(number)
    done = 0
    for (_, place), (atom, numbers) in given.items():
        pair = look.assignment(look.reached.definitions[numbers[0]][0]) if len(numbers) == 1 else None
        if pair is None:
            continue
        where = look.reached.definitions[numbers[0]][0].statement
        slot = atom.events[place][2]
        call = next((outer for outer in reversed(slot.path) if not (isinstance(outer, Expression) and outer.kind == "paren")),
                    None)
        if not isinstance(call, Expression) or call.kind != "call":
            continue
        # (the call is all its statement does, but for where what it returns goes)
        statement, alone = atom.statement, False
        if statement is not None and statement.kind in ("expression", "return"):
            node = statement.expressions[0]
            alone = node is call or node.kind == "assign" and node.parts[0].kind == "name" and node.parts[1] is call
        if fixed(pair[1]) or alone and before.get(id(statement)) is where and quiet(pair[1]) \
                and all(quiet(part) for part in call.parts[1:]):
            call.parts = [copy.deepcopy(bare(pair[1])) if part is slot.node else part for part in call.parts]
            done += 1
    return done


def at_once(unit, name):
    """"cursor = place + 1u; name = cursor;", with every later read of that cursor where the variable still holds it, is
    "name = place + 1u;", read there"""
    look = unit.look()
    sets = {id(atom.statement): number for number, (atom, _) in enumerate(look.reached.definitions)
            if look.assignment(atom) is not None}
    reaching = {}
    for number, uses in look.reached.uses.items():
        for atom, place in uses:
            reaching.setdefault((atom.index, place), set()).add(number)
    for some in [unit.function.body, *(one for statement in unit.statements() for one in (statement.body, statement.other))]:
        for first, second in zip(some, some[1:]):
            if id(first) not in sets or id(second) not in sets:
                continue
            first_set, second_set = sets[id(first)], sets[id(second)]
            cursor, _ = look.assignment(look.reached.definitions[first_set][0])
            put, value = look.assignment(look.reached.definitions[second_set][0])
            if put != name or cursor == name or not named(bare(value), cursor) or look.variables[cursor].type != WORD \
                    or look.variables[cursor].param:
                continue
            slots = []
            for atom, place in look.reached.uses.get(first_set, ()):
                if atom.statement is second:
                    continue
                now = look.reached.states[atom.index] & look.reached.masks[name]
                if reaching[atom.index, place] != {first_set} or now != 1 << second_set \
                        or any(event[0] != "use" and event[1] == name for event in atom.events[:place]):
                    slots = None
                    break
                slots.append(atom.events[place][2])
            if slots is None:
                continue
            for slot in slots:
                slot.node.value = name
            first.expressions[0].parts[0].value = name
            unit.tidy([id(second)])
            return 1
    return 0


def declare(unit, name):
    """The variable as one of the function's own"""
    body = unit.function.body
    first = next((statement for statement in body if statement.kind == "declare" and statement.type == WORD), None)
    zero = Expression("number", "0", [], 0, 0)
    if first is None:
        first = Statement("declare", 0)
        first.type, first.names = WORD, []
        body.insert(0, first)
    first.names = first.names + [(name, 0, zero)]
    first.expressions = [value for _, _, value in first.names if value is not None]


def head_of(unit):
    """The line that starts the function, as its head and its prototype have it"""
    return unit.head.rstrip("\n").rsplit("\n", 1)[-1]


def new_head(unit, line, prototypes):
    old = head_of(unit)
    unit.set_head(old + "\n", line + "\n")
    if not any(old + ";" in one for one in prototypes):
        raise SystemExit(f"HANDED: {unit.name}: no prototype")
    return [one.replace(old + ";", line + ";") for one in prototypes]


def parameter(unit, name, prototypes):
    """The variable as the function's last parameter"""
    line = head_of(unit)
    unit.function.params.append((WORD, 0, name, 0, 0))
    given = f"{WORD} {name})"
    return new_head(unit, line[:-len("(void)")] + "(" + given if line.endswith("(void)") else line[:-1] + ", " + given,
                    prototypes)


def own_name(unit, name):
    """The name of the function's own variable the parameter goes to, where that is all it does"""
    reads = [statement for statement in unit.statements() for node in statement.expressions
             for part in node.walk() if named(part, name)]
    if len(reads) != 1 or reads[0].kind != "expression":
        return None
    node = reads[0].expressions[0]
    if node.kind == "assign" and node.value == "=" and named(bare(node.parts[1]), name) and node.parts[0].kind == "name":
        return node.parts[0].value
    return None


def rename(unit, name, now, prototypes):
    """The variable with the name 'now'; one the function has already is made one with it"""
    look = unit.look()
    if now in look.variables:
        if look.variables[now].param or look.variables[now].type != WORD or look.meet(name, now, look.liveness()):
            raise SystemExit(f"HANDED: {unit.name}: {name} cannot be its {now}")
        for statement in unit.function.body:
            if statement.kind == "declare":
                statement.names = [one for one in statement.names if one[0] != now]
                statement.expressions = [value for _, _, value in statement.names if value is not None]
        unit.function.body = [statement for statement in unit.function.body
                              if statement.kind != "declare" or statement.names]
    for statement in unit.statements():
        if statement.kind == "declare":
            statement.names = [(now if one == name else one, stars, value) for one, stars, value in statement.names]
        for node in statement.expressions:
            for part in node.walk():
                if named(part, name):
                    part.value = now
    params = unit.function.params
    for place, (kind, stars, one, *rest) in enumerate(params):
        if one == name:
            params[place] = (kind, stars, now, *rest)
            prototypes = new_head(unit, re.sub(rf"\b{name}\)$", f"{now})", head_of(unit)), prototypes)
    unit.tidy([id(statement) for statement in unit.statements() if statement.kind == "expression"
               and statement.expressions[0].kind == "assign" and statement.expressions[0].value == "="
               and named(statement.expressions[0].parts[0], now) and named(bare(statement.expressions[0].parts[1]), now)])
    return prototypes
