"""
Name:        names.py
Description: a name for each variable the passes made: the parts of a register and the separate uses of it
Version:     0.1.0
Created:     24-12-2026
Modified:    24-12-2026
Author:      Sebastian Toyos

The passes call a new variable by where it comes from: "x_and_y web 2 high". Here the uses that never have different numbers at
once are one variable again, with the name the register had, and a part is called what it is: x, y; "count_high" when nothing
says more.
"""
import re

from . import value as v
from .flow import Flow
from .halves import HIGH, LOW, liveness
from .program import change_values, statements, values
from . import tree

PLAIN = re.compile(r"^\w+$")
RESERVED = set("""auto break case char const continue default do double else enum extern float for goto if inline int long
register restrict return short signed sizeof static struct switch typedef union unsigned void volatile while""".split())


def parts_of(name, tails):
    """What the high and the low part of a register called 'name' are, or None"""
    for tail, (high, low) in tails.items():
        if name.endswith(tail):
            head = name[:len(name) - len(tail)]
            return (head + high).lstrip("_"), (head + low).lstrip("_")
    if "_and_" in name:
        high, low = name.split("_and_", 1)
        first, _, rest = low.partition("_")
        if len(high) == 1 and len(first) == 1 and rest:
            high = f"{high}_{rest}"                      # x_and_y_speed: x_speed, y_speed
        head = re.match(r"^(.*_)[a-z]$", high)
        if head and len(low) == 1:
            low = head[1] + low                          # view_x_and_y: view_x, view_y
        return high, low
    return None


def shorter(name):
    """A name without what only said how wide the register was"""
    for tail in ("_halfword", "_long"):
        if name.endswith(tail) and len(name) > len(tail):
            return name[:-len(tail)]
    return name


def split(name):
    """(the register's name, "high", "low" or "")"""
    register, tail = re.fullmatch(r"(.*?)((?: web \d+| high| low)*)", name).groups()
    half = re.search("high|low", tail)
    return register, half[0] if half else ""


def rename(program, lines):
    """The names of the file: FUNCTION OLD NEW, a line each"""
    wanted = {}
    for line in lines:
        words = line.partition("#")[0].split()
        if words:
            if len(words) != 3 or words[0] not in program.functions:
                raise SystemExit(f"native names: no such function, or not FUNCTION OLD NEW: {line}")
            wanted.setdefault(words[0], {})[words[1]] = words[2]
    taken = set(program.symbols.names) | set(program.functions) | RESERVED
    wrong = []
    for name, changed in wanted.items():
        function = program.functions[name]
        here = {one for _, one in function.params}
        for statement in statements(function.body):
            for value in values(statement) + ([statement.place] if type(statement) is tree.Set else []):
                here |= {part[3][1] for part in v.walk(value) if part[0] == "leaf" and part[3][0] in ("local", "ref", "deref")}
        # (a name nothing has any more is free)
        for one in [one for one in function.locals if one.lstrip("*") not in here]:
            del function.locals[one]
        after = [changed.get(one, one) for one in here]
        wrong += [f"{name}: no {one}" for one in sorted(set(changed) - here)]
        wrong += [f"{name}: {one} is taken" for one in sorted(set(after)) if after.count(one) > 1 or one in taken and one not in here]
        if not wrong:
            call(function, changed)
    if wrong:
        raise SystemExit("native names:\n" + "\n".join(wrong))


def give_names(program, tails, types=None):
    """'types': what each (function, variable) points to (pointers.py); variables of different types are not one"""
    taken = set(program.symbols.names) | set(program.functions) | RESERVED
    for function in program.functions.values():
        new = [name for name in function.locals if not PLAIN.match(name.lstrip("*"))]
        if new:
            one_function(function, taken, tails, types or {})
    program._reads_first.clear()
    program.sign()


MIXED = re.compile(r"_or_|_then_|^(work|whole \d+|kept \d+)|_work(_|$)|_long$|_halfword$")


def meanings(function):
    """A variable -> what it could be called for what it is: the field or the parameter it goes to, the field or the element
    it comes from"""
    program, found = function.program, {}

    def note(value, name, weight):
        while value[0] in ("zext", "sext", "trunc"):
            value = value[2]
        if value[0] == "leaf" and value[3][0] == "local" and name:
            mine = found.setdefault(value[3][1], {})
            mine[name] = mine.get(name, 0) + weight

    def called(leaf):
        while leaf[0] in ("zext", "sext", "trunc"):
            leaf = leaf[2]
        if leaf[0] != "leaf":
            return None
        key = leaf[3]
        if key[0] == "field":
            return key[2]
        if key[0] == "element" and key[1] in program.symbols.names:
            said = re.sub(r"_(8|16|32)$", "", key[1]).lower()
            return None if re.fullmatch(r"sound_(ram|data)\d+", said) else said
        if key[0] == "call" and key[1] in program.functions:
            # (get_ufo_speed: ufo_speed; convert_to_decimal_digits: decimal_digits)
            said = re.sub(r"^[a-z]+_(?:(?:to|the|if|for)_)*", "", key[1])
            return said if said != key[1] and not RESERVED & {said} else None
        return None
    for statement in statements(function.body):
        if type(statement) is tree.Set:
            if statement.place[3][0] == "field":
                note(statement.value, statement.place[3][2], 3)
            if statement.place[3][0] == "local":
                note(statement.place, called(statement.value), 2)
        for value in values(statement):
            for part in v.walk(value):
                if part[0] == "leaf" and part[3][0] == "call" and part[3][1] in program.functions:
                    for (kind, param), kid in zip(program.functions[part[3][1]].params, part[4]):
                        if not kind.stars and PLAIN.match(param) and not MIXED.search(param):
                            note(kid, param, 2)
    return {name: max(sorted(mine), key=lambda one: mine[one]) for name, mine in found.items()}


def one_function(function, taken, tails, types):
    program = function.program
    meant = meanings(function)
    params = {name for _, name in function.params}
    pointers = {name for kind, name in function.params if kind.stars}
    names = {name for name in function.locals if not name.startswith("*")}
    flow = Flow(function)
    after = liveness(flow)
    clash = {name: set() for name in names}

    def both(group, others):
        for one in group:
            for other in others:
                if one != other and one in clash and other in clash:
                    clash[one].add(other)
                    clash[other].add(one)
    start = {name for name in flow.live_at_start() if name in names} | params
    both(start, start)
    for point in flow.points:
        written = {name for name in flow.writes(point) if name in names}
        if written:
            statement = point.statement
            same = None
            if type(statement) is tree.Set and statement.value[0] == "leaf" and statement.value[3][0] == "local":
                same = statement.value[3][1]
            both(written, (after[point.index] | written) - {same})
        # (what a call gets by its place is there while it runs)
        handed = {kid[3][1] for part in flow.calls(point) for kid in part[4] if kid[0] == "leaf" and kid[3][0] == "ref"}
        both(handed, handed | flow.reads(point) | after[point.index])
    halves = {}
    for name in names:
        register, half = split(name)
        halves.setdefault(register, set()).add(half)
    for name in names:
        clash[name] |= {other for other in names if types.get((function.name, name)) != types.get((function.name, other))}
    given, by_name = {}, {}
    # what already has a name keeps it, the parameters first
    order = sorted(names, key=lambda name: (name not in params, not PLAIN.match(name), number_of(name), name))
    for name in order:
        register, half = split(name)
        if PLAIN.match(name):
            wanted = name
        else:
            wanted = plain(register, half, halves[register], tails, name in pointers)
        if name not in params and name in meant and (MIXED.search(wanted) or MIXED.search(name)
                                                     or not free(name, wanted, by_name, clash, function, params, taken, PLAIN.match(name) is not None)):
            if free(name, meant[name], by_name, clash, function, params, taken, False):
                wanted = meant[name]
        count, new = 1, wanted
        while not free(name, new, by_name, clash, function, params, taken, PLAIN.match(name) is not None):
            count += 1
            new = f"{wanted}_{count}"
        given[name] = new
        by_name.setdefault(new, []).append(name)
    changed = {old: new for old, new in given.items() if old != new}

    call(function, changed)


def call(function, changed):
    """The variables of 'changed' (old name: new name) by their new names"""
    def change(part):
        if part[0] == "leaf" and part[3][0] in ("local", "ref", "deref") and part[3][1] in changed:
            return part[:3] + ((part[3][0], changed[part[3][1]]),) + tuple(part[4:])
        return None
    for statement in statements(function.body):
        change_values(statement, lambda value: v.replace(value, change))
        if type(statement) is tree.Set:
            made = change(statement.place)
            if made is not None:
                statement.place = made
    function.params = [(kind, changed.get(name, name)) for kind, name in function.params]
    old, function.locals = function.locals, {}
    for name, kind in old.items():
        star = "*" * name.startswith("*")
        name = name.lstrip("*")
        function.locals[star + changed.get(name, name)] = kind


def number_of(name):
    found = re.search(r" web (\d+)", name)
    return int(found[1]) if found else 1


def plain(register, half, there, tails, pointer):
    if not half:
        return register.replace(" ", "_")
    head = "p_" if pointer and register.startswith("p_") else ""
    parts = parts_of(register[len(head):], tails)
    if parts:
        return head + parts[half == "low"]
    if half == "low":
        return shorter(register)
    return shorter(register) + "_high" if "low" in there else shorter(register)


def free(name, new, by_name, clash, function, params, taken, own):
    if not own and (new in taken or "*" + new in function.locals):
        return False
    for other in by_name.get(new, ()):
        # (a name for two things says neither: each use of it has its own)
        if MIXED.search(new) or other in clash[name] or function.locals[other] != function.locals[name] or name in params and other in params:
            return False
        if "*" + name in function.locals or "*" + other in function.locals:
            return False
    return True
