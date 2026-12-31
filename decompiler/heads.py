# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        heads.py
Description: a function's head says what is read of it: a result no caller reads is none, and a parameter that is only its sign
             is true or false
Version:     0.1.0
Created:     31-12-2026
Modified:    31-12-2026
Author:      Sebastian Toyos

What a routine leaves in a register is a result only if somebody takes it. When one entry becomes several functions
(requests.py), or a caller goes, what was read of one of them may be read of none: the register is not a result any more. Each
function that gives something and is called, always as a line of its own, gives nothing: "return palette_job;" is "return;",
and none at the end. What a result is worked out with stays if it does something: a call becomes a line. It is done again
until there is none, for a result may have been read only to be given on. A function nothing calls keeps what it gives: who
would read it is not known.

A byte that says yes by its top bit is, in the C, "int8_t blank", and "blank < 0" all that is asked of it: it is "bool blank"
and "blank", and a caller's number is true or false. What a caller works out is asked for its top bit there.

A result by a pointer that a caller has a variable for and never looks at ("uint8_t ignored = 0; f(object, &ignored);") is not
asked for: the caller gives NULL, and the function puts it "if (p_distance != NULL)"; where no caller looks at it, the
parameter goes. That is only done where the function does nothing with the pointer but put things there.

A parameter its function does not read goes, and what the callers give for it: what an earlier routine had left in a register.
So does one that is read only to be given on as another of the same, round however many functions: in the end nobody reads it.
What a caller worked it out with stays if it does something, as a line of its own before the call, and a variable that was only for
it goes.

The rules (plain_rules/heads.py):
  REWRITTEN {function: [(some of its text, once in it; what it is, why)]}, before all of this
  PURE      the functions of the runtime that do nothing but give something
  NAMES     {"function: parameter": name}: what one that got a number after its name is called; or a variable that has its name
"""
import re
from collections import Counter

from .c_text import Expression, Statement
from .copies import bare, number_of
from .leftovers import Unit, name_of


def expressions_of(statement):
    return [value for *_, value in statement.names if value is not None] if statement.kind == "declare" else statement.expressions


def calls(units):
    """How many times each function is called, and how many of them its result is read"""
    called, read = Counter(), Counter()
    for unit in units:
        for statement in unit.statements():
            for top in expressions_of(statement):
                for node in top.walk():
                    if node.kind == "call" and node.parts[0].kind == "name":
                        called[node.parts[0].value] += 1
                        read[node.parts[0].value] += not (statement.kind == "expression" and node is top)
    return called, read


def works(node, pure=()):
    """Whether it does something beside giving a value; 'pure': the functions that do not (nor do the macros)"""
    return any(one.kind in ("assign", "postfix") or one.kind == "unary" and one.value in ("++", "--") or one.kind == "call"
               and not (one.parts[0].kind == "name" and (one.parts[0].value in pure or one.parts[0].value.isupper())) for one in node.walk())


def emptied(statements, last, pure=()):
    """The statements with nothing given by any "return"; 'last': the function ends after them"""
    done = []
    for at, one in enumerate(statements):
        ends = last and at == len(statements) - 1
        for place in ("body", "other"):
            if getattr(one, place):
                setattr(one, place, emptied(getattr(one, place), ends and one.kind == "block", pure))
        if one.kind == "return" and one.expressions:
            if works(one.expressions[0], pure):
                line = Statement("expression", 0)
                line.expressions = one.expressions
                done.append(line)
            one.expressions = []
            if ends:
                continue
        done.append(one)
    return done


def signs(units, prototypes):
    """The parameters that are only their sign as true or false: how many, and the prototypes"""
    done = []
    named = {unit.name: unit for unit in units}
    for unit in units:
        for place, (kind, stars, name, *_) in enumerate(unit.function.params):
            if kind != "int8_t" or stars:
                continue
            uses, asks = 0, []
            for statement in unit.statements():
                for top in expressions_of(statement):
                    for node in top.walk():
                        uses += node.kind == "name" and node.value == name
                        if node.kind == "binary" and node.value in ("<", ">=") and bare(node.parts[0]).kind == "name" \
                                and bare(node.parts[0]).value == name and number_of(node.parts[1]) == 0:
                            asks.append(node)
            if not asks or len(asks) != uses:
                continue
            old = unit.head.rstrip("\n").rsplit("\n", 1)[-1]
            new = re.sub(rf"\bint8_t {name}\b", f"bool {name}", old)
            if not old.startswith("static ") and not any(line == old + ";" for line in prototypes):
                raise SystemExit(f"heads: {unit.name}: no prototype")
            for node in asks:
                yes = Expression("name", name, [], 0, 0)
                node.kind, node.value, node.parts = ("name", name, []) if node.value == "<" else ("unary", "!", [yes])
            unit.function.params[place] = ("bool", *unit.function.params[place][1:])
            unit.set_head(old + "\n", new + "\n")
            unit.changed = True
            prototypes = [new + ";" if line == old + ";" else line for line in prototypes]
            done.append((unit.name, place))
    for unit in named.values():
        for statement in unit.statements():
            for top in expressions_of(statement):
                for node in top.walk():
                    for name, place in done:
                        if node.kind == "call" and node.parts[0].kind == "name" and node.parts[0].value == name:
                            node.parts[place + 1], unit.changed = asked(node.parts[place + 1]), True
    return done, prototypes


def asked(node):
    """Whether the top bit of what is given is on"""
    if number_of(node) is not None:
        return Expression("name", "true" if number_of(node) & 0x80 else "false", [], 0, 0)
    if bare(node).kind != "name":
        raise SystemExit("heads: a parameter that is only its sign is given what is neither a number nor a variable")
    top = Expression("binary", "&", [node, Expression("number", "0x80u", [], 0, 0)], 0, 0)
    return Expression("binary", "!=", [Expression("paren", "", [top], 0, 0), Expression("number", "0u", [], 0, 0)], 0, 0)


def head_line(unit):
    return unit.head.rstrip("\n").rsplit("\n", 1)[-1]


def headed(unit, new, prototypes):
    """The function with its head as 'new', and the prototypes with it"""
    old = head_line(unit)
    if not old.startswith("static ") and not any(line == old + ";" for line in prototypes):
        raise SystemExit(f"heads: {unit.name}: no prototype")
    unit.set_head(old + "\n", new + "\n")
    unit.changed = True
    return [new + ";" if line == old + ";" else line for line in prototypes]


def nodes_of(unit):
    """Each node of a function, with what it is in and the statement"""
    def visit(node, outer, statement):
        yield node, outer, statement
        for part in node.parts:
            yield from visit(part, node, statement)
    for statement in unit.statements():
        for top in expressions_of(statement):
            yield from visit(top, None, statement)


def renamed(units, prototypes, names):
    """The parameters by their names of the rules"""
    named = {unit.name: unit for unit in units}
    for rule, new in names.items():
        name, old = rule.split(": ")
        unit = named[name]
        used = {node.value for node, _, _ in nodes_of(unit) if node.kind == "name"} | {
            title for one in unit.statements() if one.kind == "declare" for title, _, _ in one.names}
        param = old in {param[2] for param in unit.function.params}
        if new in used or not param and old not in used:
            raise SystemExit(f"heads: {rule}: no such parameter or variable, or {new} is another thing there")
        if param:
            prototypes = headed(unit, re.sub(rf"\b{old}\b", new, head_line(unit)), prototypes)
            unit.function.params = [(*param[:2], new, *param[3:]) if param[2] == old else param for param in unit.function.params]
        for one in unit.statements():
            if one.kind == "declare":
                one.names = [(new if title == old else title, stars, value) for title, stars, value in one.names]
        for node, _, _ in nodes_of(unit):
            if node.kind == "name" and node.value == old:
                node.value = new
    return prototypes


def ignored_of(unit):
    """The variables a function has only to give their address: {name: the statements that put something in them}"""
    puts, uses = {}, Counter()
    kinds = {title: stars for one in unit.statements() if one.kind == "declare" for title, stars, _ in one.names}
    for node, outer, statement in nodes_of(unit):
        if node.kind != "name" or node.value not in kinds:
            continue
        if outer is not None and outer.kind == "unary" and outer.value == "&":
            uses[node.value] += 0
        elif statement.kind == "expression" and outer is statement.expressions[0] and outer.kind == "assign" and outer.value == "=" \
                and outer.parts[0] is node and number_of(outer.parts[1]) is not None:
            puts.setdefault(node.value, []).append(statement)
        else:
            uses[node.value] += 1
    return {name: puts.get(name, []) for name in uses if not uses[name]}


def only_put(unit, param):
    """The statements a function puts things where a pointer goes with, or None if it does anything else with it"""
    done = []
    for node, outer, statement in nodes_of(unit):
        if node.kind == "name" and node.value == param:
            top = statement.expressions[0] if statement.kind == "expression" else None
            if top is None or top.kind != "assign" or outer is not top.parts[0] or outer.kind != "unary" or outer.value != "*" \
                    or works(top.parts[1]):
                return None
            done.append(statement)
    return done


def without(statements, gone):
    done = []
    for one in statements:
        one.body, one.other = without(one.body, gone), without(one.other, gone)
        if not any(one is each for each in gone):
            done.append(one)
    return done


def guarded(statements, param, puts):
    """The statements with each of 'puts' only where there is a place for it; those one after another, together"""
    done, asked_last = [], None
    for one in statements:
        one.body, one.other = guarded(one.body, param, puts), guarded(one.other, param, puts)
        if any(one is each for each in puts):
            if asked_last is not None:
                asked_last.body.append(one)
                continue
            asks = Statement("if", 0)
            asks.expressions = [Expression("binary", "!=", [Expression("name", param, [], 0, 0), Expression("name", "NULL", [], 0, 0)], 0, 0)]
            asks.body = [one]
            one = asked_last = asks
        else:
            asked_last = None
        done.append(one)
    return done


def blocks(statements):
    """What "if" has more than one line now, in braces"""
    for one in statements:
        blocks(one.body)
        blocks(one.other)
        if one.kind == "if" and len(one.body) > 1:
            block = Statement("block", 0)
            block.body, one.body = one.body, [block]


def unasked(units, prototypes):
    """The results by a pointer no caller looks at, or some do not: how many, and the prototypes"""
    named, asks, given = {unit.name: unit for unit in units}, {}, Counter()
    ignored = {unit.name: ignored_of(unit) for unit in units}
    for unit in units:
        for node, _, _ in nodes_of(unit):
            if node.kind == "call" and node.parts[0].kind == "name" and node.parts[0].value in named:
                for place, part in enumerate(node.parts[1:]):
                    given[(node.parts[0].value, place)] += 1
                    if part.kind == "unary" and part.value == "&" and part.parts[0].kind == "name" and part.parts[0].value in ignored[unit.name]:
                        asks.setdefault((node.parts[0].value, place), []).append((unit, node))
    nulls, gone, left = 0, [], []
    for (name, place), calls_of in sorted(asks.items(), key=lambda one: (one[0][0], -one[0][1])):
        unit = named[name]
        param = unit.function.params[place][2]
        puts = only_put(unit, param)
        if puts is None:
            left.append(f"{name}: {param}")
            continue
        if len(calls_of) == given[(name, place)]:
            unit.function.body = without(unit.function.body, puts)
            prototypes = without_param(unit, place, prototypes)
            for _, node in calls_of:
                del node.parts[place + 1]
            gone.append(f"{name}: {param}")
        else:
            unit.function.body, unit.changed = guarded(unit.function.body, param, puts), True
            blocks(unit.function.body)
            for _, node in calls_of:
                node.parts[place + 1] = Expression("name", "NULL", [], 0, 0)
            nulls += len(calls_of)
    for unit in units:
        still = {node.value for node, _, _ in nodes_of(unit) if node.kind == "name"}
        for name, puts in ignored[unit.name].items():
            if len([1 for node, _, _ in nodes_of(unit) if node.kind == "name" and node.value == name]) > len(puts) or name not in still and not puts \
                    and not any(unit is one for some in asks.values() for one, _ in some):
                continue
            unit.function.body, unit.changed = without(unit.function.body, puts), True
            for one in list(unit.statements()):
                if one.kind == "declare" and any(title == name for title, _, _ in one.names):
                    one.names = [each for each in one.names if each[0] != name]
                    one.expressions = [value for _, _, value in one.names if value is not None]
                    if not one.names:
                        unit.function.body = without(unit.function.body, [one])
    return nulls, gone, left, prototypes


def unread(units, prototypes):
    """The parameters their function does not read, with what each caller gives, gone: until there is none, for what is given may
    have been read only for that. Those of a function nothing calls, or whose place is taken, stay"""
    named, done = {unit.name: unit for unit in units}, []
    while True:
        given, taken, again = {}, set(), False
        for unit in units:
            for node, outer, _ in nodes_of(unit):
                if node.kind == "call" and node.parts[0].kind == "name" and node.parts[0].value in named:
                    given.setdefault(node.parts[0].value, []).append((unit, node))
                elif node.kind == "name" and node.value in named and not (outer is not None and outer.kind == "call" and outer.parts[0] is node):
                    taken.add(node.value)
        for name, calls_of in given.items():
            unit = named[name]
            if name in taken or not unit.function.body:
                continue
            read = {node.value for node, _, _ in nodes_of(unit) if node.kind == "name"}
            for place in range(len(unit.function.params) - 1, -1, -1):
                param = unit.function.params[place][2]
                if param in read:
                    continue
                if any(one.kind == "call" and not one.parts[0].value.isupper() or one.kind in ("assign", "postfix")
                       for _, node in calls_of for one in node.parts[place + 1].walk()):
                    raise SystemExit(f"heads: {name}: {param} is not read, and what is given for it does something")
                prototypes = without_param(unit, place, prototypes)
                for caller, node in calls_of:
                    del node.parts[place + 1]
                    caller.changed = True
                done.append(f"{name}: {param}")
                again = True
        if not again:
            return done, prototypes


def line_before(statements, target, line):
    """Puts a statement right before another, wherever it is; True when it was there"""
    for at, one in enumerate(statements):
        if one is target:
            statements.insert(at, line)
            return True
        if line_before(one.body, target, line) or line_before(one.other, target, line):
            return True
    return False


def handed_on(units, prototypes, pure):
    """The parameters that are read only to be given on as another of these, gone: what was, and the prototypes"""
    named, given, taken = {unit.name: unit for unit in units}, {}, set()
    uses = {(unit.name, place): [] for unit in units if unit.function.body for place in range(len(unit.function.params))}
    for unit in units:
        params = {param[2]: place for place, param in enumerate(unit.function.params)}
        for node, outer, statement in nodes_of(unit):
            if node.kind == "call" and node.parts[0].kind == "name" and node.parts[0].value in named:
                given.setdefault(node.parts[0].value, []).append((unit, node, statement))
            if node.kind != "name":
                continue
            called = outer is not None and outer.kind == "call" and outer.parts[0].kind == "name"
            if node.value in named and not (called and outer.parts[0] is node):
                taken.add(node.value)
            if node.value in params:
                to = next(((outer.parts[0].value, at - 1) for at, one in enumerate(outer.parts) if one is node and at), None) if called else None
                uses[unit.name, params[node.value]].append(to)
    those = {one for one, to in uses.items() if one[0] in given and one[0] not in taken and None not in to}
    while True:
        kept = {one for one in those if all(to in those for to in uses[one])}
        if kept == those:
            break
        those = kept
    does = lambda node: works(node, pure)
    was = [f"{name}: {named[name].function.params[place][2]}" for name, place in sorted(those)]
    left = {}
    for name, place in sorted(those, key=lambda one: (one[0], -one[1])):
        for caller, node, statement in given[name]:
            one = node.parts[place + 1]
            if does(one):
                if statement.kind not in ("expression", "return") or bare(statement.expressions[0]) is not node or bare(one).kind != "call":
                    raise SystemExit(f"heads: {caller.name}: what is given to {name} does something, and it is not a call in a line of its own")
                line = Statement("expression", 0)
                line.expressions = [bare(one)]
                if not line_before(caller.function.body, statement, line):
                    raise SystemExit(f"heads: {caller.name}: the call of {name} is not found")
            left.setdefault(caller.name, set()).update(inner.value for inner in one.walk() if inner.kind == "name")
            del node.parts[place + 1]
            caller.changed = True
        prototypes = without_param(named[name], place, prototypes)
    for name, names in left.items():
        unit = named[name]
        for variable in sorted(names & {title for one in unit.statements() if one.kind == "declare" for title, *_ in one.names}):
            puts = [one for one in unit.statements() if one.kind == "expression" and one.expressions[0].kind == "assign" and one.expressions[0].value == "="
                    and one.expressions[0].parts[0].kind == "name" and one.expressions[0].parts[0].value == variable]
            if sum(node.kind == "name" and node.value == variable for node, _, _ in nodes_of(unit)) != len(puts):
                continue
            gone = []
            for one in puts:
                value = bare(one.expressions[0].parts[1])
                if not does(value):
                    gone.append(one)
                elif value.kind == "call":
                    one.expressions = [value]
                else:
                    raise SystemExit(f"heads: {name}: what {variable} is worked out with does something, and it is no call")
            for one in unit.statements():
                if one.kind == "declare" and any(title == variable for title, *_ in one.names):
                    if any(title == variable and value is not None and does(value) for title, _, value in one.names):
                        raise SystemExit(f"heads: {name}: what {variable} begins with does something")
                    one.names = [each for each in one.names if each[0] != variable]
                    one.expressions = [value for _, _, value in one.names if value is not None]
                    if not one.names:
                        gone.append(one)
            for one in unit.statements():
                if one.kind in ("if", "for", "while", "do") and one.body and all(any(inner is each for each in gone) for inner in one.body):
                    raise SystemExit(f"heads: {name}: nothing is left in a branch without {variable}")
            unit.function.body = without(unit.function.body, gone)
            unit.changed = True
    return was, prototypes


def without_param(unit, place, prototypes):
    old, param = head_line(unit), unit.function.params[place][2]
    start = old.index(f"{unit.name}(") + len(unit.name) + 1
    params = old[start:-1].split(", ")
    if not params[place].endswith(param):
        raise SystemExit(f"heads: {unit.name}: its head is not read right")
    del params[place], unit.function.params[place]
    return headed(unit, old[:start] + (", ".join(params) or "void") + ")", prototypes)


def tidy(texts, prototypes, parts, opened, rules, report=print):
    """The program's C and prototypes ({entry: text}), changed; see plainer.py"""
    texts, rewritten = dict(texts), dict(rules["REWRITTEN"])
    names = {name_of(text): key for key, text in texts.items()}
    for name, some in rewritten.items():
        for old, new, _ in some:
            if texts[names[name]].count(old) != 1:
                raise SystemExit(f"heads: {name}: {texts[names[name]].count(old)} times {old!r}")
            texts[names[name]] = texts[names[name]].replace(old, new)
    units = {key: Unit(text) for key, text in texts.items()}
    prototypes = renamed(list(units.values()), prototypes, rules["NAMES"])
    nulls, gone, left, prototypes = unasked(list(units.values()), prototypes)
    report(f"heads:      {nulls} results by a pointer that a caller did not look at are not asked for, {len(gone)} no caller looked at gone"
           f"{': ' + ', '.join(gone) if gone else ''}; {len(rules['NAMES'])} parameters named")
    for one in left:
        report(f"            as it was, for the function reads it too: {one}")
    pure = rules.get("PURE", ())
    on, prototypes = handed_on(list(units.values()), prototypes, pure)
    report(f"heads:      {len(on)} parameters nobody reads, or that are only given on to where nobody does, gone{': ' + ', '.join(on) if on else ''}")
    dropped, prototypes = unread(list(units.values()), prototypes)
    report(f"heads:      {len(dropped)} parameters nothing reads gone{': ' + ', '.join(dropped) if dropped else ''}")
    done = []
    yes, prototypes = signs(list(units.values()), prototypes)
    while True:
        called, read = calls(units.values())
        some = [unit for unit in units.values() if called[unit.name] and not read[unit.name]
                and (unit.function.type.replace("static ", ""), unit.function.stars) != ("void", 0)]
        if not some:
            break
        for unit in some:
            old = unit.head.rstrip("\n").rsplit("\n", 1)[-1]
            new = re.sub(rf"^(static )?.*?\*?(?={unit.name}\()", lambda found: (found[1] or "") + "void ", old)
            if not old.startswith("static ") and not any(line == old + ";" for line in prototypes):
                raise SystemExit(f"heads: {unit.name}: no prototype")
            if any(one.kind in ("if", "for", "while", "do") and any(inner.kind == "return" and inner.expressions and works(inner.expressions[0], pure)
                   for inner in one.walk()) for one in unit.function.body):
                raise SystemExit(f"heads: {unit.name}: a call given from inside a branch")
            unit.function.body = emptied(unit.function.body, True, pure)
            unit.function.type, unit.function.stars, unit.changed = "static void" if old.startswith("static ") else "void", 0, True
            unit.set_head(old + "\n", new + "\n")
            prototypes = [new + ";" if line == old + ";" else line for line in prototypes]
            done.append(unit.name)
    report(f"heads:      {len(done)} functions gave what no caller reads{': ' + ', '.join(done) if done else ''}; "
           f"{len(yes)} parameters were only their sign{': ' + ', '.join(name for name, _ in yes) if yes else ''}")
    return {key: units[key].text() if units[key].changed else text for key, text in texts.items()}, prototypes
