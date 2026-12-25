"""
Name:        shape.py
Description: the statements said the way a person writes them: no empty branch, no return that says nothing
Version:     0.1.0
Created:     24-12-2026
Modified:    24-12-2026
Author:      Sebastian Toyos
"""
from collections import Counter

from . import tree, value as v
from .program import inner_blocks, statements, values

LEAVES = (tree.Return, tree.Break, tree.Continue)


def shape(program):
    for function in program.functions.values():
        nothing = function.type.name == "void" and not function.type.stars
        while branches(function.body):
            pass
        if nothing:
            early(function.body)
            ends(function.body)
        while branches(function.body):
            pass
        calls_that_end(function.body, program.no_return)


def calls_in_place(program):
    """What only keeps a call's result for the next statement goes: the call is said there. Gives how many"""
    count = 0
    for function in program.functions.values():
        reads, sets = Counter(), Counter()
        for statement in statements(function.body):
            for value in values(statement):
                for part in v.walk(value):
                    if part[0] == "leaf" and part[3][0] in ("local", "ref"):
                        reads[part[3][1]] += 1 if part[3][0] == "local" else 2
            if type(statement) is tree.Set and statement.place[3][0] == "local":
                sets[statement.place[3][1]] += 1
        once = {name for name in sets if sets[name] == 1 and reads[name] == 1 and name.startswith(("whole ", "kept "))}
        if once:
            count += calls_in_block(function.body, once)
    return count


def calls_in_block(body, once):
    count, out = 0, []
    for statement in body:
        for block in inner_blocks(statement):
            count += calls_in_block(block, once)
        last = out[-1] if out else None
        if type(last) is tree.Set and last.place[3][0] == "local" and last.place[3][1] in once \
                and type(statement) in (tree.Set, tree.Do, tree.If, tree.Switch, tree.Return):
            name = last.place[3][1]
            field = {tree.Set: "value", tree.Do: "value", tree.If: "test", tree.Switch: "value", tree.Return: "value"}[type(statement)]
            value = getattr(statement, field)
            leaves = [] if value is None else [part for part in v.walk(value) if part[0] == "leaf"]
            found = [part for part in leaves if part[3] == ("local", name)]
            # (what is called with it starts after it)
            other = [part for part in leaves if part[3] != ("local", name) and not (
                part[3][0] == "call" and found and any(inner is found[0] for inner in v.walk(part)))]
            by_place = {part[3][1] for part in v.walk(last.value) if part[0] == "leaf" and part[3][0] == "ref"}
            if type(statement) is tree.Set:
                other += [part for part in v.walk(statement.place) if part[0] == "leaf" and part is not statement.place]
            # (nothing else is read there that the call could change)
            if len(found) == 1 and all(part[3][0] in ("local", "ref") and part[3][1] not in by_place for part in other) \
                    and not any(part[0] in ("land", "lor", "select") for part in v.walk(value)):
                setattr(statement, field, v.simple(v.replace(value, lambda part: last.value if part == found[0] else None)))
                out[-1] = statement
                count += 1
                continue
        out.append(statement)
    body[:] = out
    return count


def branches(body):
    """An empty branch goes; what comes after one that leaves is no 'else' of it"""
    changed = False
    out = []
    for statement in body:
        for block in inner_blocks(statement):
            changed |= branches(block)
        if type(statement) is tree.Set and statement.value == statement.place:
            changed = True
            continue
        if type(statement) is tree.If:
            if statement.no is not None and not statement.no:
                statement.no, changed = None, True
            if not statement.yes and statement.no:
                statement.test, statement.yes, statement.no, changed = v.negated(statement.test), statement.no, None, True
            if not statement.yes and statement.no is None:
                changed = True
                if v.pure(statement.test):
                    continue
                out.append(statement)
                continue
            if statement.no and leaves(statement.no) and not leaves(statement.yes):
                # (the way out first)
                statement.test, statement.yes, statement.no, changed = v.negated(statement.test), statement.no, statement.yes, True
            if statement.no and leaves(statement.yes):
                out.append(statement)
                out += statement.no
                statement.no, changed = None, True
                continue
        out.append(statement)
    body[:] = out
    return changed


def leaves(body):
    return bool(body) and type(body[-1]) in LEAVES


def early(body):
    """A function whose last statement is a long 'if' comes back where there is nothing to do, and goes on"""
    while body:
        while type(body[-1]) is tree.Return and body[-1].value is None:
            del body[-1]
            if not body:
                return
        last = body[-1]
        if type(last) is not tree.If or last.no is not None and size(last.no) > 3 and size(last.yes) > 3:
            return
        if last.no is None:
            if size(last.yes) < 4:
                return
            body[-1:] = [tree.If(v.negated(last.test), [tree.Return(None)], None)] + last.yes
        elif size(last.yes) <= 3 < size(last.no):
            body[-1:] = [tree.If(last.test, last.yes + ([] if leaves(last.yes) else [tree.Return(None)]), None)] + last.no
        elif size(last.no) <= 3 < size(last.yes):
            body[-1:] = [tree.If(v.negated(last.test), last.no + ([] if leaves(last.no) else [tree.Return(None)]), None)] + last.yes
        else:
            return


def size(body):
    return sum(1 + sum(size(block) for block in inner_blocks(statement)) for statement in body)


def ends(body):
    """No 'return;' where the function ends anyway"""
    while body and type(body[-1]) is tree.Return and body[-1].value is None:
        del body[-1]
    if body and type(body[-1]) is tree.If:
        ends(body[-1].yes)
        if body[-1].no:
            ends(body[-1].no)


def calls_that_end(body, no_return):
    """In a switch, a call that never comes back is followed by a break all the same"""
    for statement in body:
        for block in inner_blocks(statement):
            calls_that_end(block, no_return)
        if type(statement) is tree.Switch:
            for _, block in statement.cases:
                last = block[-1] if block else None
                if type(last) is tree.Do and last.value[0] == "leaf" and last.value[3][0] == "call" and last.value[3][1] in no_return:
                    block.append(tree.Break())
