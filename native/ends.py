"""
Name:        ends.py
Description: the functions that never come back, and what is written after what never does
Version:     0.1.0
Created:     24-12-2026
Modified:    24-12-2026
Author:      Sebastian Toyos
"""
from . import tree, value as v
from .flow import Flow
from .program import inner_blocks


def no_way_back(program):
    """Finds the functions no way through comes to the end of, and leaves out what follows a call to one of them"""
    known = set(program.no_return)
    program.no_return = known | set(program.functions)          # (all of them, less the ones that are seen to come back)
    while True:
        back = set()
        for name in program.no_return - known:
            flow = Flow(program.functions[name])
            if flow.end.index in flow.there():
                back.add(name)
        if not back:
            break
        program.no_return = program.no_return - back
    found = program.no_return - known
    for function in program.functions.values():
        last = Flow(function)
        there = {id(last.points[index].statement) for index in last.there()}
        cut(function, function.body, there)
        if function.name in program.no_return:
            function.type = tree.Type("void", 0)
    program.sign()
    return found


def cut(function, body, there):
    """Leaves out of 'body' the statements that nothing comes to; whether a way goes on after it"""
    kept = []
    for statement in body:
        if type(statement) in (tree.Set, tree.Do, tree.Return) and id(statement) not in there:
            continue
        kept.append(statement)
        for block in inner_blocks(statement):
            cut(function, block, there)
        if type(statement) is tree.Return and statement.value is not None and never(function, statement.value):
            calls = [part for part in v.walk(statement.value) if part[0] == "leaf" and part[3][0] == "call"]
            kept[-1] = tree.Do(calls[0])
        if type(statement) in (tree.Set, tree.Do, tree.Return) and statement.value is not None and never(function, statement.value):
            # (what follows in the same block, nothing comes to; a switch's next case is another block)
            break
    body[:] = kept


def never(function, value):
    return any(part[0] == "leaf" and part[3][0] == "call" and part[3][1] in function.program.no_return for part in v.walk(value))
