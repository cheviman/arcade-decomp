"""
Name:        results.py
Description: a function with one result gives it back as its value, in the place of writing it where a pointer says
Version:     0.1.0
Created:     24-12-2026
Modified:    24-12-2026
Author:      Sebastian Toyos

What the result had before the call is a parameter of its own, for a function that reads it or that may leave it as it was.
"""
from . import tree, value as v
from .flow import Flow
from .program import change_values, inner_blocks, statements, values
from .webs import forward, own_names


def give_back(program):
    """Changes the functions of one result, and the calls to them; gives how many they are"""
    turned = {}                                 # a function -> (its place among the parameters, the parameter's kind, read or not)
    for name, function in program.functions.items():
        pointers = [index for index, (kind, _) in enumerate(function.params) if kind.stars]
        if len(pointers) == 1 and function.type.name == "void" and not function.type.stars \
                and name not in program.entries and name not in program.no_return:
            kind, param = function.params[pointers[0]]
            read = param in program.reads_first(function) or param in program.keeps(function)
            turned[name] = pointers[0], kind, param, read
    mine = {}
    open_ends = {name: falls(program.functions[name]) for name in turned}
    for name, function in program.functions.items():
        if name in turned:
            mine[name] = result(function, *turned[name], open_ends[name])
        for block in blocks(function.body):
            block[:] = [call(program, statement, turned) for statement in block]
    program._reads_first.clear()
    program.sign()
    for name, one in mine.items():
        tidy(program.functions[name], one)
    return len(turned)


def tidy(function, name):
    """The result's variable was the register all along: each use of it that shares nothing with the others is one of its own"""
    names = own_names(function, only={name})
    forward(function, names, lambda value: value[0] == "c" or value[0] == "leaf" and value[3][0] == "local")
    for block in blocks(function.body):
        # (what is given back is said where it is given back)
        for at, (one, last) in enumerate(zip(block, block[1:])):
            if type(last) is tree.Return and type(one) is tree.Set and one.place == last.value and one.place[3][1] in names:
                last.value = one.value
                del block[at]
                break


def blocks(body):
    yield body
    for statement in body:
        for block in inner_blocks(statement):
            yield from blocks(block)


def falls(function):
    """Whether a way comes to the end of the body without a return"""
    flow = Flow(function)
    there = flow.there()
    return any(point.index in there and not (point.kind == "do" and type(point.statement) is tree.Return) for point in flow.end.before)


def result(function, index, kind, param, read, open_end):
    """The function's own side: what it wrote where the pointer said is a variable, given back at each end"""
    plain = param.removeprefix("p_")
    name, number = plain, 2
    while name in function.locals:
        name, number = f"{plain}_{number}", number + 1
    bits, signed = function.locals[name] = function.locals.pop("*" + param)
    function.locals.pop(param)
    mine = v.leaf(bits, signed, ("local", name))

    def change(part):
        if part[0] == "leaf" and part[3] == ("deref", param):
            return mine
        if part[0] == "leaf" and part[3] == ("local", param):    # (the pointer, handed on)
            return v.leaf(32, False, ("ref", name))
        return None
    for statement in statements(function.body):
        change_values(statement, lambda value: v.replace(value, change))
        if type(statement) is tree.Set and statement.place[3] == ("deref", param):
            statement.place = mine
        if type(statement) is tree.Return:
            statement.value = mine
    if open_end:
        function.body.append(tree.Return(mine))
    function.type = tree.Type(kind.name, 0)
    if read:
        function.params[index] = tree.Type(kind.name, 0), name
    else:
        del function.params[index]
    return name


def call(program, statement, turned):
    """A call to one that gives its result back now: x = f(x), or x = f()"""
    if type(statement) is not tree.Do or statement.value[3][0] != "call" or statement.value[3][1] not in turned:
        return statement
    index, kind, param, read = turned[statement.value[3][1]]
    kids = list(statement.value[4])
    bits, signed = v.WIDTHS[kind.name]
    kid = kids[index]
    place = v.leaf(bits, signed, ("local" if kid[3][0] == "ref" else "deref", kid[3][1]))
    if read:
        kids[index] = place
    else:
        del kids[index]
    return tree.Set("=", place, v.leaf(bits, signed, statement.value[3], *kids))


# ======== several results ========

def work_apart(program, most=3):
    """A function that works with its result, more than it writes it, does it in a variable of its own, and gives it at the
    end; not one with more than 'most' ends. Gives how many results"""
    count = 0
    for function in program.functions.values():
        if function.name in program.no_return:
            continue
        ends = [statement for statement in statements(function.body) if type(statement) is tree.Return]
        if len(ends) + falls(function) > most:
            continue
        for kind, param in list(function.params):
            if kind.stars and reads(function, param) > 1:
                variable(program, function, param)
                count += 1
    program._reads_first.clear()
    program.sign()
    return count


def reads(function, param):
    """How many statements read what the pointer points to, less the ones that only take it a step on"""
    count = 0
    for statement in statements(function.body):
        found = [part for value in values(statement) for part in v.walk(value) if part[0] == "leaf" and part[3] == ("deref", param)]
        step = type(statement) is tree.Set and statement.place[3] == ("deref", param) and statement.value[0] in ("add", "sub") \
            and statement.value[2] == statement.place and statement.value[3][0] == "c"
        count += bool(found) and not step
    return count


def variable(program, function, param):
    plain = param.removeprefix("p_")
    name, number = plain, 2
    while name in function.locals:
        name, number = f"{plain}_{number}", number + 1
    bits, signed = function.locals[name] = function.locals["*" + param]
    mine, given = v.leaf(bits, signed, ("local", name)), v.leaf(bits, signed, ("deref", param))
    read = param in program.reads_first(function) or param in program.keeps(function)
    open_end = falls(function)

    def change(part):
        if part[0] == "leaf" and part[3] == ("deref", param):
            return mine
        if part[0] == "leaf" and part[3] == ("local", param):
            return v.leaf(32, False, ("ref", name))
        return None
    for statement in statements(function.body):
        change_values(statement, lambda value: v.replace(value, change))
        if type(statement) is tree.Set and statement.place[3] == ("deref", param):
            statement.place = mine
    for block in list(blocks(function.body)):
        block[:] = [one for statement in block
                    for one in ([tree.Set("=", given, mine), statement] if type(statement) is tree.Return else [statement])]
    if open_end:
        function.body.append(tree.Set("=", given, mine))
    if read:
        function.body.insert(0, tree.Set("=", mine, given))
    program._reads_first.clear()
    names = own_names(function, only={name})
    forward(function, names, lambda value: value[0] == "c" or value[0] == "leaf" and value[3][0] == "local")
