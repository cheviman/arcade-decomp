"""
Name:        settled.py
Description: what a function finds in a parameter, where the program's data says it and its code does not
Version:     0.1.0
Created:     24-12-2026
Modified:    24-12-2026
Author:      Sebastian Toyos

A routine of the original can read a register that no caller sets for it on some way that the program's data never takes,
or that every caller leaves with the same thing. The profile says which ({(function, parameter): the C of what is there, or
None for what is never read}), and each one is to be proved with the data. It says as well what a call leaves in the
caller's variables where the original has the called one's leftovers there ({(function, called): {parameter: what}}).
"""
from . import tree, value as v
from .program import inner_blocks


def settle(program, known):
    """Says at the start of each function in 'known' what its parameter has"""
    for (name, param), said in known.items():
        function = program.functions[name]
        kind = next(kind for kind, one in function.params if one == param)
        key = ("deref" if kind.stars else "local", param)
        bits, signed = function.locals["*" * bool(kind.stars) + param]
        value = v.number(0, bits)
        if type(said) is int:
            value = v.number(said, bits)
        elif said is not None:
            place, narrow = said                # (a variable of the program, read as so many bits, with its sign or not)
            width = program.symbols.names[place].bits
            value = v.leaf(width, False, ("global", place))
            value = (v.sext if narrow == "signed" else v.zext)(value, bits)
        function.body.insert(0, tree.Set("=", v.leaf(bits, signed, key), value))
    program._reads_first.clear()
    program.sign()


def comes_back(program, known):
    """Says what the functions in 'known' have in their variables after a call: {(function, called): {parameter: a variable
    of the program, or None for what it had before}}"""
    for (name, called), after in known.items():
        function = program.functions[name]
        found = after_call(function, function.body, called, after, program)
        if found != 1:
            raise SyntaxError(f"{name}: {found} calls to {called}")
    program._reads_first.clear()


def after_call(function, body, called, after, program):
    found = 0
    for index, statement in reversed(list(enumerate(body))):
        if type(statement) is tree.Do and statement.value[3][:2] == ("call", called):
            before, then, value = [], [], statement.value
            for param, place in after.items():
                bits, signed = function.locals["*" + param]
                held = v.leaf(bits, signed, ("deref", param))
                if place:
                    then.append(tree.Set("=", held, v.leaf(bits, False, ("global", place))))
                    continue
                own = f"own_{param}"
                function.locals[own] = (bits, signed)
                before.append(tree.Set("=", v.leaf(bits, signed, ("local", own)), held))
                kids = tuple(v.leaf(32, False, ("ref", own)) if kid[3:4] == (("local", param),) else kid for kid in value[4])
                if kids == value[4]:
                    raise SyntaxError(f"{called} is not given {param}")
                value = value[:4] + (kids,)
            statement.value = value
            body[index:index + 1] = [*before, statement, *then]
            found += 1
            continue
        for block in inner_blocks(statement):
            found += after_call(function, block, called, after, program)
    return found
