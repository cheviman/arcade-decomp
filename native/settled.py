"""
Name:        settled.py
Description: what a function finds in a parameter, where the program's data says it and its code does not
Version:     0.1.0
Created:     24-12-2026
Modified:    24-12-2026
Author:      Sebastian Toyos

A routine of the original can read a register that no caller sets for it on some way that the program's data never takes,
or that every caller leaves with the same thing. The profile says which ({(function, parameter): the C of what is there, or
None for what is never read}), and each one is to be proved with the data. It says as well what no data asks for
({(function, called)}): nothing is read after a call that no data makes.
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


def ends_with(program, last):
    """Comes back from each function in 'last' after its call to the other one"""
    for name, called in last:
        found = end(program.functions[name].body, called)
        if found != 1:
            raise SyntaxError(f"{name}: {found} calls to {called}")
    program._reads_first.clear()


def end(body, called):
    found = 0
    for index, statement in enumerate(body):
        if type(statement) is tree.Do and statement.value[3][:2] == ("call", called):
            body[index + 1:] = [tree.Return(None)]
            return found + 1
        for block in inner_blocks(statement):
            found += end(block, called)
    return found
