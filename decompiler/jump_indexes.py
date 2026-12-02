"""
Name:        jump_indexes.py
Description: a jump (or a call) on a code address read out of a table, with the table's index kept in a register of
             its own in place of the address (memory.JUMP_INDEXES)
Version:     0.1.0
Created:     01-12-2026
Modified:    01-12-2026
Author:      Sebastian Toyos

The code reads a routine's address out of a table by an index, and jumps to it (or calls it), in the same block
(OutRunners' init_screen) or a later one (draw_object, which tests the sprite list for room in between). The C's
switch is on the index, but the address stays in the register where a way out of the function goes before the
register is set again, so the C reads the table for a number nothing needs. rewrite() keeps the index in a register
the function does not use, reads the table where the jump is, and lets the register keep what it held before: no code
address is left in the C. That no caller reads the register after those ways out is the profile's word.

It is done on the code as it was lifted, where each instruction's temporaries are still its own, before the data
flow. The register is set by an instruction before the one that reads the table, in its block (from what it held,
too, which it goes on holding: init_screen's command, whose bits are the index the other way round), and the jump
is the one place that reads the address, before anything sets the register again; the jump's block has the read's as its
one way in, or is the same block. Anything else stops the decompile.
"""
from v60 import ir

from . import memory
from . import signatures


def stop(name, reason):
    raise SystemExit(f"JUMP_INDEXES: {name}: {reason}")


def uses(expression, register):
    return any(isinstance(node, ir.Reg) and node.index == register for node in ir.walk(expression))


def reads(statement, register):
    return any(uses(expression, register) for expression in ir.statement_expressions(statement))


def whole(statements, at, expression):
    """'expression', of statement number 'at', with the temporaries its instruction worked out before it."""
    origin = getattr(statements[at], "origin", None)
    for statement in reversed(statements[:at]):
        if getattr(statement, "origin", None) != origin or not isinstance(statement, (ir.SetTemp, ir.SetFlag)):
            break    # (another instruction's, or one that may change what the temporaries before it read)
        if isinstance(statement, ir.SetTemp):
            expression = ir.rebuild(expression, lambda node, setting=statement:
                                    setting.value if node == setting.temp else None)
    return expression


def readers(function, block, after, register):
    """[(block, its statement's number)] of those that read what 'register' holds after statement number 'after' of
    'block', in its way."""
    found, seen, pending = [], set(), [(block, after + 1)]
    while pending:
        current, start = pending.pop()
        statements = current.statements + [current.end]
        for at in range(start, len(statements)):
            if reads(statements[at], register):
                found.append((current, at))
            if isinstance(statements[at], ir.SetReg) and statements[at].index == register:
                break
        else:
            for label in current.successors():
                if label not in seen:
                    seen.add(label)
                    pending.append((function.blocks[label], 0))
    return found


def jump_on(block, at, register):
    """The call or the jump of the instruction whose statement number 'at' of 'block' reads 'register', where it goes
    to what the register holds; None for any other."""
    statements = block.statements + [block.end]
    for number in range(at, len(statements)):
        holder = statements[number]
        if getattr(holder, "origin", None) != getattr(statements[at], "origin", None):
            break
        if isinstance(holder, (ir.Call, ir.Switch)) and holder.address is not None:
            return holder if whole(statements, number, holder.address) == ir.Reg(register) else None
    return None


def rewrite(built, names):
    """The tables read where the jumps are, by indexes in registers of their own, for each of memory.JUMP_INDEXES."""
    for name, (spot, other) in sorted(memory.JUMP_INDEXES.items()):
        function = next((function for entry, function in built.items() if names.get(entry) == name), None)
        if function is None or other in signatures.CONTEXT:
            stop(name, f"no function, or R{other} is one the program shares")
        if getattr(function, "jump_index", False):
            continue    # (analyse_after_stack runs again where it finds more code)
        blocks = list(function.blocks.values())
        if any(isinstance(statement, ir.SetReg) and statement.index == other or reads(statement, other)
               for block in blocks for statement in block.statements + [block.end]):
            stop(name, f"it uses R{other}")
        settings = [(block, at) for block in blocks for at, statement in enumerate(block.statements)
                    if isinstance(statement, ir.SetReg) and getattr(statement, "origin", None) == spot]
        if len(settings) != 1:
            stop(name, f"{spot:06X} does not set one register")
        (block, at), = settings
        register = block.statements[at].index
        load = whole(block.statements, at, block.statements[at].value)
        address = load.address if isinstance(load, ir.Load) and load.bits == 32 else None
        if not isinstance(address, ir.Op) or address.name != "add" or not uses(address, register) \
                or not any(isinstance(arg, ir.Const) and memory.program_rom(arg.value & 0xFFFFFF) for arg in address.args):
            stop(name, f"{spot:06X} reads no table of the program's by what R{register} holds")
        first = next((index for index in range(at - 1, -1, -1) if isinstance(block.statements[index], ir.SetReg)
                      and block.statements[index].index == register), None)
        if first is None:
            stop(name, f"nothing before {spot:06X} in its block sets R{register}")
        found = readers(function, block, at, register)
        holder = jump_on(*found[0], register) if len(found) == 1 else None
        if holder is None:
            stop(name, f"what R{register} holds after {spot:06X} is not read by one jump or call to it alone")
        (where, place), = found
        if where is not block and [each for each in blocks if where.label in each.successors()] != [block]:
            stop(name, "the jump has another way in")

        def renamed(node, register=register, other=other):
            return ir.Reg(other, node.bits) if isinstance(node, ir.Reg) and node.index == register else None

        holder.address = ir.rebuild(load, renamed)
        block.statements[first].index = other
        for statement in block.statements[first + 1:at]:
            ir.map_statement(statement, renamed)
        # (what is left of the two instructions: the jump's temporary for the address, and the table's read)
        if place < len(where.statements) and isinstance(where.statements[place], ir.SetTemp):
            del where.statements[place]
        block.statements[:] = [statement for statement in block.statements
                               if getattr(statement, "origin", None) != spot]
        function.jump_index = True
