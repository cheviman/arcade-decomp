# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        register_values.py
Description: a pointer that steps through a record steps once, and a value worked out for a register is the register's
Version:     0.1.0
Created:     23-12-2026
Modified:    23-12-2026
Author:      Sebastian Toyos

Two things of a processor with (A0)+ and with instructions that set the flags from what they write:

  late_steps   "move.l (A5)+, (A2)+" five times is five values the C has to keep before each step (t = a5; a5 += 4;
               ... t). In a block, the steps of an address register wait for its end: what is read or written meanwhile is
               at the register plus how far it has gone, and the register steps once.
  own_values   "subq.w #1, D1" and a branch on the result: t = d1 - 1; d1 = t; if (t != 0). Where the register still
               holds it, what uses the value uses the register: d1 -= 1; if (d1 != 0).

Neither changes a value anything reads, nor the order of the memory's reads and writes.
"""
from v60 import ir

from . import cpu
from . import expressions


def stepped(value, register, distance):
    """How far 'value' is from the register (an int), or None: the register, or it plus a constant"""
    if value == ir.Reg(register):
        return distance
    if isinstance(value, ir.Op) and value.name == "add" and value.args[0] == ir.Reg(register) \
            and isinstance(value.args[1], ir.Const):
        return distance + value.args[1].value & 0xFFFFFFFF
    return None


def late_steps(function, registers):
    """The steps of the address 'registers' put off to the end of each block. How many it took away"""
    return sum(late_steps_block(block, registers) for block in function.blocks.values())


def late_steps_block(block, registers):
    ahead, origins, done = {}, {}, 0    # ahead: {register: how far it should be past what it holds}
    statements = []

    def shift(node):
        if isinstance(node, ir.Reg) and ahead.get(node.index):
            return ir.op("add", (node, ir.const(ahead[node.index])), 32)
        return None

    def step(only=None):
        for register in sorted(ahead):
            if (only is None or register == only) and ahead[register]:
                made = ir.SetReg(register, ir.op("add", (ir.Reg(register), ir.const(ahead[register])), 32))
                made.origin = origins[register]
                statements.append(made)
                ahead[register] = 0

    for statement in block.statements:
        if isinstance(statement, ir.SetReg) and statement.index in registers and hasattr(statement, "origin"):
            distance = stepped(statement.value, statement.index, ahead.get(statement.index, 0))
            if distance is not None:
                done += bool(ahead.get(statement.index))
                ahead[statement.index] = distance
                origins[statement.index] = statement.origin
                continue
        if isinstance(statement, (ir.Call, ir.Effect)):
            step()
        if any(ahead.values()):
            ir.map_statement(statement, shift)
            ir.map_statement(statement, expressions.simplify_node)
        if isinstance(statement, ir.SetReg):
            ahead.pop(statement.index, None)
        statements.append(statement)
    step()
    block.statements = statements
    return done


def holds(value, register, temp):
    """True if a register set to 'value' has the temporary in its low bits: all of it, or the rest as it was"""
    if value == temp:
        return True
    if isinstance(value, ir.Op) and value.name in ("zext", "sext") and value.args[0] == temp:
        return True
    if isinstance(value, ir.Op) and value.name == "or" and value.bits == 32 and len(value.args) == 2:
        kept, low = value.args
        return low == ir.zext(temp, 32) and kept == ir.op("and", (ir.Reg(register), ir.const(
            0xFFFFFFFF & ~((1 << temp.bits) - 1))), 32)
    return False


def mentions(statement, wanted):
    return any(node == wanted for value in ir.statement_expressions(statement) for node in ir.walk(value))


def own_values(function):
    """The temporaries a register takes, read from the register after it does. How many"""
    done = 0
    for block in function.blocks.values():
        position = 0
        while position < len(block.statements):
            done += own_value(function, block, position)
            position += 1
    return done


def own_value(function, block, position):
    statement = block.statements[position]
    if not isinstance(statement, ir.SetReg):
        return False
    register = statement.index
    made = next((index for index in range(position - 1, -1, -1) if isinstance(block.statements[index], ir.SetTemp)
                 and holds(statement.value, register, block.statements[index].temp)), None)
    if made is None:
        return False
    temp = block.statements[made].temp
    if temp.bits > 32:
        return False
    between = block.statements[made + 1:position]
    if any(isinstance(other, (ir.Call, ir.Effect)) or mentions(other, ir.Reg(register))
           or isinstance(other, ir.SetReg) and other.index == register for other in between):
        return False
    # how far the register holds it: to the next write of it, or a call or an effect that may write it
    rest = block.statements[position + 1:]
    last = next((index for index, other in enumerate(rest) if isinstance(other, (ir.Call, ir.Effect))
                 or isinstance(other, ir.SetReg) and other.index == register), len(rest))
    reach = last + 1 if last < len(rest) and isinstance(rest[last], ir.SetReg) else last
    users = [other for other in between + rest[:reach] if mentions(other, temp)]
    ends = last == len(rest) and mentions(block.end, temp)
    if not users and not ends:
        return False
    everywhere = sum(mentions(other, temp) for one in function.blocks.values() for other in one.statements + [one.end])
    if everywhere != len(users) + bool(ends) + 1:
        return False    # (used where the register holds something else)
    held = ir.trunc(ir.Reg(register), temp.bits)

    def change(node):
        return held if node == temp else None
    for user in users + [block.end] * bool(ends):
        ir.map_statement(user, change)
        ir.map_statement(user, expressions.simplify_node)
    value = block.statements[made].value
    ir.map_statement(statement, lambda node: value if node == temp else None)
    ir.map_statement(statement, expressions.simplify_node)
    del block.statements[position]
    block.statements[made] = statement
    return True
