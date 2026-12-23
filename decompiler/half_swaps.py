# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        half_swaps.py
Description: a register whose halves are exchanged to use the high one, and exchanged back, read as it is
Version:     0.1.0
Created:     23-12-2026
Modified:    23-12-2026
Author:      Sebastian Toyos

The 68000 has no way to use the high half of a data register but to exchange the halves: "swap D3", something with D3's
low word, "swap D3". Where both are in one block and nothing in between writes the register, the register never
changes: what is read in between is the high half, and the two exchanges go (their flags stay).
"""
from . import expressions
from v60 import ir


def halves(node):
    """The value 'node' is with its halves exchanged ((x << 16) | (x >> 16)), or None"""
    if not (isinstance(node, ir.Op) and node.name == "or" and node.bits == 32 and len(node.args) == 2):
        return None
    left, right = node.args
    if all(isinstance(part, ir.Op) and part.name == name and isinstance(part.args[1], ir.Const) and part.args[1].value == 16
           for part, name in ((left, "shl"), (right, "shr"))) and left.args[0] == right.args[0]:
        return left.args[0]
    return None


def exchanged(value):
    return ir.op("or", (ir.op("shl", (value, ir.const(16, 8)), 32), ir.op("shr", (value, ir.const(16, 8)), 32)), 32)


def shorter(node):
    """What reads one half of an exchanged value reads the other half of the value; exchanged twice, the value"""
    twice = halves(node)
    if twice is not None and halves(twice) is not None:
        return halves(twice)
    if isinstance(node, ir.Op) and node.name == "trunc" and node.bits <= 16 and halves(node.args[0]) is not None:
        return ir.trunc(ir.op("shr", (halves(node.args[0]), ir.const(16, 8)), 32), node.bits)
    return None


def settle(function, writes):
    """Takes the pairs of exchanges out of 'function'; 'writes(statement)' is the registers a call or an effect may
    write. How many"""
    return sum(settle_block(block, writes) for block in function.blocks.values())


def forget(temps, register):
    """The temporaries worked out from 'register' say nothing of what it holds once it is written"""
    for name in [name for name, value in temps.items() if ir.Reg(register) in ir.walk(value)]:
        del temps[name]


def settle_block(block, writes):
    done = 0
    while True:
        temps, waiting, pair = {}, {}, None    # waiting: {register: where its halves were exchanged}
        for position, statement in enumerate(block.statements):
            if isinstance(statement, ir.SetTemp):
                # (with the registers it copies in place of their temporaries)
                temps[statement.temp.name] = ir.rebuild(statement.value, lambda node: temps.get(node.name) if isinstance(
                    node, ir.Temp) and isinstance(temps.get(node.name), ir.Reg) else None)
            elif isinstance(statement, ir.SetReg):
                value = statement.value
                if isinstance(value, ir.Temp):
                    value = temps.get(value.name)
                forget(temps, statement.index)
                own = halves(value) if value is not None else None
                if own == ir.Reg(statement.index):
                    if statement.index in waiting:
                        pair = waiting[statement.index], position, statement.index
                        break
                    waiting[statement.index] = position
                else:
                    waiting.pop(statement.index, None)
            elif isinstance(statement, (ir.Call, ir.Effect)):
                for register in writes(statement):
                    waiting.pop(register, None)
                    forget(temps, register)
        if pair is None:
            return done
        first, last, register = pair
        whole = exchanged(ir.Reg(register))

        def change(node):
            return whole if node == ir.Reg(register) else None
        for statement in block.statements[first + 1:last]:
            ir.map_statement(statement, change)
            ir.map_statement(statement, shorter)
            ir.map_statement(statement, expressions.simplify_node)
        del block.statements[last], block.statements[first]
        done += 1
