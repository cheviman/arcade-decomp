# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        blocks.py
Description: the 053248's block instructions (BMOVE, BSET, BSETW) as one operation each, and the clears made of a copy
Version:     0.1.0
Created:     29-12-2026
Modified:    29-12-2026
Author:      Sebastian Toyos

BMOVE copies U bytes from Y on to X on, BSET writes A into U bytes from X on, BSETW writes D into U words from X on:
one step after another, up. The IR has each as an effect with the first place(s), the value and the count, and the
registers as the loop leaves them after it (X and Y past the last byte, U at 0):

    copy_bytes(to, from, count)     fill_bytes(to, value, count)     fill_words(to, value, count)

The program clears a stretch of memory by clearing its first byte and copying it onto the next, that one onto the one
after, and so on (CLR ,X; LEAY ,X; LEAX 1,X; LDU #n-1; BMOVE). filled() makes that store and that copy the fill of n
bytes they are: the same bytes written with the same value in the same order.
"""
from v60 import ir

COPY, FILL, FILL_WORDS = "copy_bytes", "fill_bytes", "fill_words"
NAMES = (COPY, FILL, FILL_WORDS)


def statements(name, x, y, u, value):
    """The statements of one of the instructions; 'x', 'y', 'u': the registers' numbers, 'value': what a fill writes"""
    to, count = ir.Reg(x, 16), ir.Reg(u, 16)
    if name == COPY:
        source = ir.Reg(y, 16)
        made = [ir.Effect(COPY, (to, source, count)), ir.SetReg(y, ir.op("add", (source, count), 16))]
    else:
        made = [ir.Effect(name, (to, value, count))]
    moved = ir.op("shl", (count, ir.const(1, 16)), 16) if name == FILL_WORDS else count
    return made + [ir.SetReg(x, ir.op("add", (to, moved), 16)), ir.SetReg(u, ir.const(0, 16))]


class Places:
    """Where the registers and the temporaries of a block point, each as (what it started from, how many bytes on)"""

    def __init__(self):
        self.held, self.unknown = {}, 0

    def new(self):
        self.unknown += 1
        return ("unknown", self.unknown), 0

    def of(self, node):
        if isinstance(node, ir.Const):
            return "constant", node.value & 0xFFFF
        if isinstance(node, (ir.Reg, ir.Temp)):
            key = ("r", node.index) if isinstance(node, ir.Reg) else ("t", node.name)
            if key not in self.held:
                self.held[key] = self.new()
            return self.held[key]
        if isinstance(node, ir.Op) and node.name in ("add", "sub") and node.bits == 16 \
                and isinstance(node.args[1], ir.Const):
            start, offset = self.of(node.args[0])
            step = node.args[1].value
            return start, offset + (step if node.name == "add" else -step) & 0xFFFF
        return self.new()

    def step(self, statement):
        if isinstance(statement, ir.SetReg):
            place = self.of(statement.value)
            if statement.index in (0, 1, 8):        # (A and B are halves of D)
                for index in (0, 1, 8):
                    self.held[("r", index)] = self.new()
            self.held[("r", statement.index)] = place
        elif isinstance(statement, ir.SetTemp):
            self.held[("t", statement.temp.name)] = self.of(statement.value)
        elif isinstance(statement, (ir.Call, ir.Effect)):
            self.held = {}


def reads_memory(statement):
    return any(isinstance(node, ir.Load) for expression in ir.statement_expressions(statement)
               for node in ir.walk(expression))


def filled(function):
    """Makes each copy of a byte just written onto the ones after it the fill it is; how many"""
    made = 0
    for block in function.blocks.values():
        places, written, out = Places(), None, []       # (written: the last byte stored a constant, and where)
        for statement in block.statements:
            if isinstance(statement, ir.Effect) and statement.name == COPY and written is not None:
                to, source, count = statement.args
                start, offset = places.of(source)
                if written[1] == (start, offset) and places.of(to) == (start, offset + 1 & 0xFFFF):
                    del out[next(index for index, each in enumerate(out) if each is written[0])]
                    more = ir.const(count.value + 1, 32) if isinstance(count, ir.Const) else \
                        ir.op("add", (ir.zext(count, 32), ir.const(1, 32)), 32)
                    fill = ir.Effect(FILL, (source, written[0].value, more))
                    for name, value in vars(statement).items():
                        if name not in ("name", "args"):
                            setattr(fill, name, value)
                    statement, made = fill, made + 1
            if isinstance(statement, ir.Store):
                written = (statement, places.of(statement.address)) \
                    if statement.bits == 8 and isinstance(statement.value, ir.Const) else None
            elif isinstance(statement, (ir.Call, ir.Effect)) or reads_memory(statement):
                written = None
            places.step(statement)
            out.append(statement)
        block.statements = out
    return made
