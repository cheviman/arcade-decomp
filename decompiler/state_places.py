"""
Name:        state_places.py
Description: the pointers a call takes to records or values of the program's data kinds that can only be places of
             the game's state (memory.STATE_PLACES) or of the board's memories (memory.BOARD_KIN)
Version:     0.1.0
Created:     01-12-2026
Modified:    01-12-2026
Author:      Sebastian Toyos

A function that takes a pointer to a record of the program's data (OutRunners' draw_text, its text record) is also
given one that an object keeps in its own bytes, as a number: the object's address and how far into it the record
is. rom_pointer() makes a pointer of either, the program's data or the state; where every value the argument can
have is a register the program shares that points at a record of the state (pointers.CONTEXT_KINDS), with a constant
that stays inside the record, and the function leaves that register alone, there is no data to look for, and the C
says so: pointer_to().

A function that takes a pointer to values of the program's data may be given the same values in a memory of the
board's (bookkeeping_copy's source, the bookkeeping or its backup in the RAM the sound program shares). Where every
value the argument can have is a constant there, the C gives the pointer that it reads that memory with everywhere:
the macro of the kind that memory.BOARD_KIN says, BOOKKEEPING_HALFWORDS(source).
"""
from v60 import ir

from . import memory
from . import pointers

FROM_DATA = "rom_pointer("


def in_state(writer, index):
    """Whether every value register 'index' can have at the statement being written is a place of such a record."""
    definitions = writer.vars.implicit.get((id(writer.current), index), ())
    for definition in definitions:
        statement = writer.vars.statement_of(definition[1]) if definition[0] == "def" else None
        value = statement.value if isinstance(statement, ir.SetReg) else None
        while isinstance(value, ir.Op) and value.name in ("zext", "fits", "trunc") and value.bits >= 32:
            value = value.args[0]
        offset = ir.Const(0)
        if isinstance(value, ir.Op) and value.name == "add":
            value, offset = value.args
        if not isinstance(value, ir.Reg) or not isinstance(offset, ir.Const) or value.index not in pointers.CONTEXT_KINDS:
            return False
        struct, at = pointers.CONTEXT_KINDS[value.index]
        if not 0 <= at + offset.value < pointers.STRUCTS[struct] \
                or any(isinstance(each, ir.SetReg) and each.index == value.index
                       for block in writer.function.blocks.values() for each in block.statements):
            return False
    return bool(definitions)


def in_board(writer, index):
    """Whether every value register 'index' can have at the statement being written is a constant place of a memory of
    the board's that the code uses as plain memory."""
    definitions = writer.vars.implicit.get((id(writer.current), index), ())
    for definition in definitions:
        statement = writer.vars.statement_of(definition[1]) if definition[0] == "def" else None
        if not isinstance(statement, ir.SetReg) or not isinstance(statement.value, ir.Const) \
                or not memory.plain_hardware(statement.value.value & 0xFFFFFF):
            return False
    return bool(definitions)


def argument(writer, text, index, struct):
    """'text', the C of the pointer to a 'struct' that the call being written takes from register 'index'."""
    if not text.startswith(FROM_DATA):
        return text
    if memory.STATE_PLACES and in_state(writer, index):
        return "pointer_to(" + text[len(FROM_DATA):]
    kind = memory.BOARD_KIN.get(struct)
    if kind is not None:
        if kind not in pointers.BOARD_STRUCTS or struct not in pointers.ROM_STRUCTS \
                or pointers.ELEMENTS.get(kind) != pointers.ELEMENTS.get(struct, ""):
            raise SystemExit(f"BOARD_KIN: {kind} is not the board's values as {struct}'s, the program's, are")
        if not in_board(writer, index):
            raise SystemExit(f"BOARD_KIN: {writer.function.name} gives {struct} a place that is no constant of the board's")
        return f"{kind.upper()}({text[len(FROM_DATA):]}"
    return text
