# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        byte_walks.py
Description: the sound program's byte loop over an array of 16-bit values of its state, as a byte offset into the
             array and stores of one byte into its halfwords
Version:     0.1.0
Created:     06-12-2026
Modified:    06-12-2026
Author:      Sebastian Toyos

A walk (the Z80 clearing the first 16 bytes of an array of halfwords of the state a byte at a time: HL = the array's
address, then a loop of ld (hl),0 and inc hl) is written as a byte offset into the array and never as a byte address
into it, since the C must not keep one: its setting is `bend_byte = 0u;` (the constant address minus the array's
start), its stores of one byte are `set_halfword_byte(sound->screen_1_pitch_bends, bend_byte, 0u);`, and its
increment `bend_byte++` stays as the caller writes it. memory.STATE_BYTE_WALKS turns it on; walks() finds the
function's variables that do it (a constant address of such an array, then adds of one to themselves, read only as
the address of a store of eight bits), and statement() writes their lines. The Z80 writes the array's bytes in their
order, the low byte first, and the runtime's set_halfword_byte writes the byte of that offset in that same order into
the halfword, so the C is the same on a big-endian host; between two stores an interrupt sees the halfwords as the
Z80 leaves them (CC 50 in play_midi_message_screen_N, bend_byte).
"""
from decompiler import memory
from v60 import ir


def place_of(statement):
    """(start, member) of the array of 16-bit values of the state the address of a statement's constant is in, or
    None for any other value."""
    value = statement.value
    if not isinstance(value, ir.Const):
        return None
    found = memory.array_value(value.value & 0xFFFF)
    if found is None or memory.element_bytes(found[2]) != 2:
        return None
    return (found[0], found[1])


def step_of(writer, statement):
    """(the name of the register, the ir.Reg) of a statement adding one to itself, or None for any other value."""
    value = statement.value
    if not (isinstance(value, ir.Op) and value.name == "add" and len(value.args) == 2):
        return None
    for node, extra in ((value.args[0], value.args[1]), (value.args[1], value.args[0])):
        if isinstance(node, ir.Reg) and isinstance(extra, ir.Const) and extra.value == 1:
            name = writer.vars.use_name(node)
            if name is not None:
                return (name, node)
    return None


def implicit(writer, name):
    """True when an entry of writer.vars.implicit gives the name, a read a call or a block end makes without an
    ir.Reg node."""
    for (statement, register), definitions in writer.vars.implicit.items():
        if writer.vars.name_of(definitions, register) == name:
            return True
    return False


def collect(writer):
    """{name: (start, member)} of the function's variables that walk bytes over an array of 16-bit values: the ones
    set to a constant address of such an array and then added one to, read only as the address of a store of eight
    bits and as the register of their own adds, and given by no entry of writer.vars.implicit."""
    made = {}
    reads = {}
    stores = set()
    for block in writer.function.blocks.values():
        for statement in block.statements + [block.end]:
            for expression in ir.statement_expressions(statement):
                for node in ir.walk(expression):
                    if isinstance(node, ir.Reg):
                        name = writer.vars.use_name(node)
                        if name is not None:
                            reads.setdefault(name, []).append((node, statement))
            if isinstance(statement, ir.Store) and statement.bits == 8 and isinstance(statement.address, ir.Reg):
                stores.add(id(statement.address))
            if isinstance(statement, ir.SetReg):
                name = writer.vars.def_name(statement, statement.index)
                if name is not None:
                    made.setdefault(name, []).append(statement)
    found = {}
    for name, definitions in made.items():
        place = None
        allowed = set()
        walked = True
        for statement in definitions:
            found_place = place_of(statement)
            if found_place is not None:
                if place is not None and place != found_place:
                    walked = False
                    break
                place = found_place
                continue
            found_step = step_of(writer, statement)
            if found_step is None or found_step[0] != name:
                walked = False
                break
            allowed.add(id(found_step[1]))
        if not walked or place is None or implicit(writer, name):
            continue
        for node, statement in reads.get(name, []):
            if id(node) not in allowed and id(node) not in stores:
                walked = False
                break
        if walked:
            found[name] = place
    return found


def walks(writer):
    """{name: (start, member)} of the function's variables that walk bytes over an array of 16-bit values, or {}
    without memory.STATE_BYTE_WALKS; found once and kept on the writer as its byte_walks."""
    found = getattr(writer, "byte_walks", None)
    if found is not None:
        return found
    found = collect(writer) if memory.STATE_BYTE_WALKS else {}
    writer.byte_walks = found
    return found


def statement(writer, statement):
    """The C lines of a statement of a byte walk, or None for any other statement: the setting of the offset and the
    store of one byte into the halfword. The increment (bend_byte++) is the caller's."""
    if not memory.STATE_BYTE_WALKS:
        return None
    found = walks(writer)
    if isinstance(statement, ir.SetReg):
        name = writer.vars.def_name(statement, statement.index)
        place = place_of(statement)
        if name is None or place is None or name not in found:
            return None
        return [f"{name} = {number((statement.value.value & 0xFFFF) - place[0])};"]
    if isinstance(statement, ir.Store) and statement.bits == 8:
        address = statement.address
        name = writer.vars.use_name(address) if isinstance(address, ir.Reg) else None
        if name is None or name not in found:
            return None
        start, member = found[name]
        writer.emitter.byte_walks_used = getattr(writer.emitter, "byte_walks_used", 0) + 1
        return [f"set_halfword_byte({memory.block_owner(start)}->{member}, {name}, "
                f"{writer.stored(statement.value, 8)});"]
    return None


def number(value):
    """The C of a small number: "0u" style below ten, "0x10u" from there."""
    return f"{value}u" if value < 10 else f"0x{value:X}u"


def check(emitter):
    """The guard: with memory.STATE_BYTE_WALKS, at least one store written as set_halfword_byte, else SystemExit."""
    if memory.STATE_BYTE_WALKS and not getattr(emitter, "byte_walks_used", 0):
        raise SystemExit("STATE_BYTE_WALKS: no walk of bytes over an array of 16-bit values")