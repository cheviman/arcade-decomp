# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        indexes.py
Description: a jump through a table of code addresses reads the index the table is read with (the Z80's)
Version:     0.1.0
Created:     09-12-2026
Modified:    09-12-2026
Author:      Sebastian Toyos

"ld hl,TABLE; ld c,(index * 2); ld b,0; add hl,bc; ld e,(hl); inc hl; ld d,(hl); ex de,hl; jp (hl)": the program
jumps to the word it reads at TABLE + offset, the offset being the index doubled. Written so (jump_target =
SOUND_ROM16(hl); switch (jump_target)), the C switches on the code's address, and each case is a number of the code's
(case 0x001FC9u:). This puts the index in a temporary where the table is read and makes the jump read
TABLE + temporary * 2, which decompiler/emit.py's switch_index (WORD_TABLES) writes as a switch on the index, its
cases the numbers of the table's entries. What the code did to get the offset (c = (byte - 0xD0) << 1; hl = TABLE + c;
hl = ROM16(hl)) is then dead, and goes.

The index is the half of the offset: the number the offset was doubled from where the code shows it (a shift left by
one, a rotate left of a byte, x + x, the high byte of a word shifted by 8), or, where it does not show it, the offset
shifted right by one. An offset past what the doubling holds (a byte of 0x80 or more shifted left) is an index past the
table, which the game never makes (decompiler/emit.py's CHECKED_JUMPS).

The profile's SOUND_INDEXED_JUMPS turns it on (decompile_sound.py).
"""
from decompiler import expressions
from v60 import ir

# the profile's SOUND_INDEXED_SUMS, off by default (decompile_sound.py sets it): the table's address may come in several sums
# (followed_offset)
THROUGH_SUMS = False


def switch_indexes(function, flow, tables, after):
    """Every switch of 'function' that reads a table of 'tables' ({address: (first entry, count)}) by an offset in
    a register, written with an index: the number of the switches changed. 'after' is cleanup.eliminate's: what is
    live after each statement and, under ("end", id(block)), when the block is left."""
    changed = 0
    for block in function.blocks.values():
        if isinstance(block.end, ir.Switch)                 and table_jump_index(block.statements, block.end, flow, tables, after.get(("end", id(block)), set())):
            changed += 1
    return changed


def table_jump_index(statements, switch, flow, tables, live_out):
    """True if the jump 'switch' (at the end of the block whose statements are 'statements') reads a table of
    'tables' by an offset, and now reads it by an index kept in a temporary. 'live_out' is what is live when the block is
    left."""
    address = switch.address
    holder = None
    position = len(statements)
    if isinstance(address, ir.Reg):
        # "hl = ROM16(hl); jump to hl"
        for index in range(len(statements) - 1, -1, -1):
            statement = statements[index]
            if isinstance(statement, ir.SetReg) and statement.index == address.index:
                holder, position = statement, index
                break
            if expressions.writes_register(statement, flow, address.index):
                return False
        else:
            return False
        address = holder.value
    if not isinstance(address, ir.Load) or address.bits != 16:
        return False
    if THROUGH_SUMS:
        found = followed_offset(address.address, statements, position, flow, tables)
        if found is None:
            return False
        base, offset, statement, place, pointer = found
    else:
        if not isinstance(address.address, ir.Reg):
            return False
        pointer = address.address
        # the instruction that set the register the table is read through: "hl = TABLE + offset"
        for index in range(position - 1, -1, -1):
            statement = statements[index]
            if isinstance(statement, ir.SetReg) and statement.index == pointer.index:
                break
            if expressions.writes_register(statement, flow, pointer.index):
                return False
        else:
            return False
        place = index
        value = statement.value
        if not isinstance(value, ir.Op) or value.name != "add":
            return False
        left, right = value.args
        base, offset = (left, right) if isinstance(left, ir.Const) else (right, left)
        if not isinstance(base, ir.Const) or base.value not in tables or isinstance(offset, ir.Const):
            return False
    index_value = half(offset, statements, place, flow)
    if index_value is None:
        index_value = ir.op("shr", (offset, ir.const(1, 8)), offset.bits)
    origin = getattr(statement, "origin", None)
    name = f"t{origin:04X}_0_index" if origin is not None else f"s{base.value:04X}_index"
    temp = ir.Temp(name, index_value.bits)
    setting = ir.SetTemp(temp, index_value)
    if origin is not None:
        setting.origin = origin
    statements.insert(place, setting)
    read = ir.Load(ir.op("add", (base, ir.op("mul", (temp, ir.const(2, temp.bits)), base.bits)), base.bits), 16)
    switch.address = read
    # what worked the offset out and read the table is dead now, unless the register the code jumps through is read
    # after the jump's table read (a path that hands it back): then it stays as the code had it
    register = pointer.index
    last = place + 1
    if holder is not None:
        last = next(index for index, other in enumerate(statements) if other is holder)
    if read_after(statements, last + 1, flow, register) or any(
            variable[0] == "r" and variable[1] == register for variable in live_out):
        return True
    take_out(statements, [holder if holder is not None else statement], flow, live_out)
    return True


def summed(value):
    """The constant and the other terms a value adds up: (number, [term, ...])"""
    if isinstance(value, ir.Const):
        return value.value, []
    if isinstance(value, ir.Op) and value.name == "add":
        number, terms = 0, []
        for part in value.args:
            part_number, part_terms = summed(part)
            number, terms = number + part_number, terms + part_terms
        return number, terms
    return 0, [value]


def followed_offset(address, statements, position, flow, tables):
    """For THROUGH_SUMS: the table and the offset the word at 'address' is read with, where the register that points at it
    was a table's address plus the offset and has had numbers added since ("hl = VALUES + offset; hl += 1; hl += 17F", which
    is the table 180 further on): (its address, the offset, the statement that added the offset, its place, the
    register), or None."""
    number, terms = summed(address)
    if len(terms) != 1 or not isinstance(terms[0], ir.Reg):
        return None
    pointer = terms[0]
    for place in range(position - 1, -1, -1):
        statement = statements[place]
        if isinstance(statement, ir.SetReg) and statement.index == pointer.index:
            added, terms = summed(statement.value)
            number += added
            if len(terms) == 1 and isinstance(terms[0], ir.Reg) and terms[0].index == pointer.index:
                continue
            base = number & 0xFFFF
            if base not in tables or not terms:
                return None
            offset = terms[0]
            for term in terms[1:]:
                offset = ir.op("add", (offset, term), 16)
            return ir.const(base, 16), offset, statement, place, pointer
        if expressions.writes_register(statement, flow, pointer.index):
            return None
    return None


def read_after(statements, start, flow, register, ignoring=()):
    """True if a statement of 'statements' from 'start' on reads the register ('statements' end with the jump)."""
    return any(expressions.register_reads(other, register) or expressions.implicit_reads(other, flow, register)
               for other in statements[start:] if not any(other is hidden for hidden in ignoring))


def take_out(statements, dead, flow, live_out):
    """Takes the statements 'dead' out of the block's, and, one after the other, the statements that set the registers
    those read for nothing else: what no other statement of the block reads, and is not live when it is left (nor
    set again before)."""
    pending = list(dead)
    while pending:
        gone = pending.pop()
        position = next((index for index, other in enumerate(statements) if other is gone), None)
        if position is None:
            continue
        del statements[position]
        for register in sorted({variable[1] for variable in expressions.direct_reads(gone.value)[0]
                                if variable[0] == "r"}):
            before = position - 1
            while before >= 0 and not (isinstance(statements[before], ir.SetReg) and statements[before].index == register):
                if expressions.writes_register(statements[before], flow, register):
                    break
                before -= 1
            if before < 0 or not isinstance(statements[before], ir.SetReg) or statements[before].index != register:
                continue
            candidate = statements[before]
            if read_after(statements, before + 1, flow, register) or expressions.direct_reads(candidate.value)[2]:
                continue
            if not any(isinstance(other, ir.SetReg) and other.index == register
                       for other in statements[before + 1:]) \
                    and any(variable[0] == "r" and variable[1] == register for variable in live_out):
                continue
            pending.append(candidate)


def is_number(node, number):
    return isinstance(node, ir.Const) and node.value == number


def half(value, statements, position, flow):
    """The number 'value' is twice, written with what holds just before statements[position]; None where the code
    does not show it."""
    if isinstance(value, ir.Const):
        return ir.const(value.value >> 1, value.bits) if value.value % 2 == 0 else None
    if isinstance(value, ir.Reg):
        before = expressions.value_before(statements, position, value.index, flow)
        return half(before, statements, position, flow) if before is not None else None
    if not isinstance(value, ir.Op):
        return None
    name, args, bits = value.name, value.args, value.bits
    if name in ("zext", "fits") and len(args) == 1:
        return half(args[0], statements, position, flow)    # (the index is as wide as the byte it was doubled from)
    if name == "shl" and is_number(args[1], 1):
        return args[0]
    if name == "add" and args[0] == args[1]:
        return args[0]
    if name == "or":
        first, second = args
        # a byte rotated left by one: (x << 1) | (x >> 7)
        for shifted, wrapped in ((first, second), (second, first)):
            if isinstance(shifted, ir.Op) and isinstance(wrapped, ir.Op) and shifted.name == "shl" \
                    and wrapped.name == "shr" and shifted.args[1] == ir.const(1, shifted.args[1].bits) \
                    and wrapped.args[1] == ir.const(bits - 1, wrapped.args[1].bits) and shifted.args[0] == wrapped.args[0]:
                return shifted.args[0]
        # a word whose high byte is a value and whose low byte is worked out as a doubled one: (high << 8) | low
        for high, low in ((first, second), (second, first)):
            if isinstance(high, ir.Op) and high.name == "shl" and is_number(high.args[1], 8):
                rest = half(low, statements, position, flow)
                if rest is not None:
                    rest = rest if rest.bits >= bits else ir.zext(rest, bits)
                    return ir.op("or", (ir.op("shl", (high.args[0], ir.const(7, high.args[1].bits)), bits), rest), bits)
    return None
