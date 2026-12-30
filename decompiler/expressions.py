"""
Name:        expressions.py
Description: makes the statements of a function read as expressions: temporaries go into the place that
             uses them, constants fold, and register writes that keep bits nobody reads write the value
Version:     0.1.0
Created:     11-10-2026
Modified:    01-11-2026
Author:      Sebastian Toyos

The lifter binds every value an instruction reads or computes to a temporary, in the order MAME's core
does things. Most are used once, right after. A temporary goes into its one use when nothing between the
two changes what it reads: no write to a register, flag or stack slot it reads, and no memory write, call
or effect if it reads memory. A read of the board's I/O stays a statement of its own, in its place.
Cheap values (a constant, a register, a stack slot, a part of one) can be copied into several uses.

"mov.b X, R2" keeps bits 8-31 of R2: R2 = (R2 & 0xFFFFFF00) | X. When nothing reads those bits before
they are written again, it is just R2 = X.

A part put back into the register it was copied from, the register unchanged since (the Z80's E taken
out of DE after a call and put back before the next one: DE = (DE & 0xFF00) | E), leaves the register
as it was: the write goes (drop_repacks), and the copy with it when nothing else reads it.
"""
import re
from v60 import ir

from . import cpu

from . import cleanup
from . import dataflow

# (instruction address, register) of the values symbols.txt says point at a structure ("local" lines with a
# type): such a register stays a variable where its one use is the address of a memory access, so that the
# access reads as the structure's field (decompile.py)
KEEP_SITES = set()
# (instruction address, "tN") of the temporaries symbols.txt says point at a structure: an address the instruction adds
# up stays a variable of its own, so that what is reached through it reads as that structure's (konami_cpu/decompile.py)
KEEP_TEMPS = set()
TEMP_SITE = re.compile(r"([tp])([0-9A-F]{4,6})_(\d+)_\w+")
# whether the borrow of a subtraction with a borrow in ("sbc hl,de") reads as the comparison it is, a < b + borrow,
# instead of the CPU's helper: off by default; the sound program's (decompile_sound.py, SOUND_CARRY_COMPARISONS)
CARRY_COMPARISONS = False
# whether a right shift drops what is or'd in below the bits it keeps (the sound program's, SOUND_CARRY_COMPARISONS
# with it: decompile_sound.py)
SHIFTED_OUT_PARTS = False
# whether a value shifted by a constant twice the same way is shifted once by both (the profile's JOINED_SHIFTS)
JOINED_SHIFTS = False
# whether a register with a part written in place ("move.b ($5,A0), D0" over the D0 a word index is made of) stays
# assigned where it is, not put into the one expression that reads it: the 68000's, with JOIN_KEPT_PARTS
# (m68000/decompile.py)
PARTIAL_WRITES_STAY = False


def highest_bits(node):
    """A mask of the bits 'node' can have set: a zero-extended value's width, a mask's constant, else all of them."""
    if isinstance(node, ir.Const):
        return node.value
    if isinstance(node, ir.Op) and node.name == "zext":
        return mask_of(node.args[0].bits)
    if isinstance(node, ir.Op) and node.name == "and" and isinstance(node.args[1], ir.Const):
        return node.args[1].value
    return mask_of(node.bits)


# ---- simplifying one expression ----

def mask_of(bits):
    return ir.MASKS[bits]


def simplify(node):
    """'node' with constants folded and operations that do nothing taken out (bottom-up)."""
    return ir.rebuild(node, simplify_node)


def simplify_node(node):
    """simplify_one until it has nothing more to do; None if it had nothing to do at all."""
    result = None
    while True:
        new = simplify_one(node)
        if new is None:
            return result
        result = node = new


def without_above(node, bits):
    """The expression without the parts or'd in above its low 'bits', where what is above them does not count: what an
    addition, a subtraction or a logical operation has in its low bits comes from the operands' low bits alone"""
    if not isinstance(node, ir.Op) or node.name not in ("or", "add", "sub", "and", "xor"):
        return node
    if node.name == "or":
        for kept, dropped in (node.args, node.args[::-1]):
            if isinstance(dropped, ir.Op) and dropped.name == "shl" and isinstance(dropped.args[1], ir.Const) \
                    and dropped.args[1].value >= bits and kept.bits == node.bits:
                return without_above(kept, bits)
    args = tuple(without_above(arg, bits) for arg in node.args)
    if all(new is old for new, old in zip(args, node.args)):
        return node
    return ir.op(node.name, args, node.bits)


def narrowed_operand(node, bits):
    """'node' at 'bits' when it is a value of that width sign- or zero-extended (or a constant), else None."""
    if isinstance(node, ir.Const):
        return ir.Const(node.value & mask_of(bits), bits)
    if isinstance(node, ir.Op) and node.name in ("sext", "zext") and node.args[0].bits == bits:
        return node.args[0]
    return None


def simplify_one(node):
    if not isinstance(node, ir.Op):
        return None
    name, args, bits = node.name, node.args, node.bits
    constants = [arg.value if isinstance(arg, ir.Const) else None for arg in args]
    if name in ("add", "sub", "and", "or", "xor") and all(value is not None for value in constants):
        a, b = constants
        value = {"add": a + b, "sub": a - b, "and": a & b, "or": a | b, "xor": a ^ b}[name]
        return ir.Const(value & mask_of(bits), bits)
    if name in ("zext", "trunc") and constants[0] is not None:
        return ir.Const(constants[0] & mask_of(bits), bits)
    if name in ("shl", "shr", "sar", "mul") and constants[0] is not None and constants[1] is not None \
            and bits <= 64:
        value, count = constants
        mask = mask_of(bits)
        if name == "mul":
            return ir.Const((value * count) & mask, bits)
        if count < bits:
            if name == "shl":
                return ir.Const((value << count) & mask, bits)
            if name == "shr":
                return ir.Const((value & mask) >> count, bits)
            signed = value - (1 << bits) if (value >> (bits - 1)) & 1 else value
            return ir.Const((signed >> count) & mask, bits)
    if name in ("neg", "not") and constants[0] is not None:
        value = -constants[0] if name == "neg" else ~constants[0]
        return ir.Const(value & mask_of(bits), bits)
    if name in ("add", "sub", "or", "xor") and constants[1] == 0 and args[0].bits == bits:
        return args[0]
    if name in ("add", "or", "xor") and constants[0] == 0 and args[1].bits == bits:
        return args[1]
    if name == "and" and constants[1] is not None and constants[1] == mask_of(bits) and args[0].bits == bits:
        return args[0]
    if name == "and" and constants[1] == 0:
        return ir.Const(0, bits)
    # an index scaled the way the V60 code does it: x + x is x * 2, x + x * 2 is x * 3
    if name == "add" and args[0] == args[1] and args[0].bits == bits:
        return ir.op("mul", (args[0], ir.Const(2, bits)), bits)
    if name == "add" and isinstance(args[1], ir.Op) and args[1].name == "mul" and args[1].args[0] == args[0] \
            and isinstance(args[1].args[1], ir.Const) and args[1].bits == bits and args[0].bits == bits:
        return ir.op("mul", (args[0], ir.Const((args[1].args[1].value + 1) & mask_of(bits), bits)), bits)
    if name == "add" and constants[1] is not None:
        inner = args[0]
        if isinstance(inner, ir.Op) and inner.name == "add" and inner.bits == bits \
                and isinstance(inner.args[1], ir.Const):
            return ir.op("add", (inner.args[0], ir.Const((inner.args[1].value + constants[1]) & mask_of(bits), bits)),
                         bits)
        if isinstance(inner, ir.Op) and inner.name == "add" and inner.bits == bits \
                and isinstance(inner.args[0], ir.Const):
            return ir.op("add", (ir.Const((inner.args[0].value + constants[1]) & mask_of(bits), bits), inner.args[1]),
                         bits)
    if name == "trunc":
        inner = args[0]
        if isinstance(inner, ir.Op) and inner.name == "mul" and inner.bits == 2 * bits:
            # the low half of a widened product is the product at the narrow width, signed or not
            narrowed = [narrowed_operand(arg, bits) for arg in inner.args]
            if None not in narrowed:
                return ir.op("mul", tuple(narrowed), bits)
        if isinstance(inner, ir.Op) and inner.name == "trunc":
            return ir.trunc(inner.args[0], bits)
        if isinstance(inner, ir.Op) and inner.name == "zext" and inner.args[0].bits >= bits:
            return ir.trunc(inner.args[0], bits)
        if isinstance(inner, ir.Op) and inner.name == "zext" and inner.args[0].bits < bits:
            return ir.zext(inner.args[0], bits)
        if SHIFTED_OUT_PARTS:
            # a part or'd in above the bits that stay: (uint8_t)(((a << 8) | b) + c) is (uint8_t)(b + c)
            shorter = without_above(inner, bits)
            if shorter is not inner:
                return ir.trunc(shorter, bits)
    if name == "zext":
        inner = args[0]
        if isinstance(inner, ir.Op) and inner.name == "zext":
            return ir.zext(inner.args[0], bits)
    if SHIFTED_OUT_PARTS and name == "shr" and constants[1] is not None and isinstance(args[0], ir.Op) \
            and args[0].name in ("or", "and") and args[0].bits == bits:
        # the bits a right shift drops: a part or'd in below them, a mask that keeps all of the ones it leaves
        # (((hl & ~0xFF) | l) >> 8 is hl >> 8, the H of a pair whose L was written)
        count, inner = constants[1], args[0]
        below = (1 << count) - 1
        if inner.name == "or":
            for kept, dropped in ((inner.args[0], inner.args[1]), (inner.args[1], inner.args[0])):
                if highest_bits(dropped) & ~below == 0 and kept.bits == bits:
                    return ir.op("shr", (kept, args[1]), bits)
        elif isinstance(inner.args[1], ir.Const) and inner.args[1].value | below == mask_of(bits) \
                and inner.args[0].bits == bits:
            return ir.op("shr", (inner.args[0], args[1]), bits)
    if SHIFTED_OUT_PARTS and name == "shr" and constants[1] is not None and isinstance(args[0], ir.Op) \
            and args[0].name == "shl" and args[0].bits == bits and args[0].args[1] == args[1] \
            and args[0].args[0].bits == bits and not highest_bits(args[0].args[0]) & ~(mask_of(bits) >> constants[1]):
        return args[0].args[0]    # (a byte moved up and back down: (a << 8) >> 8)
    if SHIFTED_OUT_PARTS and name == "shl" and constants[1] is not None and constants[1] < bits \
            and isinstance(args[0], ir.Op) and args[0].name == "or" and args[0].bits == bits:
        # the bits a left shift drops: ((a << 8) | b) << 8 is b << 8 in 16 bits
        for kept, dropped in (args[0].args, args[0].args[::-1]):
            if isinstance(dropped, ir.Op) and dropped.name == "shl" and isinstance(dropped.args[1], ir.Const) \
                    and dropped.args[1].value >= bits - constants[1] and kept.bits == bits:
                return ir.op("shl", (kept, args[1]), bits)
    if JOINED_SHIFTS and name in ("shl", "shr", "sar") and constants[1] is not None and isinstance(args[0], ir.Op) \
            and args[0].name == name and args[0].bits == bits and args[0].args[0].bits == bits \
            and isinstance(args[0].args[1], ir.Const):
        # (every bit goes the two distances; past the width a sar leaves the sign, the others nothing)
        count = constants[1] + args[0].args[1].value
        if count >= bits and name != "sar":
            return ir.Const(0, bits)
        return ir.op(name, (args[0].args[0], ir.Const(min(count, bits - 1), args[1].bits)), bits)
    if name in ("helper:shl", "helper:sha") and constants[1] is not None and args[0].bits == bits:
        # SHL / SHA by a constant: the count is a signed byte, negative to the right
        count = signed_count(constants[1])
        if count == 0:
            return args[0]
        if 0 < count < bits:
            return ir.op("shl", (args[0], ir.Const(count, 8)), bits)
        if -bits < count < 0:
            return ir.op("shr" if name == "helper:shl" else "sar", (args[0], ir.Const(-count, 8)), bits)
    if name in ("helper:shl_cy", "helper:sha_cy") and constants[1] is not None:
        # the carry of a shift by a constant is the last bit shifted out
        width = args[0].bits
        count = signed_count(constants[1])
        if count == 0:
            return ir.Const(0, bits)
        if 0 < count <= width:
            return bit_of(args[0], width - count)
        if -width <= count < 0:
            return bit_of(args[0], -count - 1)
    if name in ("helper:shl_ov", "helper:rot_ov"):
        return ir.Const(0, bits)
    if name == "helper:rot" and constants[1] is not None and args[0].bits == bits:
        # a rotation by a constant, as C writes one: (x << n) | (x >> (width - n))
        count = signed_count(constants[1]) % bits
        if count == 0:
            return args[0]
        return ir.op("or", (ir.op("shl", (args[0], ir.Const(count, 8)), bits),
                            ir.op("shr", (args[0], ir.Const(bits - count, 8)), bits)), bits)
    if name in ("helper:divu", "helper:remu") and constants[1]:
        # by a constant that is not 0: C's division (the V60 leaves the value as it was when dividing by 0)
        return ir.op("udiv" if name == "helper:divu" else "urem", args, bits)
    if name in ("helper:div", "helper:rem") and constants[1] and constants[1] != mask_of(args[1].bits):
        # by a constant that is neither 0 nor -1 (MIN / -1 overflows): C's signed division, which truncates
        return ir.op("sdiv" if name == "helper:div" else "srem", args, bits)
    if CARRY_COMPARISONS and name == "carry_sub" and constants[2] != 0 and args[0].bits <= 16:
        # a - b - borrow borrows when a < b + borrow: a sum that cannot wrap in 32 bits; when a and b are numbers,
        # a > b never borrows, a < b always does, and a == b borrows the borrow in
        if constants[0] is not None and constants[1] is not None:
            if constants[0] != constants[1]:
                return ir.Const(int(constants[0] < constants[1]), 1)
            return ir.trunc(args[2], 1) if args[2].bits > 1 else args[2]
        return ir.op("ult", (ir.zext(args[0], 32),
                             ir.op("add", (ir.zext(args[1], 32), ir.zext(args[2], 32)), 32)), 1)
    if name in ("carry_sub", "carry_add", "overflow_sub", "overflow_add") and constants[2] == 0:
        width = args[0].bits
        if name == "carry_sub":
            return ir.op("ult", (args[0], args[1]), 1)    # the borrow
        if name == "carry_add" and args[0] == args[1]:
            return ir.op("lt", (args[0], ir.Const(0, width)), 1)    # x + x carries the top bit out
        if name == "carry_add":
            return ir.op("ult", (ir.op("add", (args[0], args[1]), width), args[0]), 1)
        if name == "overflow_sub" and constants[1] == 1:
            return ir.op("eq", (args[0], ir.Const(1 << (width - 1), width)), 1)
        if name == "overflow_add" and constants[1] == 1:
            return ir.op("eq", (args[0], ir.Const(mask_of(width) >> 1, width)), 1)
        if name in ("overflow_sub", "overflow_add") and width in (8, 16):
            # the difference (or sum) of the two as signed numbers is not what fits in the width
            operation = "sub" if name == "overflow_sub" else "add"
            exact = ir.op(operation, (ir.sext(args[0], 32), ir.sext(args[1], 32)), 32)
            kept = ir.sext(ir.op(operation, (args[0], args[1]), width), 32)
            return ir.op("ne", (exact, kept), 1)
    if name == "or":
        # (x & 0xFFFFFF00) | (uint8_t)x is x
        for keep, low in ((args[0], args[1]), (args[1], args[0])):
            if isinstance(keep, ir.Op) and keep.name == "and" and isinstance(keep.args[1], ir.Const) \
                    and keep.args[0].bits == bits:
                kept = low_part(low)
                if kept is not None and kept[0] == keep.args[0] \
                        and keep.args[1].value == mask_of(bits) & ~mask_of(kept[1]):
                    return keep.args[0]
    return None


def signed_count(value):
    """A shift count as the V60 reads it: its low byte, signed."""
    count = value & 0xFF
    return count - 0x100 if count >= 0x80 else count


def bit_of(value, position):
    return ir.trunc(ir.op("shr", (value, ir.Const(position, 8)), value.bits), 1) if position else ir.trunc(value, 1)


def low_part(node):
    """(x, n) when 'node' is the low n bits of x, zero-extended; None otherwise."""
    if isinstance(node, ir.Op) and node.name == "zext":
        inner = node.args[0]
        if isinstance(inner, ir.Op) and inner.name in ("trunc", "fits"):
            return inner.args[0], inner.bits
    return None


# ---- partial register writes ----

def narrow_partial_writes(function, after, whole=()):
    """R = (R & keep) | rest becomes R = rest where the kept bits are dead; 'after' is what cleanup.py
    found live after each statement. The registers in 'whole' are global variables in C: what they hold
    stays as the original leaves it, a pointer with its page (current_object keeps its 0x20 when the code
    only sets the link in its low half), dead bits or not."""
    changed = 0
    for block in function.blocks.values():
        for statement in block.statements:
            if not isinstance(statement, ir.SetReg) or not cpu.kept(statement.index) or statement.index in whole:
                continue
            parts, rest, keep = dataflow.partial_write(statement)
            if not keep or id(statement) not in after:
                continue
            live = after[id(statement)]
            kept = {("r", statement.index, part) for part, bits in dataflow.PARTS if keep & bits}
            if not kept & live:
                statement.value = rest
                changed += 1
    return changed


# ---- temporaries into their uses ----

def direct_reads(expression):
    """Registers, flags and stack slots an expression reads itself, whether it reads memory, and whether
    it reads a place where reading does something."""
    found = set()
    memory = False
    effect = False
    for node in ir.walk(expression):
        if isinstance(node, ir.Reg):
            found.add(("r", node.index))
        elif isinstance(node, ir.Flag):
            found.add(("f", node.name))
        elif isinstance(node, ir.Stack):
            found.add(("s", node.offset))
        elif isinstance(node, ir.Load):
            memory = True
            if cleanup.has_effect(node):
                effect = True
    return found, memory, effect


def writes_of(statement, flow):
    """What a statement may write: registers, flags and stack slots, and whether it writes memory."""
    if isinstance(statement, ir.SetReg):
        return {("r", statement.index)}, False
    if isinstance(statement, ir.SetFlag):
        return {("f", statement.name)}, False
    if isinstance(statement, ir.SetStack):
        return {("s", statement.offset)}, False
    if isinstance(statement, ir.SetTemp):
        return set(), False
    if isinstance(statement, ir.Store):
        return set(), True
    if isinstance(statement, (ir.Call, ir.Effect)):
        return {(variable[0], variable[1]) for variable in flow.statement_writes(statement)}, True
    return set(), False


def cheap(expression):
    """A value worth copying into several places."""
    if isinstance(expression, (ir.Const, ir.Reg, ir.Flag, ir.Stack, ir.Temp)):
        return True
    if isinstance(expression, ir.Op) and expression.name in ("trunc", "zext") and \
            isinstance(expression.args[0], (ir.Reg, ir.Stack, ir.Temp, ir.Flag)):
        return True
    # an address: a pointer and a displacement ("r20 + 0x30u" for a read-modify-write of a field)
    if isinstance(expression, ir.Op) and expression.name == "add" and isinstance(expression.args[1], ir.Const) and \
            isinstance(expression.args[0], (ir.Reg, ir.Stack, ir.Temp)):
        return True
    return False


def indexed_address(expression):
    """True for an address an index mode works out: a pointer, a displacement and an index, the element's
    size apart (inc.b F0[R20](R1): r20 + 0xF0 + r1), no more than three terms of registers and constants."""
    if not (isinstance(expression, ir.Op) and expression.name == "add"):
        return False
    terms = []

    def gather(node):
        if isinstance(node, ir.Op) and node.name == "add" and node.bits == expression.bits:
            gather(node.args[0])
            gather(node.args[1])
        else:
            terms.append(node)
    gather(expression)

    def simple(node):
        while isinstance(node, ir.Op) and node.name in ("trunc", "zext", "fits"):
            node = node.args[0]
        if isinstance(node, ir.Op) and node.name in ("mul", "shl") and isinstance(node.args[1], ir.Const):
            node = node.args[0]
            while isinstance(node, ir.Op) and node.name in ("trunc", "zext", "fits"):
                node = node.args[0]
        return isinstance(node, (ir.Const, ir.Reg, ir.Stack, ir.Temp))
    return len(terms) <= 3 and all(simple(term) for term in terms)


def only_addresses(statements, name):
    """True if every use of temporary 'name' in 'statements' is the address of a read or a write, or that
    address plus a displacement (the second word of a 64-bit move: mov.d R2, [R1])."""
    def addressed(address):
        if isinstance(address, ir.Op) and address.name == "add" and isinstance(address.args[1], ir.Const):
            address = address.args[0]
        return isinstance(address, ir.Temp) and address.name == name
    for statement in statements:
        uses = temp_uses(statement, name)
        if not uses:
            continue
        addresses = 0
        if isinstance(statement, ir.Store) and addressed(statement.address):
            addresses += 1
        for expression in ir.statement_expressions(statement):
            for node in ir.walk(expression):
                if isinstance(node, ir.Load) and addressed(node.address):
                    addresses += 1
        if addresses != uses:
            return False
    return True


def temp_uses(statement, name):
    count = 0
    for expression in ir.statement_expressions(statement):
        for node in ir.walk(expression):
            if isinstance(node, ir.Temp) and node.name == name:
                count += 1
    return count


def kept_temp(name):
    """True if symbols.txt says what the temporary points at (KEEP_TEMPS)"""
    site = TEMP_SITE.fullmatch(name)
    return site is not None and (int(site.group(2), 16), site.group(1) + site.group(3)) in KEEP_TEMPS


def inline_block(block, flow):
    """One pass over a block; returns True if a temporary went into its uses."""
    statements = block.statements
    everything = statements + [block.end]
    for index, statement in enumerate(statements):
        if not isinstance(statement, ir.SetTemp):
            continue
        name = statement.temp.name
        value = statement.value
        reads, memory, effect = direct_reads(value)
        if effect:
            continue
        uses = [(position, temp_uses(other, name)) for position, other in enumerate(everything)
                if position > index]
        uses = [(position, count) for position, count in uses if count]
        total = sum(count for _, count in uses)
        if total == 0:
            continue
        if KEEP_TEMPS and isinstance(value, ir.Op) and kept_temp(name) \
                and only_addresses([everything[position] for position, _ in uses], name):
            continue    # (a pointer symbols.txt types, which the access is made through)
        if total > 1 and not cheap(value) and not (
                indexed_address(value) and only_addresses([everything[position] for position, _ in uses], name)):
            continue    # (an index mode's address goes into its read and its write: the field it reaches)
        last = uses[-1][0]
        movable = True
        for between in everything[index + 1:last]:
            written, writes_memory = writes_of(between, flow) if between is not block.end else (set(), False)
            if reads & written or (memory and writes_memory):
                movable = False
                break
        if not movable:
            continue
        replacement = value

        def change(node, name=name, replacement=replacement):
            return replacement if isinstance(node, ir.Temp) and node.name == name else None
        for position, _ in uses:
            ir.map_statement(everything[position], change)
        del statements[index]
        return True
    return False


def inline_temporaries(function, flow):
    changed = 0
    for block in function.blocks.values():
        while inline_block(block, flow):
            changed += 1
    return changed


def simplify_function(function):
    for block in function.blocks.values():
        for statement in block.statements + [block.end]:
            ir.map_statement(statement, simplify_node)


def sink_increments(function):
    """"t = mem[r]; r = r + k; x = t" becomes "t = mem[r]; x = t; r = r + k": a register moved by a
    constant goes after the statements that follow it as long as they do not touch it, so that what it
    read goes straight where it is used (the V60's [R+] reads and writes)."""
    moved = 0
    for block in function.blocks.values():
        statements = block.statements
        position = 0
        while position < len(statements) - 1:
            statement = statements[position]
            if isinstance(statement, ir.SetReg) and isinstance(statement.value, ir.Op) \
                    and statement.value.name in ("add", "sub") and statement.value.args[0] == ir.Reg(statement.index) \
                    and isinstance(statement.value.args[1], ir.Const):
                following = statements[position + 1]
                if isinstance(following, (ir.SetTemp, ir.SetReg, ir.SetFlag, ir.Store)) \
                        and not (isinstance(following, ir.SetReg) and following.index == statement.index) \
                        and register_reads(following, statement.index) == 0:
                    statements[position], statements[position + 1] = following, statement
                    moved += 1
                    position += 1
                    continue
            position += 1
    return moved


def tidy(function, flow, after, whole=()):
    """All of the above, in place ('whole' as for narrow_partial_writes)."""
    narrow_partial_writes(function, after, whole)
    simplify_function(function)
    sink_increments(function)
    inline_temporaries(function, flow)
    simplify_function(function)


# ---- a part put back where it came from ----

def copy_of_part(value):
    """(register, shift, bits) when 'value' is a part of a register: its low byte or halfword (shift 0),
    or the byte above its low one (shift 8); None for anything else."""
    if not (isinstance(value, ir.Op) and value.name == "trunc"):
        return None
    inner = value.args[0]
    if isinstance(inner, ir.Reg):
        return inner.index, 0, value.bits
    if isinstance(inner, ir.Op) and inner.name == "shr" and isinstance(inner.args[0], ir.Reg) \
            and isinstance(inner.args[1], ir.Const) and inner.args[1].value == 8 and value.bits == 8:
        return inner.args[0].index, 8, 8
    return None


def repack(statement, copies):
    """True if 'statement' writes into a register a part of it that 'copies' says another register holds,
    the register unchanged since the copy: r = (r & ~M) | copy leaves r as it was."""
    if not (isinstance(statement, ir.SetReg) and isinstance(statement.value, ir.Op)
            and statement.value.name == "or"):
        return False
    bits = statement.value.bits
    for keep, part in (statement.value.args, statement.value.args[::-1]):
        if not (isinstance(keep, ir.Op) and keep.name == "and" and isinstance(keep.args[1], ir.Const)
                and isinstance(keep.args[0], ir.Reg) and keep.args[0].index == statement.index):
            continue
        shift = 0
        if isinstance(part, ir.Op) and part.name == "shl" and isinstance(part.args[1], ir.Const):
            shift, part = part.args[1].value, part.args[0]
        if not (isinstance(part, ir.Op) and part.name == "zext" and isinstance(part.args[0], ir.Reg)):
            continue
        copy = part.args[0]
        if copies.get(copy.index) == (statement.index, shift, copy.bits) \
                and keep.args[1].value == mask_of(bits) & ~(mask_of(copy.bits) << shift):
            return True
    return False


def drop_repacks(function, flow):
    """Takes out the writes that put a part back into the register it was copied from (see the module's
    notes); returns how many went. Which register holds a copy of which part is followed forwards, on
    every way into a block."""
    blocks = function.blocks

    def step(statement, copies):
        if repack(statement, copies):
            return copies
        written = set()
        if isinstance(statement, ir.SetReg):
            written.add(statement.index)
        elif isinstance(statement, (ir.Call, ir.Effect)):
            written |= {variable[1] for variable in flow.statement_writes(statement) if variable[0] == "r"}
        if written:
            copies = {copy: source for copy, source in copies.items()
                      if copy not in written and source[0] not in written}
        if isinstance(statement, ir.SetReg):
            found = copy_of_part(statement.value)
            if found is not None and found[0] != statement.index:
                copies = dict(copies)
                copies[statement.index] = found
        return copies

    start = {function.entry: {}}
    pending = [function.entry]
    while pending:
        label = pending.pop()
        copies = start[label]
        for statement in blocks[label].statements:
            copies = step(statement, copies)
        for successor in blocks[label].successors():
            old = start.get(successor)
            new = dict(copies) if old is None else {copy: source for copy, source in old.items()
                                                    if copies.get(copy) == source}
            if old is None or new != old:
                start[successor] = new
                pending.append(successor)
    removed = 0
    for label, copies in start.items():
        kept = []
        for statement in blocks[label].statements:
            if repack(statement, copies):
                removed += 1
                continue
            copies = step(statement, copies)
            kept.append(statement)
        blocks[label].statements = kept
    return removed


# ---- registers into their one use ----

def register_reads(statement, index):
    """How many times a statement's expressions read register 'index'."""
    count = 0
    for expression in ir.statement_expressions(statement):
        for node in ir.walk(expression):
            if isinstance(node, ir.Reg) and node.index == index:
                count += 1
    return count


def implicit_reads(statement, flow, index):
    """True if a call or effect reads the register without an expression saying so (a parameter)."""
    if isinstance(statement, ir.Call):
        reads = flow.call_effect(statement)[0]
    elif isinstance(statement, ir.Effect):
        reads = flow.effect(statement)[0]
    else:
        return False
    return any(variable[0] == "r" and variable[1] == index for variable in reads)


def writes_register(statement, flow, index):
    written, _ = writes_of(statement, flow)
    return ("r", index) in written


def inline_register_block(block, flow, after, context):
    """One pass: a register set and then read once, and dead after that read, goes into the reading
    statement. Returns True if something changed."""
    statements = block.statements
    everything = statements + [block.end]
    for index, statement in enumerate(statements):
        if not isinstance(statement, ir.SetReg) or not cpu.kept(statement.index) or statement.index in context:
            continue
        register = statement.index
        value = statement.value
        reads, memory, effect = direct_reads(value)
        if effect:
            continue
        use = None
        for position in range(index + 1, len(everything)):
            other = everything[position]
            if position < len(statements) and implicit_reads(other, flow, register):
                break
            count = register_reads(other, register)
            if count:
                if use is not None or (count > 1 and not cheap(value)):
                    use = None
                    break
                use = position
                if position == len(statements) or writes_register(other, flow, register):
                    break
                continue
            if position < len(statements) and writes_register(other, flow, register):
                break
        if use is None:
            continue
        user = everything[use]
        if (getattr(statement, "origin", None), register) in KEEP_SITES and in_address(user, register):
            continue    # (a pointer symbols.txt types, which the access is made through)
        if PARTIAL_WRITES_STAY and dataflow.partial_write(statement)[2] and not writes_register(user, flow, register):
            continue    # (a part of the register changed in place stays a statement of its own, x = (x & ~0xFFu) | y)
        # dead after its use: the use writes it again, or nothing reads it later
        if use < len(statements) and not writes_register(user, flow, register):
            live = after.get(id(user))
            if live is None or any(variable[0] == "r" and variable[1] == register for variable in live):
                continue
        if use == len(statements):
            # read by the block end: it must not be live in the blocks that follow
            if any(variable[0] == "r" and variable[1] == register for variable in block_out_live(block, after)):
                continue
        movable = True
        for between in everything[index + 1:use]:
            written, writes_memory = writes_of(between, flow)
            if reads & written or (memory and writes_memory):
                movable = False
                break
        if not movable:
            continue

        def change(node, register=register, value=value):
            return value if isinstance(node, ir.Reg) and node.index == register else None
        ir.map_statement(user, change)
        del statements[index]
        return True
    return False


def in_address(statement, register):
    """True if 'statement' reads the register in the address of a memory access."""
    addresses = [statement.address] if isinstance(statement, ir.Store) else []
    for expression in ir.statement_expressions(statement):
        addresses += [node.address for node in ir.walk(expression) if isinstance(node, ir.Load)]
    return any(isinstance(node, ir.Reg) and node.index == register
               for address in addresses for node in ir.walk(address))


def block_out_live(block, after):
    """What is live at the end of a block: recorded after its last statement, by the block end's own
    reads; unknown (everything) when there is none."""
    return after.get(("end", id(block)), {("r", index, part) for index in cpu.current.registers for part in range(3)})


def inline_registers(function, flow, after, context):
    changed = 0
    for block in function.blocks.values():
        while inline_register_block(block, flow, after, set(context)):
            changed += 1
    return changed


# ---- the index of a jump table ----

def scaled_register(value, register):
    """True for register * k written as x + x * 2, x + x, x * k or x << n."""
    if not isinstance(value, ir.Op):
        return False
    name, args = value.name, value.args
    mine = ir.Reg(register)
    if name == "add" and args[0] == mine and (args[1] == mine or (
            isinstance(args[1], ir.Op) and args[1].name == "mul" and args[1].args[0] == mine
            and isinstance(args[1].args[1], ir.Const))):
        return True
    return name in ("mul", "shl") and args[0] == mine and isinstance(args[1], ir.Const)


def switch_values(function, flow):
    """"r0 = state; r0 = r0 * 3; jump to base + r0" (or call through a table so): the jump goes to
    base + state * 3, so that the switch reads the state (emit.switch_index). The register's writes in
    the block are put into each other back to one that does not read it; only when what that reads still
    holds at the jump."""
    changed = 0
    for block in function.blocks.values():
        statements = block.statements
        places = [(len(statements), block.end)] if isinstance(block.end, ir.Switch) else []
        places += [(position, statement) for position, statement in enumerate(statements)
                   if isinstance(statement, ir.Call) and statement.choices and statement.address is not None]
        for position, holder in places:
            address = holder.address
            if isinstance(holder, ir.Switch) and table_read_index(statements, position, holder, flow):
                changed += 1
                continue
            if not isinstance(address, ir.Op) or address.name != "add":
                continue
            left, right = address.args
            base, other = (left, right) if isinstance(left, ir.Const) else (right, left)
            if not isinstance(base, ir.Const) or not isinstance(other, ir.Reg):
                continue
            value = value_before(statements, position, other.index, flow)
            if value is None or not scaled(value):
                continue
            holder.address = ir.op("add", (base, value), 32)
            changed += 1
    return changed


def table_read_index(statements, position, switch, flow):
    """"r0 = table[index]; ...; jump to r0" (a table of code addresses, 099C1C): the index is kept in a
    temporary where the table is read, and the jump goes to table + index * 4 read with it, so that the
    switch reads the index (emit.switch_index) even when what the index was worked out from changes before
    the jump. True if it did that."""
    address = switch.address
    if not isinstance(address, ir.Reg):
        return False
    for index in range(position - 1, -1, -1):
        statement = statements[index]
        if isinstance(statement, ir.SetReg) and statement.index == address.index:
            break
        if writes_register(statement, flow, address.index):
            return False
    else:
        return False
    load = statement.value
    if not isinstance(load, ir.Load) or load.bits != 32 or not isinstance(load.address, ir.Op) \
            or load.address.name != "add":
        return False
    left, right = load.address.args
    base, offset = (left, right) if isinstance(left, ir.Const) else (right, left)
    if not isinstance(base, ir.Const) or not isinstance(offset, ir.Op) or offset.name != "mul" \
            or offset.args[1] != ir.const(4) or isinstance(offset.args[0], ir.Temp):
        return False
    # named as the instruction's own temporaries are (t0 of the table read: "local" lines name it)
    origin = getattr(statement, "origin", None)
    name = f"t{origin:06X}_0_index" if origin is not None else f"s{base.value & 0xFFFFFF:06X}_index"
    temp = ir.Temp(name, offset.args[0].bits)
    read = ir.Load(ir.op("add", (base, ir.op("mul", (temp, ir.const(4)), 32)), 32), 32)
    setting = ir.SetTemp(temp, offset.args[0])
    if origin is not None:
        setting.origin = origin
    statements.insert(index, setting)
    statement.value = read
    switch.address = read
    return True


def switch_table_address(function):
    """"hl = TABLE + index * 2; jump to [hl]", the write the last thing in the block before the jump: the jump goes to
    [TABLE + index * 2], so that the switch reads the index (emit.word_table_index). Returns how many."""
    changed = 0
    for block in function.blocks.values():
        switch, last = block.end, block.statements[-1] if block.statements else None
        if isinstance(switch, ir.Switch) and isinstance(switch.address, ir.Load) and isinstance(last, ir.SetReg) \
                and isinstance(switch.address.address, ir.Reg) and switch.address.address.index == last.index \
                and isinstance(last.value, ir.Op) and last.value.name == "add":
            switch.address = ir.Load(last.value, switch.address.bits)
            changed += 1
    return changed


def reads_register(expression, register):
    return any(isinstance(node, ir.Reg) and node.index == register for node in ir.walk(expression))


def value_before(statements, position, register, flow):
    """What 'register' holds just before statements[position], written with what still holds there: its
    writes in the block put into each other, back to one that does not read it. None if it cannot be."""
    value = ir.Reg(register)
    earliest = position
    for index in range(position - 1, -1, -1):
        statement = statements[index]
        if not isinstance(statement, ir.SetReg) or statement.index != register:
            if writes_register(statement, flow, register):
                return None
            continue
        written = statement.value

        def change(node, register=register, written=written):
            return written if isinstance(node, ir.Reg) and node.index == register else None
        value = ir.rebuild(value, change)
        earliest = index
        if not reads_register(value, register):
            break
    if earliest == position or reads_register(value, register):
        return None
    reads, memory, effect = direct_reads(value)
    if effect:
        return None
    for statement in statements[earliest + 1:position]:
        written, writes_memory = writes_of(statement, flow)
        if (reads & written) or (memory and writes_memory):
            return None
    return value


def scaled(value):
    """True for index * stride written as x + x * k, x + x, x * k or x << n."""
    if not isinstance(value, ir.Op):
        return False
    name, args = value.name, value.args
    if name == "add" and args[0] == args[1]:
        return True
    if name == "add" and isinstance(args[1], ir.Op) and args[1].name == "mul" and args[1].args[0] == args[0] \
            and isinstance(args[1].args[1], ir.Const):
        return True
    return name in ("mul", "shl") and isinstance(args[1], ir.Const)


# ---- constants in registers ----

def propagate_constants(function, call_results, context):
    """Inside each block, a register set to a constant reads as that constant until something writes it
    (a call that hands it back, an effect, or the global context registers after any call). Returns how
    many reads changed."""
    changed = 0
    for block in function.blocks.values():
        known = {}

        def change(node, known=known):
            if isinstance(node, ir.Reg) and node.index in known:
                return known[node.index]
            return None
        for statement in block.statements:
            before = repr(statement)
            if known:
                ir.map_statement(statement, change)
                ir.map_statement(statement, simplify_node)
            if repr(statement) != before:
                changed += 1
            if isinstance(statement, ir.SetReg):
                if isinstance(statement.value, ir.Const):
                    known[statement.index] = statement.value
                else:
                    known.pop(statement.index, None)
            elif isinstance(statement, ir.Call):
                for index in set(call_results.get(id(statement), ())) | set(context):
                    known.pop(index, None)
            elif isinstance(statement, ir.Effect):
                for index in (27, 28) if statement.name in ("move_string", "move_bits_down", "move_bits_up", "search_bytes") else ():
                    known.pop(index, None)
                if statement.name == "refresh_read":
                    known.pop(statement.args[1].value, None)
                if statement.name == "search_bits_up":
                    known.pop(statement.args[4].value, None)
                    known.pop(28, None)
                if statement.name in ("divx", "divux"):
                    register = statement.args[1]
                    if isinstance(register, ir.Const):
                        known.pop(register.value, None)
                        known.pop(register.value + 1, None)
                for index in context:
                    known.pop(index, None)
        if known:
            before = repr(block.end)
            ir.map_statement(block.end, change)
            ir.map_statement(block.end, simplify_node)
            if repr(block.end) != before:
                changed += 1
    return changed


def constants_after(statement, known, call_results, context):
    """'known' (register -> the constant it holds) after 'statement', as propagate_constants follows it."""
    if isinstance(statement, ir.SetReg):
        if isinstance(statement.value, ir.Const):
            known[statement.index] = statement.value
        else:
            known.pop(statement.index, None)
    elif isinstance(statement, ir.Call):
        for index in set(call_results.get(id(statement), ())) | set(context):
            known.pop(index, None)
    elif isinstance(statement, ir.Effect):
        # (what an effect writes is not spelled out: none of the registers is known after it)
        known.clear()


def table_bases(function, call_results, context, is_table):
    """A load through a register that holds the same constant on every way to it, an address 'is_table' says is one
    of the program's tables ("lea table, A6" before a loop that reads "(A6,D7.w)"): the load reads at that constant
    plus the rest, so that it reads as that table's element (decompiler/memory.py), wherever the register was set.
    Only the loads change: the register keeps its value for anything else that uses it. Returns how many changed."""
    blocks = function.blocks
    predecessors = {}
    for label, block in blocks.items():
        for successor in block.successors():
            predecessors.setdefault(successor, []).append(label)
    order, seen, stack = [], {function.entry}, [(function.entry, iter(blocks[function.entry].successors()))]
    while stack:
        label, children = stack[-1]
        child = next(children, None)
        if child is None:
            order.append(label)
            stack.pop()
        elif child not in seen and child in blocks:
            seen.add(child)
            stack.append((child, iter(blocks[child].successors())))
    order.reverse()
    # (what each block leaves in the registers: None until the block is seen, then {register: constant}; the meet of
    # its ways in is what all of them agree on, repeated until nothing changes)
    out = {label: None for label in order}

    def entering(label):
        if label == function.entry:
            return {}
        sources = [out[source] for source in predecessors.get(label, []) if source in out]
        known = None
        for found in sources:
            if found is None:
                continue
            known = dict(found) if known is None else {index: value for index, value in known.items()
                                                       if found.get(index) == value}
        return known or {}
    def after(statement, known):
        constants_after(statement, known, call_results, context)
        if isinstance(statement, ir.SetReg) and (getattr(statement, "origin", None), statement.index) in KEEP_SITES:
            known.pop(statement.index, None)    # (a pointer symbols.txt types there: it reads as that structure)
    changed = True
    rounds = 0
    while changed and rounds < 50:
        changed = False
        rounds += 1
        for label in order:
            known = entering(label)
            for statement in blocks[label].statements:
                after(statement, known)
            if known != out[label]:
                out[label] = known
                changed = True
    count = 0
    for label in order:
        known = entering(label)

        def change(node, known=known):
            if isinstance(node, ir.Load):
                address = ir.rebuild(node.address, lambda inner: known[inner.index]
                                     if isinstance(inner, ir.Reg) and inner.index in known
                                     and is_table(known[inner.index].value & 0xFFFFFF) else None)
                if address is not node.address and address != node.address:
                    return ir.Load(ir.rebuild(address, simplify_node), node.bits)
            return None
        for statement in blocks[label].statements + [blocks[label].end]:
            before = repr(statement)
            ir.map_statement(statement, change)
            if repr(statement) != before:
                count += 1
            if statement is not blocks[label].end:
                after(statement, known)
    return count


QUIET_EFFECTS = ("z80_block", "z80_cycles", "interrupts_on", "interrupts_off", "port_out")    # (constant_addresses)


def constant_addresses(function, call_results, context, is_address):
    """A memory access through a register that holds the same constant on every way to it, an address 'is_address' says
    is one of the program's variables ("ld hl,$83DF; dec (hl)" in one block, "ld a,(hl)" in the next one; "inc hl" and
    the next variable): the access reads or writes that address, as the C names it already, so that the register is no
    longer set for it. The constants follow what the registers are set to, a constant or one worked out from the known
    ones ("inc hl"), as table_bases follows them. Only the accesses' addresses change. Returns how many statements
    changed."""
    blocks = function.blocks
    predecessors = {}
    for label, block in blocks.items():
        for successor in block.successors():
            predecessors.setdefault(successor, []).append(label)
    order, seen, stack = [], {function.entry}, [(function.entry, iter(blocks[function.entry].successors()))]
    while stack:
        label, children = stack[-1]
        child = next(children, None)
        if child is None:
            order.append(label)
            stack.pop()
        elif child not in seen and child in blocks:
            seen.add(child)
            stack.append((child, iter(blocks[child].successors())))
    order.reverse()
    out = {label: None for label in order}

    def entering(label):
        if label == function.entry:
            return {}
        known = None
        for source in predecessors.get(label, []):
            found = out.get(source)
            if found is None:
                continue
            known = dict(found) if known is None else {index: value for index, value in known.items()
                                                       if found.get(index) == value}
        return known or {}

    def substituted(node, known):
        return ir.rebuild(ir.rebuild(node, lambda inner: known.get(inner.index) if isinstance(inner, ir.Reg) else None),
                          simplify_node)

    def after(statement, known):
        if isinstance(statement, ir.Effect) and statement.name in QUIET_EFFECTS:
            return    # (the timing model's and the interrupts': no register written)
        worked_out = None
        if isinstance(statement, ir.SetReg) and not isinstance(statement.value, ir.Const):
            worked_out = substituted(statement.value, known)
        constants_after(statement, known, call_results, context)
        if isinstance(worked_out, ir.Const):
            known[statement.index] = worked_out
    changed = True
    rounds = 0
    while changed and rounds < 50:
        changed = False
        rounds += 1
        for label in order:
            known = entering(label)
            for statement in blocks[label].statements:
                after(statement, known)
            if known != out[label]:
                out[label] = known
                changed = True
    count = 0
    for label in order:
        known = entering(label)

        def constant(address, known=known):
            if not any(isinstance(inner, ir.Reg) and inner.index in known for inner in ir.walk(address)):
                return None
            value = substituted(address, known)
            return value if isinstance(value, ir.Const) and is_address(value.value) else None

        def change(node):
            if isinstance(node, ir.Load):
                address = constant(node.address)
                if address is not None:
                    return ir.Load(address, node.bits)
            return None
        for statement in blocks[label].statements + [blocks[label].end]:
            before = repr(statement)
            if isinstance(statement, ir.Store):
                address = constant(statement.address)
                if address is not None:
                    statement.address = address
            ir.map_statement(statement, change)
            if repr(statement) != before:
                count += 1
            if statement is not blocks[label].end:
                after(statement, known)
    return count


def table_registers(function, flow, is_table):
    """A load through a register the same block set to a table's address plus an index ("ld hl,$106C; add hl,de;
    ld e,(hl); inc hl; ld d,(hl)"), where neither the register nor what the index is made of has changed since:
    the load reads at that sum, so that it reads as that table's element by its name (decompiler/memory.py).
    'is_table' says whether an expression is a table's address plus the rest. Only the loads change: the
    register keeps its value for anything else that uses it. Returns how many statements changed."""
    count = 0
    for block in function.blocks.values():
        held = {}    # {register: the table's address plus the rest it holds}

        def substituted(node):
            return ir.rebuild(node, lambda inner: held[inner.index]
                              if isinstance(inner, ir.Reg) and inner.index in held else None)

        def change(node):
            if isinstance(node, ir.Load):
                address = substituted(node.address)
                if address is not node.address and address != node.address:
                    return ir.Load(ir.rebuild(address, simplify_node), node.bits)
            return None
        for statement in block.statements + [block.end]:
            before = repr(statement)
            ir.map_statement(statement, change)
            if repr(statement) != before:
                count += 1
            if statement is block.end:
                break
            written, _ = writes_of(statement, flow)
            value = ir.rebuild(substituted(statement.value), simplify_node) \
                if isinstance(statement, ir.SetReg) else None
            held = {index: kept for index, kept in held.items() if ("r", index) not in written
                    and not any(("r", node.index) in written for node in ir.walk(kept) if isinstance(node, ir.Reg))}
            if value is not None and is_table(value) \
                    and not any(isinstance(node, ir.Load) or isinstance(node, ir.Reg) and node.index == statement.index
                                for node in ir.walk(value)):
                held[statement.index] = value
    return count


def fold_kept_constants(function, call_results, context):
    """A part of a register a partial write keeps, where the register holds the same constant on every way
    into the block (set before the branch the block is one side of): that constant (unpack's back offset,
    -1, kept above the halfword it reads: 0xFFFF0000u | the halfword). Returns how many writes changed."""
    blocks = function.blocks
    predecessors = {}
    for label, block in blocks.items():
        for successor in block.successors():
            predecessors.setdefault(successor, []).append(label)
    order, seen, stack = [], {function.entry}, [(function.entry, iter(blocks[function.entry].successors()))]
    while stack:
        label, children = stack[-1]
        child = next(children, None)
        if child is None:
            order.append(label)
            stack.pop()
        elif child not in seen and child in blocks:
            seen.add(child)
            stack.append((child, iter(blocks[child].successors())))
    order.reverse()
    out = {}
    changed = 0
    for label in order:
        sources = predecessors.get(label, [])
        # (a way in not followed yet, a loop's way back, says nothing is known)
        if label == function.entry or not sources or any(source not in out for source in sources):
            known = {}
        else:
            known = dict(out[sources[0]])
            for source in sources[1:]:
                known = {index: value for index, value in known.items() if out[source].get(index) == value}
        for statement in blocks[label].statements:
            value = statement.value if isinstance(statement, ir.SetReg) else None
            if isinstance(value, ir.Op) and value.name == "or":
                for kept in value.args:
                    if isinstance(kept, ir.Op) and kept.name == "and" and isinstance(kept.args[0], ir.Reg) \
                            and kept.args[0].index in known and isinstance(kept.args[1], ir.Const):
                        constant = known[kept.args[0].index]

                        def change(node, kept=kept, constant=constant):
                            return ir.Op("and", (constant, kept.args[1]), kept.bits) if node is kept else None
                        statement.value = ir.rebuild(ir.rebuild(value, change), simplify_node)
                        changed += 1
                        break
            constants_after(statement, known, call_results, context)
        out[label] = known
    return changed
