"""
Name:        expressions.py
Description: makes the statements of a function read as expressions: temporaries go into the place that
             uses them, constants fold, and register writes that keep bits nobody reads write the value
Version:     0.1.0
Created:     11-10-2026
Modified:    01-01-2027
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
from . import memory

# (instruction address, register) of the values symbols.txt says point at a structure ("local" lines with a
# type): such a register stays a variable where its one use is the address of a memory access, so that the
# access reads as the structure's field (decompile.py)
KEEP_SITES = set()
# the functions where a read of a device goes straight into the statement after it (held_numbers.py's: the number they
# keep makes such reads of what the rest of the program reads through a register)
DEVICE_READS_INLINE = set()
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


def fits(node, bits):
    """True when 'node' is known to be below 2 ** bits."""
    if isinstance(node, ir.Const):
        return node.value >> bits == 0
    if isinstance(node, ir.Op) and node.name in ("zext", "trunc", "fits"):
        inner = node.args[0] if node.name == "zext" else node
        return getattr(inner, "bits", 32) <= bits
    return getattr(node, "bits", 32) <= bits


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
    if cpu.current.slot_values and name in ("f.from32", "f.from64") and isinstance(args[0], ir.Op) \
            and args[0].name == ("f.bits32" if name == "f.from32" else "f.bits64"):
        # a float stored as its bits and loaded again (a spill through the stack): the float, as the store
        # rounds it
        inner = args[0].args[0]
        return ir.op("f.round32", (inner,), 64) if name == "f.from32" else inner
    if name in ("add", "sub", "and", "or", "xor") and all(value is not None for value in constants):
        a, b = constants
        value = {"add": a + b, "sub": a - b, "and": a & b, "or": a | b, "xor": a ^ b}[name]
        return ir.folded(value & mask_of(bits), bits, name, args)
    if name in ("zext", "trunc") and constants[0] is not None:
        return ir.folded(constants[0] & mask_of(bits), bits, name, args)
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
                return ir.folded((value & mask) >> count, bits, name, args)
            signed = value - (1 << bits) if (value >> (bits - 1)) & 1 else value
            return ir.Const((signed >> count) & mask, bits)
    if name == "shr" and constants[1] is not None and isinstance(args[0], ir.Op) and args[0].name == "or" \
            and isinstance(args[0].args[0], ir.Op) and args[0].args[0].name == "and" \
            and isinstance(args[0].args[0].args[1], ir.Const):
        # ((bc & ~0xFF) | c) >> 8: the part just written shifts out, and what is left is the rest kept
        kept, rest = args[0].args
        count = constants[1]
        keep = kept.args[1].value
        if count < bits and keep >> count == mask_of(bits) >> count and fits(rest, count):
            return ir.op("shr", (kept.args[0], args[1]), bits)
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
            return ir.op("add", (inner.args[0], ir.folded((inner.args[1].value + constants[1]) & mask_of(bits), bits,
                                                          "add", (inner.args[1], args[1]))), bits)
        if isinstance(inner, ir.Op) and inner.name == "add" and inner.bits == bits \
                and isinstance(inner.args[0], ir.Const):
            return ir.op("add", (ir.folded((inner.args[0].value + constants[1]) & mask_of(bits), bits, "add",
                                           (inner.args[0], args[1])), inner.args[1]), bits)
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


def read_next(value, statements, index, name):
    """True where 'value', one read of memory that may do something, set into temporary 'name' by statement 'index',
    goes into the statement after it alone, once, and that one reads no other memory: the read stays where it is."""
    following = statements[index + 1]
    if following is None or isinstance(following, (ir.Call, ir.Effect)) \
            or sum(isinstance(node, ir.Load) for node in ir.walk(value)) != 1 or temp_uses(following, name) != 1 \
            or any(temp_uses(other, name) for other in statements[index + 2:] if other is not None):
        return False
    return not any(isinstance(node, ir.Load) for expression in ir.statement_expressions(following)
                   for node in ir.walk(expression))


def kept_temp(name):
    """True if symbols.txt says what the temporary points at (KEEP_TEMPS)"""
    site = TEMP_SITE.fullmatch(name)
    return site is not None and (int(site.group(2), 16), site.group(1) + site.group(3)) in KEEP_TEMPS


def inline_block(block, flow, device_reads=False):
    """One pass over a block; returns True if a temporary went into its uses."""
    statements = block.statements
    everything = statements + [block.end]
    for index, statement in enumerate(statements):
        if not isinstance(statement, ir.SetTemp):
            continue
        name = statement.temp.name
        value = statement.value
        reads, memory, effect = direct_reads(value)
        if effect and not (device_reads and read_next(value, everything, index, name)):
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
        while inline_block(block, flow, function.name in DEVICE_READS_INLINE):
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

# whether a call (or an effect) that uses a register's value leaves it dead only where it always writes what is live
# of it afterwards (always_written). Off, one that may write any of it is taken as writing all of it, and the value a
# computed call's address needs may be lost where one of its functions leaves a part as it was
CALLS_MUST_WRITE = False

# whether a value goes into the rest a partial write keeps, or into what reads a part just written with the rest, as into
# any other use (the 053248's driver and the 68000's turn it on, and a sound program's profile with SOUND_PARTS_INLINED);
# off, a part of one value changed in place is a step of its own (inline_register_block)
PARTS_INLINED = False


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


def always_written(statement, flow):
    """The parts a call or an effect writes whatever happens in it, or None for another statement."""
    if isinstance(statement, ir.Call):
        return flow.call_effect(statement)[2]
    if isinstance(statement, ir.Effect):
        return flow.effect(statement)[2]
    return None


def value_bits(node, earlier, depth=0):
    """(how many low bits are known zero, how many bits the value fits in) of an expression, following the
    registers through 'earlier' (register -> (its value where it was last written in the block, and the
    'earlier' of that write)): the screen's index, a byte, turned round by 19 bits has its low 19 bits zero."""
    bits = getattr(node, "bits", 32)
    low, width = 0, bits
    if isinstance(node, ir.Const):
        low = bits if node.value == 0 else (node.value & -node.value).bit_length() - 1
        width = node.value.bit_length()
    elif isinstance(node, ir.Reg) and node.index in earlier and depth < 8:
        value, before = earlier[node.index]
        low, width = value_bits(value, before, depth + 1)
    elif isinstance(node, ir.Load):
        width = node.bits
    elif isinstance(node, ir.Op):
        name, args = node.name, node.args
        found = [value_bits(arg, earlier, depth) for arg in args]
        if name in ("zext", "fits"):
            low, width = found[0][0], min(found[0][1], getattr(args[0], "bits", 32))
        elif name == "trunc":
            low, width = min(found[0][0], bits), min(found[0][1], bits)
        elif name == "shl" and isinstance(args[1], ir.Const):
            low, width = found[0][0] + args[1].value, found[0][1] + args[1].value
        elif name == "shr" and isinstance(args[1], ir.Const):
            low, width = max(0, found[0][0] - args[1].value), max(0, found[0][1] - args[1].value)
        elif name == "and":
            low, width = max(found[0][0], found[1][0]), min(found[0][1], found[1][1])
        elif name in ("or", "xor"):
            low, width = min(found[0][0], found[1][0]), max(found[0][1], found[1][1])
        elif name == "add":
            low, width = min(found[0][0], found[1][0]), max(found[0][1], found[1][1]) + 1
        elif name == "mul" and isinstance(args[1], ir.Const):
            low, width = found[0][0] + found[1][0], found[0][1] + found[1][1]
    width = min(width, bits)
    return (bits if width == 0 else min(low, bits)), width


def reads_kept(statement, register, keep):
    """True if 'statement' reads bits of the register a partial write that keeps 'keep' kept, as a value."""
    found, temps = set(), {}
    for expression in ir.statement_expressions(statement):
        bits = statement.bits if isinstance(statement, ir.Store) and expression is statement.value else 32
        dataflow.demanded(expression, dataflow.width(bits), found, temps)
    # (a flag the statement reads too, ("f", name), has no part)
    return any(variable[:2] == ("r", register) and keep & bits for variable in found if len(variable) == 3
               for part, bits in dataflow.PARTS if variable[2] == part)


def registers_before(statements, position):
    """For value_bits: each register's last write among statements[:position], with what was written
    before that one."""
    earlier = {}
    for statement in statements[:position]:
        if isinstance(statement, ir.SetReg):
            before = earlier
            earlier = dict(before)
            earlier[statement.index] = (statement.value, before)
        elif isinstance(statement, (ir.Call, ir.Effect)):
            earlier = {}    # (a call may write any of them)
    return earlier


def written_bits(keep):
    """How many low bits a partial write that keeps 'keep' writes."""
    return (keep & -keep).bit_length() - 1 if keep else 32


def inline_register_block(block, flow, after, context):
    """One pass: a register set and then read once, and dead after that read, goes into the reading
    statement. Not a value into the rest a partial write of a new value keeps, unless the part that write
    replaces is zero in that value (value_bits: a byte shifted up past it, the screen's index turned round), or
    the rest is (fork_branch_sprite's width, a halfword, under the width bits: r14 = the bits):
    read_switches_and_analog shifts the A/D converter's bits in a step at a time (reading <<= 1, then its low
    byte the next read), road_row_pair_draw turns its pair round, then writes its low half; nor a part of the
    register written with a new value into what reads the rest it keeps too as a value, not an address
    (test_mode_bookkeeping_draw_histogram's cell: its attribute kept, its character the letter; the A/D
    converter's next shift): each is the original's own step, a part of one value changed in place. Returns
    True if something changed."""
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
        always = always_written(user, flow) if CALLS_MUST_WRITE and use < len(statements) else None
        if use < len(statements) and (always is not None or not writes_register(user, flow, register)):
            live = after.get(id(user))
            if live is None or any(variable[0] == "r" and variable[1] == register and variable not in (always or ())
                                   for variable in live):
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

        if isinstance(user, ir.SetReg) and user.index == register and not PARTS_INLINED:
            _, written, keep = dataflow.partial_write(user)
            low, width = value_bits(value, registers_before(statements, index))
            if keep and ir.Reg(register) not in set(ir.walk(written)) and not isinstance(value, ir.Reg) \
                    and low < written_bits(keep) < width:
                continue    # (the rest a partial write of a new value keeps, where neither the part it writes nor
                            # that rest was 0; a copy of another register is a place in its page: LINKED)
        _, rest, keep = dataflow.partial_write(statement)
        if keep and not PARTS_INLINED and ir.Reg(register) not in set(ir.walk(rest)) \
                and (isinstance(user, ir.Store) or isinstance(user, ir.SetReg) and user.index == register) \
                and not in_address(user, register) and reads_kept(user, register, keep):
            low, width = value_bits(ir.Reg(register), registers_before(statements, index))
            if low < written_bits(keep) < width:
                continue    # (a new value in place of a part that was not 0, stored or worked on with the rest,
                            # which is not 0 either: a step of its own)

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


# ---- what a stack slot holds, into what reads it ----

def slot_ranges(function):
    """The (offset, bytes) of every stack slot a function reads or writes."""
    found = set()
    for block in function.blocks.values():
        for statement in block.statements + [block.end]:
            if isinstance(statement, ir.SetStack):
                found.add((statement.offset, statement.bits // 8))
            for expression in ir.statement_expressions(statement):
                for node in ir.walk(expression):
                    if isinstance(node, ir.Stack):
                        found.add((node.offset, node.bits // 8))
    return found


def whole_slots(function):
    """The offsets of the 32-bit slots no other access overlaps: one variable each, always read and written
    whole (a slot a double fills and two words read, or a byte of one, is not one of them)."""
    ranges = sorted(slot_ranges(function))
    found = set()
    for offset, size in ranges:
        if size == 4 and all(other == offset or offset + size <= other or other + other_size <= offset
                             for other, other_size in ranges if (other, other_size) != (offset, size)):
            found.add(offset)
    return found


def slot_reads(statement, offset):
    """How many times a statement's expressions read the stack slot at 'offset'."""
    count = 0
    for expression in ir.statement_expressions(statement):
        for node in ir.walk(expression):
            if isinstance(node, ir.Stack) and node.offset == offset:
                count += 1
    return count


def slot_live(live, offset):
    return live is None or any(variable[0] == "s" and variable[1] == offset for variable in live)


def implicit_slot_reads(statement, flow, offset):
    """True if a call or effect reads the stack slot without an expression saying so."""
    if isinstance(statement, ir.Call):
        reads = flow.call_effect(statement)[0]
    elif isinstance(statement, ir.Effect):
        reads = flow.effect(statement)[0]
    else:
        return False
    return any(variable[0] == "s" and variable[1] == offset for variable in reads)


def inline_slot_block(block, flow, after, whole):
    """One pass: a stack slot set and then read once, and dead after that read, goes into the reading
    statement (a value that waits in the stack for the next instruction: a float stored and loaded, a
    pointer put away for one read). Returns True if something changed."""
    statements = block.statements
    everything = statements + [block.end]
    for index, statement in enumerate(statements):
        if not isinstance(statement, ir.SetStack) or statement.offset not in whole:
            continue
        offset = statement.offset
        value = statement.value
        reads, memory, effect = direct_reads(value)
        if effect or ("s", offset) in reads:
            continue
        use = None
        for position in range(index + 1, len(everything)):
            other = everything[position]
            if position < len(statements) and implicit_slot_reads(other, flow, offset):
                break
            count = slot_reads(other, offset)
            written = ("s", offset) in writes_of(other, flow)[0]
            if count:
                if use is not None or (count > 1 and not cheap(value)):
                    use = None
                    break
                use = position
                if position == len(statements) or written:
                    break
                continue
            if position < len(statements) and written:
                break
        if use is None:
            continue
        user = everything[use]
        # dead after its use: the use writes it again, or nothing reads it later
        if use < len(statements):
            if ("s", offset) not in writes_of(user, flow)[0] and slot_live(after.get(id(user)), offset):
                continue
        elif slot_live(after.get(("end", id(block))), offset):
            continue
        movable = True
        for between in everything[index + 1:use]:
            written, writes_memory = writes_of(between, flow)
            if reads & written or (memory and writes_memory):
                movable = False
                break
        if not movable:
            continue

        def change(node, offset=offset, value=value):
            return value if isinstance(node, ir.Stack) and node.offset == offset else None
        ir.map_statement(user, change)
        del statements[index]
        return True
    return False


def inline_slots(function, flow, after):
    """Each 32-bit stack slot set and read once in a block goes into its reader (inline_slot_block)."""
    whole = whole_slots(function)
    changed = 0
    if not whole:
        return changed
    for block in function.blocks.values():
        while inline_slot_block(block, flow, after, whole):
            changed += 1
    return changed


def forward_slot_copies(function, flow, context):
    """A stack slot that holds a copy of a register or a constant (an argument put away, a pointer saved
    for after a call) reads as the register, or the constant, where the register has not been written since
    on any way there: the slot is a place the compiler needed, not a variable of the function. What is left
    of the slot's stores, nothing reading them, goes with the dead statements (cleanup.py). Returns how many
    reads changed."""
    whole = whole_slots(function)
    if not whole:
        return 0

    def kill(state, written):
        for variable in written:
            if variable[0] == "r":
                for offset in [offset for offset, held in state.items()
                               if isinstance(held, ir.Reg) and held.index == variable[1]]:
                    del state[offset]
            elif variable[0] == "s":
                state.pop(variable[1], None)

    def step(statement, state):
        written = writes_of(statement, flow)[0]
        if isinstance(statement, ir.SetStack):
            # (the value of this statement was read before it, with the state of before it)
            kill(state, written)
            held = statement.value
            if statement.offset in whole and statement.bits == 32 and (
                    isinstance(held, ir.Const) and held.bits == 32 or isinstance(held, ir.Reg) and held.bits == 32
                    and cpu.kept(held.index) and held.index not in context):
                state[statement.offset] = held
        else:
            kill(state, written)

    def replace(statement, state):
        if not state:
            return 0
        done = [0]

        def change(node):
            if isinstance(node, ir.Stack) and node.bits == 32 and node.offset in state:
                done[0] += 1
                return state[node.offset]
            return None
        ir.map_statement(statement, change)
        return done[0]

    start = {function.entry: {}}
    pending = [function.entry]
    while pending:
        label = pending.pop()
        state = dict(start[label])
        for statement in function.blocks[label].statements:
            # (a write that replaces a read of what the state holds: the state is of before the statement)
            step(statement, state)
        for successor in function.blocks[label].successors():
            old = start.get(successor)
            if old is None:
                start[successor] = dict(state)
                pending.append(successor)
                continue
            merged = {offset: held for offset, held in old.items() if state.get(offset) == held}
            if merged != old:
                start[successor] = merged
                pending.append(successor)
    changed = 0
    for label, state in start.items():
        state = dict(state)
        block = function.blocks[label]
        for statement in block.statements:
            changed += replace(statement, state)
            step(statement, state)
        changed += replace(block.end, state)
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
            if (isinstance(holder, ir.Switch) or memory.INDEX_SWITCHES) \
                    and table_read_index(statements, position, holder, flow):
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
    """"r0 = table[index]; ...; jump to r0" (a table of code addresses, 099C1C), or a call through r0 so
    (road_object_stream_read's command, with memory.INDEX_SWITCHES): the index is kept in a temporary where the table is read, and the jump
    goes to table + index * 4 read with it, so that the switch reads the index (emit.switch_index) even when what
    the index was worked out from changes before the jump. The read has to be in the jump's block (a temporary
    lives in its block); one in the block before is emit.FunctionWriter.index_switch_across's. True if it did
    that."""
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
    (a call that hands it back, an effect, or the global context registers after any call). With
    memory.CONSTANTS_ACROSS, a constant the register holds at the end of every block that leads to a block
    (blocks_in_order's order: a loop's way back says nothing is known) is the address of that block's reads and
    writes of memory at the register alone. Returns how many reads changed."""
    changed = 0
    across = memory.CONSTANTS_ACROSS
    order, predecessors = blocks_in_order(function) if across else (list(function.blocks), {})
    out = {}
    for label in order:
        block = function.blocks[label]
        known = {}
        inherited = {}    # (the constants held on every way in: memory.CONSTANTS_ACROSS)
        sources = predecessors.get(label, [])
        if across and label != function.entry and sources and all(source in out for source in sources):
            inherited = {index: value for index, value in out[sources[0]].items()
                         if all(out[source].get(index) == value for source in sources[1:])}

        def change(node, known=known):
            if isinstance(node, ir.Reg) and node.index in known:
                return known[node.index]
            return None

        def at_address(node, inherited=inherited):
            if isinstance(node, ir.Load) and isinstance(node.address, ir.Reg) and node.address.index in inherited:
                return ir.Load(inherited[node.address.index], node.bits)
            return None
        for statement in block.statements:
            before = repr(statement)
            if inherited:
                ir.map_statement(statement, at_address)
                if isinstance(statement, ir.Store) and isinstance(statement.address, ir.Reg) \
                        and statement.address.index in inherited:
                    statement.address = inherited[statement.address.index]
                if repr(statement) != before:
                    function.addresses_across = getattr(function, "addresses_across", 0) + 1
            if known:
                ir.map_statement(statement, change)
                ir.map_statement(statement, simplify_node)
            if repr(statement) != before:
                changed += 1
            if isinstance(statement, ir.SetReg):
                inherited.pop(statement.index, None)
                if isinstance(statement.value, ir.Const):
                    known[statement.index] = statement.value
                else:
                    known.pop(statement.index, None)
            elif isinstance(statement, ir.Call):
                for index in set(call_results.get(id(statement), ())) | set(context):
                    known.pop(index, None)
                    inherited.pop(index, None)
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
                if inherited and statement.name not in ("z80_block", "z80_cycles"):
                    inherited.clear()    # (an effect other than the Z80's time passing may write any register)
        if known:
            before = repr(block.end)
            ir.map_statement(block.end, change)
            ir.map_statement(block.end, simplify_node)
            if repr(block.end) != before:
                changed += 1
        out[label] = {**inherited, **known}
    return changed


def blocks_in_order(function):
    """(the labels of the function's blocks, each reached from its entry before the blocks it leads to but by a loop's
    way back, reverse postorder, then those not reached; {label: the labels of the blocks that lead to it})."""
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
    return order + [label for label in blocks if label not in seen], predecessors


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


STEP_FOLDS = set()    # (the functions with a register moved on from a kept pointer plus a constant: FOLDED_STEP_PLACES)


def fold_step_places(function, context):
    """memory.FOLDED_STEP_PLACES: in each block, a register set to a context register plus a constant (screen + 19F),
    read only as the whole address of a load or a store, then moved on by a constant (+1) before the block ends, with
    no call, effect or write of either register between: the reads are of the context register plus the constant,
    and the move sets the register to the context register plus both (screen + 1A0); the first value is then read by
    nothing, which cleanup leaves out. Returns how many moves changed."""
    changed = 0
    for block in function.blocks.values():
        held = {}    # register -> (context register, constant, [the statements that read it as an address])
        for statement in block.statements:
            if isinstance(statement, ir.SetReg) and statement.index in held:
                base, constant, readers = held.pop(statement.index)
                value = statement.value
                if isinstance(value, ir.Op) and value.name == "add" and value.bits == 32 \
                        and value.args[0] == ir.Reg(statement.index) and isinstance(value.args[1], ir.Const):
                    place = ir.Op("add", (ir.Reg(base), ir.Const(constant, 32)), 32)
                    for reader in readers:
                        if isinstance(reader, ir.Store):
                            reader.address = place
                        else:
                            reader.value = ir.Load(place, reader.value.bits)
                    statement.value = ir.Op("add", (ir.Reg(base), ir.Const(
                        (constant + value.args[1].value) & 0xFFFFFFFF, 32)), 32)
                    changed += 1
                    continue
            for index, (base, constant, readers) in list(held.items()):
                if isinstance(statement, (ir.SetReg, ir.SetTemp)) and getattr(statement, "index", None) == base:
                    del held[index]
                    continue
                if isinstance(statement, ir.Store) and statement.address == ir.Reg(index) \
                        and ir.Reg(index) not in ir.walk(statement.value):
                    readers.append(statement)
                    continue
                if isinstance(statement, ir.SetTemp) and isinstance(statement.value, ir.Load) \
                        and statement.value.address == ir.Reg(index):
                    readers.append(statement)
                    continue
                if not isinstance(statement, (ir.SetReg, ir.SetTemp, ir.SetFlag, ir.Store)) \
                        or any(node == ir.Reg(index) for expression in ir.statement_expressions(statement)
                               for node in ir.walk(expression)):
                    del held[index]    # (another read, or a call or an effect that may change the registers)
            if isinstance(statement, ir.SetReg):
                value = statement.value
                held.pop(statement.index, None)
                if isinstance(value, ir.Op) and value.name == "add" and value.bits == 32 \
                        and isinstance(value.args[0], ir.Reg) and value.args[0].index in context \
                        and value.args[0].index != statement.index and statement.index not in context \
                        and isinstance(value.args[1], ir.Const):
                    held[statement.index] = (value.args[0].index, value.args[1].value & 0xFFFFFFFF, [])
    if changed:
        STEP_FOLDS.add(function.name)
    return changed


def check_step_places():
    """Stops the decompile where a function of memory.FOLDED_STEP_PLACES has no register moved on from a context
    register plus a constant."""
    for name in sorted(memory.FOLDED_STEP_PLACES - STEP_FOLDS):
        raise SystemExit(f"FOLDED_STEP_PLACES: {name}: no register set to a context register plus a constant, read only "
                         "as an address, is moved on by a constant in a block")
