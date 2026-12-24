"""
Name:        cprint.py
Description: prints IR expressions as plain C, with casts and parentheses only where the value needs them
Version:     0.1.1
Created:     11-10-2026
Modified:    23-12-2026
Author:      Sebastian Toyos

An IR value has a width; C has its integer types and promotions. Every printed value says whether it
equals the IR value exactly (no bits set above its width, never negative) and what C type it has: uint32_t,
uint64_t, or int (what uint8_t and uint16_t promote to). Most operators only need their operands right in
the low bits (addition, logic, a left shift: "modular"), so a value is truncated only where a comparison,
a right shift, a division or a function needs it exact. Assignments do the rest: every variable has the
type of its width. Arithmetic that could overflow an int is done in uint32_t.
"""
import re

from v60 import ir

from . import bit_fields
from . import cpu
from . import floats

UNSIGNED = {8: "uint8_t", 16: "uint16_t", 32: "uint32_t", 64: "uint64_t"}
SIGNED = {8: "int8_t", 16: "int16_t", 32: "int32_t", 64: "int64_t"}
PORT_NAMES = {}    # I/O port -> its name, for a processor with ports (tools/decompile_sound.py)

# C precedence: higher binds tighter
PRIMARY, UNARY, MULTIPLY, ADD, SHIFT, RELATION, EQUALITY = 16, 15, 13, 12, 11, 10, 9
BIT_AND, BIT_XOR, BIT_OR, LOGICAL_AND, LOGICAL_OR, CONDITIONAL = 8, 7, 6, 5, 4, 3
BITWISE = {BIT_AND, BIT_XOR, BIT_OR}


PART = re.compile(r"A([ST])(8|16|32)\((.*?)(?:, (\d+))?\)$")
INSIDE = set()    # the AS/AT accesses (their C) that lie inside the field or variable they are written over
# whether (x & ~M) | M, a part of a value set to all ones (st, moveq #-1 to a byte) with the rest kept, reads x | M:
# off by default; the 68000's (m68000/emit.py, the profile's MASK_FILLS)
MASK_FILLS = False
# casts that cut or widen nothing, left out where the value is known to fit (off by default; the 68000's,
# m68000/emit.py, the profile's CAST_BOUNDS): every printed value knows how many bits it can have (Value.bound), and
# a cut to a width it fits in, a widening to 32 bits before a shift or a sum that cannot reach the sign bit, and a
# sign extension of a value below the sign bit are written as the value itself
CAST_BOUNDS = False
# the casts C makes by itself (off by default; the profile's CAST_IMPLICIT, read by emit.py): a value that goes into
# a narrower variable, or is passed to a narrower parameter, is not cast to its width first
CAST_IMPLICIT = False
# a part of a value that a shift leaves nothing of, left out (off by default; the 68000's, m68000/emit.py, the profile's
# SHIFTED_OUT): (x << 16) | (x >> 16) of a 16-bit x is x << 16
SHIFTED_OUT = False
# the parts of a value a mask leaves nothing of, left out, and the mask with them where it then changes nothing (off by
# default; the profile's MASKED_OUT): ((x << 16) | (x >> 16)) & ~0xFFFFu is x << 16, ((x & ~0xFFu) | y) & 0xFu is y & 0xFu
MASKED_OUT = False
# whether a value put together from parts of others, shifted as they come, is said by its parts (bit_fields.py): False by
# default; the profile's BIT_FIELDS
BIT_FIELDS = False
# a number a "constant" line names, compared as a signed one, is cast (its #define has no sign); m68000/emit.py sets it
# from the profile's SIGNED_ELEMENTS, off by default
SIGNED_NUMBERS = False
BOOLEAN = ("eq", "ne", "lt", "le", "ult", "ule", "lor", "land")


def part(bits, name, offset, whole):
    """C of an access of 'bits' at byte 'offset' of 'name', a field or variable of 'whole' bits that has no
    name for that part of it: AS8(x) for the first byte, AT8(x, 1) for the second. An access that reaches
    past the end of it (the 32 bits from a halfword on, two fields copied at once) is written the same way,
    but only the ones inside it read as a part of its value (part_read). The macros take the place of the part in
    the host's memory, which is little endian: for a big-endian CPU (cpu.byte_order), whose memory the runtime
    keeps the other way round (m68000/emit.py), the part 'offset' bytes into the CPU's value is that many bytes
    from the host's end of it."""
    inside = offset * 8 + bits <= whole and bits < whole
    if cpu.current.byte_order == "big":
        offset = whole // 8 - bits // 8 - offset
    text = f"AS{bits}({name})" if offset == 0 else f"AT{bits}({name}, {offset})"
    if inside:
        INSIDE.add(text)
    return text


def part_read(text):
    """A read of a part of a wider field or variable that has no name of its own (AS8(x): its first byte,
    AT8(x, 1): its second) as C: (uint8_t)x, (uint8_t)(x >> 8u); None for any other text, and for an access
    that reaches past the end of the field or variable (it reads more than its value)."""
    match = PART.match(text)
    if match is None or text.count("(") != text.count(")") or text not in INSIDE:
        return None
    kind, bits, inner, offset = match.groups()
    # the macro's argument is everything up to its last ', N)' (or ')'): it may hold calls and commas
    inner = text[4 if bits == "8" else 5:-1]
    if kind == "T":
        inner, offset = inner.rsplit(", ", 1)
        return f"(uint{bits}_t)({inner} >> {int(offset) * 8}u)"
    return f"(uint{bits}_t){inner}"




def possible_bits(node):
    """The bits of 'node' that may be set, from what it is made of"""
    whole = (1 << node.bits) - 1
    if isinstance(node, ir.Const):
        return node.value & whole
    if not isinstance(node, ir.Op):
        return whole
    name, args = node.name, node.args
    if name in ("zext", "trunc", "fits"):
        return possible_bits(args[0]) & whole
    if name in ("shl", "shr") and isinstance(args[1], ir.Const) and args[1].value < 64:
        value = possible_bits(args[0])
        return (value << args[1].value if name == "shl" else value >> args[1].value) & whole
    if name == "and":
        return possible_bits(args[0]) & possible_bits(args[1]) & whole
    if name in ("or", "xor"):
        return (possible_bits(args[0]) | possible_bits(args[1])) & whole
    return whole


def masked(node):
    """'node', a value and a constant mask, without what the mask leaves nothing of (MASKED_OUT); None as it is"""
    value, mask = node.args
    if not (isinstance(mask, ir.Const) and isinstance(value, ir.Op) and value.name == "or" and value.bits == node.bits):
        return None
    kept = [arg for arg in value.args if possible_bits(arg) & mask.value]
    if len(kept) != 1:
        return None
    if not possible_bits(kept[0]) & ~mask.value:
        return kept[0]
    return ir.Op("and", (kept[0], mask), node.bits)


def bitwise_merge(node):
    """(x & ~M) | low, where low is x's low part (the bits M) worked out with |, & or ^ at that width: the same
    operation on all of x (x | (y & M), x & (y | ~M), x ^ (y & M)); None for anything else."""
    if not (isinstance(node, ir.Op) and node.name == "or" and node.bits <= 64):
        return None
    bits = node.bits
    full = (1 << bits) - 1
    for keep, low in ((node.args[0], node.args[1]), (node.args[1], node.args[0])):
        if not (isinstance(keep, ir.Op) and keep.name == "and" and isinstance(keep.args[1], ir.Const)):
            continue
        if MASK_FILLS and isinstance(low, ir.Const) and low.value & full == full & ~keep.args[1].value:
            # (the part it clears, set to all ones: x | M)
            return ir.op("or", (keep.args[0], ir.Const(low.value & full, bits)), bits)
        operation = low.args[0] if isinstance(low, ir.Op) and low.name == "zext" else None
        if not (isinstance(operation, ir.Op) and operation.name in ("or", "and", "xor")):
            continue
        low_mask = (1 << operation.bits) - 1
        if keep.args[1].value != full & ~low_mask:
            continue
        whole = keep.args[0]
        narrow = ir.trunc(whole, operation.bits)
        if narrow not in operation.args:
            continue
        other = operation.args[1] if operation.args[0] == narrow else operation.args[0]
        if isinstance(other, ir.Const):
            # a number: the bits it sets or keeps, folded (mixer_bits | 4u, x & 0xFFFFFFF0u)
            value = other.value & low_mask
            return ir.op(operation.name, (whole, ir.Const(value | (full & ~low_mask) if operation.name == "and"
                                                         else value, bits)), bits)
        other = ir.zext(other, bits)
        if operation.name == "and":
            other = ir.op("or", (other, ir.Const(full & ~low_mask, bits)), bits)
        return ir.op(operation.name, (whole, other), bits)
    return None


def fits8(node):
    """True if 'node' holds no more than 8 bits: a byte read, a value cut or widened from 8 bits or fewer, a
    small number."""
    if isinstance(node, ir.Const):
        return node.value <= 0xFF
    if isinstance(node, ir.Load):
        return node.bits <= 8
    if isinstance(node, ir.Op) and node.name in ("zext", "fits", "trunc"):
        return getattr(node.args[0], "bits", 32) <= 8 or (node.name in ("fits", "trunc") and node.bits <= 8)
    return getattr(node, "bits", 32) <= 8


def fits16(node):
    """True if 'node' holds no more than 16 bits: a halfword read, a value cut or widened from 16 bits or
    fewer, a mask of them, a small number."""
    if isinstance(node, ir.Const):
        return node.value <= 0xFFFF
    if isinstance(node, ir.Load):
        return node.bits <= 16
    if isinstance(node, ir.Op) and node.name in ("zext", "fits", "trunc"):
        return getattr(node.args[0], "bits", 32) <= 16 or (node.name in ("fits", "trunc") and node.bits <= 16)
    if isinstance(node, ir.Op) and node.name == "and":
        return any(isinstance(arg, ir.Const) and arg.value <= 0xFFFF for arg in node.args)
    return getattr(node, "bits", 32) <= 16

class Value:
    """Printed C for an IR value. 'signed' is the width of a value the C already holds as a signed number
    of that width (a signed field, a sign extension), 0 otherwise: a signed comparison needs no cast."""
    __slots__ = ("text", "prec", "exact", "ctype", "signed", "bound")

    def __init__(self, text, prec, exact, ctype, signed=0, bound=None):
        self.text = text
        self.prec = prec
        self.exact = exact
        self.ctype = ctype
        self.signed = signed
        self.bound = bound    # (CAST_BOUNDS) the C value is below 2 ** bound, never negative; None: not known


def inverted_mask(value, bits):
    """'~0x4000u' for an and mask that is shorter written as the bits it clears, or None."""
    mask = (1 << bits) - 1
    value &= mask
    cleared = ~value & ((1 << 64) - 1 if bits == 64 else 0xFFFFFFFF)
    if bits < 32:
        cleared &= mask
    if not cleared or cleared == mask:
        return None
    if len(f"{cleared:X}") >= len(f"{value:X}"):
        return None
    return f"~{literal(cleared, 64 if bits == 64 else 32)}"


def narrow_source(node):
    """How many bits a value really has: a zero extension of a halfword has 16 (a product of it and a
    small constant cannot overflow an int)."""
    while isinstance(node, ir.Op) and node.name in ("zext", "fits"):
        node = node.args[0]
    return node.bits


def literal(value, bits):
    if bits == 64:
        return f"0x{value:X}ull"
    return f"{value}u" if value < 10 else f"0x{value:X}u"


def signed_literal(value, bits):
    """A constant read as a signed number of 'bits' bits."""
    if value >= 1 << (bits - 1):
        value -= 1 << bits
    if bits == 64:
        return f"{value}ll"
    if value == -(1 << 31):
        return "INT32_MIN"
    return str(value) if -10 < value < 10 else (f"0x{value:X}" if value >= 0 else f"-0x{-value:X}")


class Printer:
    """Prints expressions through 'names': register(index), flag(name), temp(temp) -> (C name, bits),
    slot(node) -> (C name, bits)."""

    def __init__(self, names):
        self.names = names

    # ---- what callers ask for ----

    def any(self, node):
        """The value right in its low node.bits bits."""
        return self.emit(node)

    def limit(self, value, node):
        """(CAST_BOUNDS) the number of bits the C value of 'node', printed as 'value', can have (it is below 2 ** that,
        never negative), or None when it is not known: what the value says of itself, and for an exact one its width."""
        if not CAST_BOUNDS or value.signed or node.bits > 32:
            return None
        if value.bound is None:
            return node.bits if value.exact else None
        return min(value.bound, node.bits) if value.exact else value.bound

    def exact(self, node):
        value = self.emit(node)
        if value.exact:
            return value
        bits = node.bits
        if CAST_BOUNDS and bits <= 32:
            fits = self.limit(value, node)
            if fits is not None and fits <= bits:
                # (it holds no more bits than the cut keeps: nothing to cut)
                return Value(value.text, value.prec, True, value.ctype, 0, fits)
        if bits == 1:
            return Value(f"{self.wrap(value, BIT_AND)} & 1u", BIT_AND, True, "u32" if value.ctype == "u32" else value.ctype)
        return Value(f"({UNSIGNED[bits]}){self.wrap(value, UNARY)}", UNARY, True,
                     "u64" if bits == 64 else ("u32" if bits == 32 else "int"))

    def unsigned(self, node):
        """Exact, in an unsigned C type at least 32 bits wide (safe to shift, multiply, divide)."""
        value = self.exact(node)
        if value.ctype in ("u32", "u64"):
            return value
        if CAST_BOUNDS and value.bound is not None and value.bound <= 31:
            return value    # (an int that is not negative: shifting, dividing it is what the unsigned does)
        return Value(f"(uint32_t){self.wrap(value, UNARY)}", UNARY, True, "u32", 0, value.bound)

    def text(self, node, exact=False):
        return (self.exact(node) if exact else self.any(node)).text

    def condition(self, node):
        """A branch condition: the parentheses of "if" come from the caller."""
        return self.exact(node).text

    # ---- helpers ----

    @staticmethod
    def wrap(value, prec):
        """The value's text, in parentheses if it binds looser than 'prec' (or mixes with bitwise ops)."""
        if value.prec < prec or (prec in BITWISE and value.prec != prec and value.prec < UNARY):
            return f"({value.text})"
        return value.text

    @staticmethod
    def operand(value):
        """A shifted value: in parentheses when it is itself an operation (a + b << 1 reads wrong)."""
        return value.text if value.prec >= UNARY else f"({value.text})"

    @staticmethod
    def joined(left, right):
        if "u64" in (left.ctype, right.ctype):
            return "u64"
        if "u32" in (left.ctype, right.ctype):
            return "u32"
        return "int"

    # ---- the cases ----

    def emit(self, node):
        if isinstance(node, ir.Const):
            return Value(literal(node.value, node.bits), PRIMARY, True, "u64" if node.bits == 64 else "u32", 0,
                         (node.value & ir.MASKS[node.bits]).bit_length() if node.bits <= 32 else None)
        if isinstance(node, ir.Reg):
            name, bits = self.names.register_node(node)
            kind = self.float_kind(node)
            if kind is not None:
                return Value(name, PRIMARY, True, kind)
            return Value(name, PRIMARY, True, "u32" if bits == 32 else "int", 0, bits if bits <= 32 else None)
        if isinstance(node, ir.Flag):
            return Value(self.names.flag(node.name), PRIMARY, True, "u32", 0, 1)
        if isinstance(node, ir.Control):
            return Value(self.names.control(node.name), PRIMARY, True, "int")
        if isinstance(node, ir.Temp):
            name, bits = self.names.temp(node)
            kind = self.float_kind(node)
            if kind is not None:
                return Value(name, PRIMARY, True, kind)
            return Value(name, PRIMARY, True, "u64" if bits == 64 else ("u32" if bits == 32 else "int"), 0,
                         bits if bits <= 32 else None)
        if isinstance(node, ir.Stack):
            name, bits = self.names.slot(node)
            return Value(name, PRIMARY, True, "u32" if bits == 32 else "int", 0, bits if bits <= 32 else None)
        if isinstance(node, ir.Load):
            ctype = "u64" if node.bits == 64 else ("u32" if node.bits == 32 else "int")
            named = self.names.memory(node)
            if named is not None:
                text, signed = named
                part = part_read(text)
                if part is not None:
                    return Value(part, UNARY, True, ctype, 0, node.bits)
                if signed:
                    return Value(text, PRIMARY, False, "int", node.bits)
                return Value(text, PRIMARY, True, ctype, 0, node.bits)
            device = getattr(self.names, "device_register", None)
            device = device(node.address.value & 0xFFFFFF) if device and isinstance(node.address, ir.Const) else None
            if device is not None:
                return Value(f"io_read{node.bits}({device})", PRIMARY, True, ctype, 0, node.bits)    # (a register of a device)
            register = self.names.board_register(node.address.value & 0xFFFFFF) \
                if isinstance(node.address, ir.Const) else None
            address = register or self.any(node.address).text
            return Value(f"mem_read{node.bits}({address})", PRIMARY, True, ctype, 0, node.bits)
        if isinstance(node, ir.Op):
            value = self.operator(node)
            if CAST_BOUNDS and value.bound is None and node.name in BOOLEAN:
                value.bound = 1
            return value
        raise TypeError(f"not an expression: {node!r}")

    def float_kind(self, node):
        """"f32" or "f64" for a register or temporary that holds a floating-point value (floats.py)."""
        finder = getattr(self.names, "float_kind", None)
        return finder(node) if finder is not None else None

    def operator(self, node):
        name, args, bits = node.name, node.args, node.bits
        if name.startswith("f."):
            return floats.operator(self, node)
        if name in ("eq", "ne") and floats.is_compare(args[0]) and args[1] == ir.Const(0, 1):
            # a floating-point test said the other way round: its outcomes left out
            return self.emit(floats.complement(args[0]) if name == "eq" else args[0])
        if name == "trunc":
            # the low bits are the value; exact() cuts it where that matters
            value = self.any(args[0])
            return Value(value.text, value.prec, False, value.ctype, 0, self.limit(value, args[0]))
        if name == "fits":
            # known to be within 'bits' already (knownbits.py): nothing to cut
            value = self.exact(args[0])
            return Value(value.text, value.prec, True, value.ctype, 0, bits if CAST_BOUNDS and bits <= 32 else None)
        if name == "zext":
            value = self.exact(args[0])
            if bits == 64 and value.ctype != "u64":
                return Value(f"(uint64_t){self.wrap(value, UNARY)}", UNARY, True, "u64")
            return Value(value.text, value.prec, True, value.ctype, 0, self.limit(value, args[0]))
        if name == "sext":
            source = args[1].value
            value = self.any(args[0])
            below = self.limit(value, args[0])
            if below is not None and below < source and bits <= 32:
                # (the sign bit is zero: the sign extension widens it with zeros, the value as it is)
                return Value(value.text, value.prec, False, value.ctype, 0, below)
            text = value.text if value.signed == source else f"({SIGNED[source]}){self.wrap(value, UNARY)}"
            prec = value.prec if value.signed == source else UNARY
            if bits == 64:
                return Value(f"(uint64_t)(int64_t){text}", UNARY, True, "u64")
            return Value(text, prec, False, "int", source)
        if name in ("add", "sub", "mul"):
            return self.arithmetic(node)
        if name in ("and", "or", "xor"):
            return self.bitwise(node)
        if name == "not":
            value = self.any(args[0])
            if value.ctype == "int" and bits >= 32:
                value = Value(f"(uint32_t){self.wrap(value, UNARY)}", UNARY, value.exact, "u32")
            ctype = value.ctype
            return Value(f"~{self.wrap(value, UNARY)}", UNARY, bits in (32, 64) and ctype in ("u32", "u64"), ctype)
        if name == "neg":
            # 0u - x rather than -x: the same in unsigned arithmetic, and no compiler warns about it
            value = self.any(args[0])
            zero = "0ull" if bits == 64 else "0u"
            return Value(f"{zero} - {self.wrap(value, ADD + 1)}", ADD, bits in (32, 64),
                         "u64" if bits == 64 or value.ctype == "u64" else "u32")
        if name in ("shl", "shr", "sar"):
            return self.shift(node)
        if name in ("eq", "ne"):
            if isinstance(args[0], ir.Control) and args[1] == ir.Const(0, 1):
                # a control variable is true or false: "!found", "found"
                value = self.emit(args[0])
                return Value(f"!{value.text}", UNARY, True, "int") if name == "eq" else value
            left, right = self.exact(args[0]), self.exact(args[1])
            symbol = "==" if name == "eq" else "!="
            return Value(f"{self.wrap(left, RELATION)} {symbol} {self.wrap(right, RELATION)}", EQUALITY, True, "int")
        if name in ("lt", "le"):
            return self.signed_compare(node)
        if name in ("ult", "ule"):
            left_node, right_node = args
            ranged = self.range_check(name, left_node, right_node)
            if ranged is not None:
                return ranged
            # unsigned: 1 <= x is x != 0, and x < 1 is x == 0
            if name == "ule" and left_node == ir.Const(1, left_node.bits) and not isinstance(right_node, ir.Const):
                return Value(f"{self.wrap(self.exact(right_node), RELATION)} != 0u", EQUALITY, True, "int")
            if name == "ult" and right_node == ir.Const(1, right_node.bits) and not isinstance(left_node, ir.Const):
                return Value(f"{self.wrap(self.exact(left_node), RELATION)} == 0u", EQUALITY, True, "int")
            left, right = self.exact(left_node), self.exact(right_node)
            if isinstance(left_node, ir.Const) and not isinstance(right_node, ir.Const):
                # constant first reads worse: 3 < x is x > 3
                symbol = ">" if name == "ult" else ">="
                return Value(f"{self.wrap(right, SHIFT)} {symbol} {self.wrap(left, SHIFT)}", RELATION, True, "int")
            symbol = "<" if name == "ult" else "<="
            return Value(f"{self.wrap(left, SHIFT)} {symbol} {self.wrap(right, SHIFT)}", RELATION, True, "int")
        if name in ("lor", "land"):
            # || and &&: the second test only runs when the first does not decide, as the jumps did
            symbol, prec = ("||", LOGICAL_OR) if name == "lor" else ("&&", LOGICAL_AND)
            parts = []
            for arg in args:
                value = self.exact(arg)
                mixed = value.prec in (LOGICAL_AND, LOGICAL_OR) and value.prec != prec
                parts.append(f"({value.text})" if mixed or value.prec < prec else value.text)
            return Value(f" {symbol} ".join(parts), prec, True, "int")
        if name == "select":
            condition, yes, no = self.exact(args[0]), self.exact(args[1]), self.exact(args[2])
            below = [self.limit(yes, args[1]), self.limit(no, args[2])]
            return Value(f"{self.wrap(condition, CONDITIONAL + 1)} ? {self.wrap(yes, CONDITIONAL + 1)} : "
                         f"{self.wrap(no, CONDITIONAL)}", CONDITIONAL, True, self.joined(yes, no), 0,
                         max(below) if None not in below else None)
        if name in ("udiv", "urem"):
            # by a constant that is not 0 (expressions.py)
            left = self.exact(args[0])
            symbol = "/" if name == "udiv" else "%"
            return Value(f"{self.wrap(left, MULTIPLY)} {symbol} {literal(args[1].value, args[1].bits)}",
                         MULTIPLY, True, left.ctype)
        if name in ("sdiv", "srem"):
            width = args[0].bits
            left = f"({SIGNED[width]}){self.wrap(self.any(args[0]), UNARY)}"
            symbol = "/" if name == "sdiv" else "%"
            return Value(f"{left} {symbol} {signed_literal(args[1].value, width)}", MULTIPLY, False,
                         "u64" if width == 64 else "int")
        if name in ("carry_add", "overflow_add", "carry_sub", "overflow_sub"):
            width = args[0].bits
            values = ", ".join(self.exact(arg).text for arg in args)
            return Value(f"{cpu.current.name}_{name}{width}({values})", PRIMARY, True, "u32")
        if name == "parity":
            # 1 when the byte has an even number of bits set (the Z80's P/V after logic)
            return Value(f"parity8({self.exact(args[0]).text})", PRIMARY, True, "u32")
        if name.startswith("helper:"):
            return self.helper(name[7:], args, bits)
        raise ValueError(f"unknown operator {name}")

    def arithmetic(self, node):
        name, (left_node, right_node), bits = node.name, node.args, node.bits
        left, right = self.any(left_node), self.any(right_node)
        ctype = self.joined(left, right)
        small = name == "mul" and isinstance(right_node, ir.Const) and right_node.value < 0x8000 \
            and narrow_source(left_node) <= 16
        reach = None
        if CAST_BOUNDS and bits <= 32:
            # how many bits the result can have, when both are known; an int sum or product below the sign bit
            # overflows nothing, and needs no widening
            below_left, below_right = self.limit(left, left_node), self.limit(right, right_node)
            if below_left is not None and below_right is not None and name != "sub":
                reach = max(below_left, below_right) + 1 if name == "add" else below_left + below_right
                if ctype == "int" and reach <= 31:
                    small = True
        if ctype == "int" and (bits >= 32 or name == "mul") and not small:
            # in uint32_t: a product, or anything at 32 bits, could overflow an int
            left = Value(f"(uint32_t){self.wrap(left, UNARY)}", UNARY, left.exact, "u32")
            ctype = "u32"
        symbol, prec = {"add": ("+", ADD), "sub": ("-", ADD), "mul": ("*", MULTIPLY)}[name]
        if name in ("add", "sub") and isinstance(right_node, ir.Const) and bits <= 64:
            # adding 0xFFFFFFFA is taking 6 away: the same in unsigned arithmetic, and it reads as it means
            value = right_node.value & ((1 << bits) - 1)
            if value >> (bits - 1) and (1 << bits) - value < 0x10000:
                symbol = "-" if name == "add" else "+"
                right = Value(literal((1 << bits) - value, bits), PRIMARY, True, right.ctype)
        right_text = self.wrap(right, prec + 1)    # a - (b - c)
        text = f"{self.wrap(left, prec)} {symbol} {right_text}"
        exact = (bits == 32 and ctype == "u32") or (bits == 64 and ctype == "u64")
        if CAST_BOUNDS and bits <= 32 and ctype == "u32":
            reach = 32 if reach is None else min(reach, 32)
        return Value(text, prec, exact, ctype, 0, reach if CAST_BOUNDS and bits <= 32 else None)

    def bitwise(self, node):
        name, (left_node, right_node), bits = node.name, node.args, node.bits
        if name == "or" and BIT_FIELDS:
            parts = bit_fields.rewritten(node)
            if parts is not None:
                return self.any(parts)
        if name == "and" and MASKED_OUT:
            shorter = masked(node)
            if shorter is not None:
                return self.any(shorter)
        if name == "or" and bits == 32 and isinstance(left_node, ir.Op) and left_node.name == "and" \
                and left_node.args[1] == ir.Const(0xFFFF0000, 32):
            link = right_node
            while isinstance(link, ir.Op) and link.name in ("zext", "fits"):
                link = link.args[0]
            if isinstance(link, ir.Load) and link.bits == 16 and self.names.link(link):
                # an object reached through a link field: LINKED(base, link) in game/support.h
                base = self.any(left_node.args[0])
                return Value(f"LINKED({base.text}, {self.any(link).text})", PRIMARY, True, "u32")
        if name == "or" and bits == 32 and isinstance(left_node, ir.Op) and left_node.name == "and" \
                and left_node.args[1] == ir.Const(0xFFFF0000, 32) and self.names.pointer(left_node.args[0]) \
                and fits16(right_node):
            # a pointer moved to another place of its 64 KB page (a link the code reads, the next entry of
            # a list): LINKED(base, link) in game/support.h
            base = self.any(left_node.args[0])
            return Value(f"LINKED({base.text}, {self.any(right_node).text})", PRIMARY, True, "u32")
        if name == "or" and bits == 32 and isinstance(left_node, ir.Op) and left_node.name == "and" \
                and left_node.args[1] == ir.Const(0xFFFFFF00, 32) and self.names.pointer(left_node.args[0]) \
                and fits8(right_node) and left_node.args[0] not in ir.walk(right_node):
            # (not where the low byte is worked out from the same value: that is the value's own byte)
            # a pointer moved to another place of its 256-byte page (another port of the I/O chip it points
            # at): IN_PAGE(base, low) in game/support.h
            base = self.any(left_node.args[0])
            return Value(f"IN_PAGE({base.text}, {self.any(right_node).text})", PRIMARY, True, "u32")
        merged = bitwise_merge(node)
        if merged is not None:
            # (x & ~0xFFu) | (uint8_t)(x | y) is x | (y & 0xFFu): what the original does to the low byte
            # alone, said of the whole (bitwise operations carry nothing from one bit to another)
            return self.any(merged)
        if name == "or" and bits == 32 and ir.Const(0x200000, 32) in (left_node, right_node):
            link = right_node if left_node == ir.Const(0x200000, 32) else left_node
            while isinstance(link, ir.Op) and link.name in ("zext", "fits"):
                link = link.args[0]
            if isinstance(link, ir.Load) and link.bits == 16 and self.names.link(link):
                # an object reached through a link field from no object: in the work RAM's page
                return Value(f"LINKED(WORK_RAM, {self.any(link).text})", PRIMARY, True, "u32")
        if name == "or" and SHIFTED_OUT and isinstance(right_node, ir.Op) and right_node.name == "shr" \
                and isinstance(right_node.args[1], ir.Const):
            # (x << 16) | (x >> 16), an exchange of halves, of a variable that only has the low one
            low = self.exact(right_node.args[0])
            below = low.bound if low.bound is not None else self.limit(low, right_node.args[0])
            if below is not None and below <= right_node.args[1].value:
                return self.any(left_node)
        left, right = self.any(left_node), self.any(right_node)
        symbol, prec = {"and": ("&", BIT_AND), "or": ("|", BIT_OR), "xor": ("^", BIT_XOR)}[name]
        if name == "and" and isinstance(right_node, ir.Const) and (bits in (32, 64) or left.exact):
            # a mask that clears a few bits reads as those bits: x & ~0x4000u
            cleared = inverted_mask(right_node.value, bits)
            if cleared is not None:
                right = Value(cleared, UNARY, True, "u64" if bits == 64 else "u32")
        ctype = self.joined(left, right)
        if name == "and":
            exact = left.exact or right.exact or (bits == 32 and ctype == "u32")
        else:
            exact = (left.exact and right.exact) or (bits == 32 and ctype == "u32")
        reach = None
        if CAST_BOUNDS and bits <= 32:
            below = [self.limit(left, left_node), self.limit(right, right_node)]
            if name == "and":
                known = [value for value in below if value is not None]
                reach = min(known) if known else None
            elif None not in below:
                reach = max(below)
        return Value(f"{self.wrap(left, prec)} {symbol} {self.wrap(right, prec)}", prec, exact, ctype, 0, reach)

    def shift(self, node):
        name, (value_node, count_node), bits = node.name, node.args, node.bits
        constant = count_node.value if isinstance(count_node, ir.Const) else None
        limit = 64 if bits == 64 else 32
        if name == "shl":
            value = self.any(value_node)
            below = self.limit(value, value_node)
            reach = None
            if below is not None and constant is not None and constant < limit and bits <= 32:
                reach = min(32, below + constant)
            if value.ctype == "int" and not (reach is not None and below + constant <= 31):
                value = Value(f"(uint32_t){self.wrap(value, UNARY)}", UNARY, value.exact, "u32")
            if constant is not None and constant < limit:
                return Value(f"{self.operand(value)} << {constant}", SHIFT, bits == limit, value.ctype, 0, reach)
            helper = "shl64" if bits == 64 else "shl32"
            count = self.exact(count_node).text
            return Value(f"{helper}({value.text}, (int)({count}))", PRIMARY, bits == limit, value.ctype)
        if name == "shr":
            value = self.exact(value_node)
            if constant is not None and constant < limit:
                below = self.limit(value, value_node)
                return Value(f"{self.operand(value)} >> {constant}", SHIFT, True, value.ctype, 0,
                             max(below - constant, 0) if below is not None else None)
            helper = "shr64" if bits == 64 else "shr32"
            value = self.unsigned(value_node)
            count = self.exact(count_node).text
            return Value(f"{helper}({value.text}, (int)({count}))", PRIMARY, True, value.ctype)
        # sar: the value read as signed at its width
        value = self.any(value_node)
        signed = f"({SIGNED[bits]}){self.wrap(value, UNARY)}"
        if constant is not None and constant < bits:
            return Value(f"{signed} >> {constant}", SHIFT, False, "u64" if bits == 64 else "int")
        count = self.exact(count_node).text
        return Value(f"sar32({signed}, (int)({count}))", PRIMARY, False, "int")

    def range_check(self, name, left_node, right_node):
        """x - a < b in unsigned arithmetic is the range test a <= x < a + b (and x - a >= b the test
        that x is outside it), when x is a variable or a field and the range is below the sign bit of
        its width, where the signed and unsigned readings of x agree. None when it is not that."""
        inside = isinstance(right_node, ir.Const)
        difference, limit = (left_node, right_node) if inside else (right_node, left_node)
        if not isinstance(limit, ir.Const) or not isinstance(difference, ir.Op) or difference.name != "sub":
            return None
        value, start = difference.args
        if not isinstance(start, ir.Const) or isinstance(value, ir.Const):
            return None
        bits = difference.bits
        simple = value
        while isinstance(simple, ir.Op) and simple.name in ("zext", "sext", "trunc", "fits"):
            simple = simple.args[0]
        if not isinstance(simple, (ir.Reg, ir.Load, ir.Temp)) or bits > 32:
            return None
        low = start.value & ((1 << bits) - 1)
        count = limit.value & ((1 << bits) - 1)
        if inside:
            count += name == "ule"      # x - a <= b: b + 1 values
        else:
            count += name == "ult"      # b < x - a: outside the b + 1 values from a
        if low == 0 or count == 0 or low + count > 1 << (bits - 1):
            return None
        # a variable or field of that width as C has it: signed or not, the range (all of it below the
        # sign bit) tells the same
        natural = isinstance(value, (ir.Load, ir.Temp)) and value.bits == bits
        printed = self.any(value) if natural else self.exact(value)
        text = self.wrap(printed, SHIFT)
        if printed.signed or printed.ctype == "int":
            first, last = signed_literal(low, bits), signed_literal(low + count - 1, bits)
        else:
            first, last = literal(low, bits), literal(low + count - 1, bits)
        if inside:
            return Value(f"{text} >= {first} && {text} <= {last}", LOGICAL_AND, True, "int")
        return Value(f"{text} < {first} || {text} > {last}", LOGICAL_OR, True, "int")

    def constant_name(self, node):
        """The name a constant compared as a signed number has (a table's address), or None."""
        return None

    def number_name(self, node):
        """The name the function gives the number 'node' (a symbols.txt constant line), or None."""
        return None

    def signed_compare(self, node):
        name, (left_node, right_node) = node.name, node.args
        width = left_node.bits
        symbol = "<" if name == "lt" else "<="

        def side(operand):
            if isinstance(operand, ir.Const):
                number = self.number_name(operand)
                if number is not None:
                    # a number of the function by its name: a macro of the runtime's (a screen's edge) is an int, one
                    # of symbols.txt's constant lines has no sign ("0x40u"), and would take it from the other side
                    return number if "(" in number or not SIGNED_NUMBERS else f"({SIGNED[width]}){number}"
                named = self.constant_name(operand)
                if named is not None:
                    return f"({SIGNED[width]}){named}"    # (an address compared as a signed number)
                return signed_literal(operand.value, width)
            value = self.any(operand)
            if value.signed == width:
                return self.wrap(value, SHIFT)    # already that signed type
            return f"({SIGNED[width]}){self.wrap(value, UNARY)}"
        left, right = side(left_node), side(right_node)
        if isinstance(left_node, ir.Const) and not isinstance(right_node, ir.Const):
            # constant first reads worse: 0 <= x is x >= 0
            flipped = ">" if name == "lt" else ">="
            return Value(f"{right} {flipped} {left}", RELATION, True, "int")
        return Value(f"{left} {symbol} {right}", RELATION, True, "int")

    def helper(self, name, args, bits):
        values = [self.exact(arg).text for arg in args]
        if name in ("div", "divu", "rem", "remu"):
            word = {"div": "divide_s", "divu": "divide_u", "rem": "remainder_s", "remu": "remainder_u"}[name]
            return Value(f"{word}{bits}({values[0]}, {values[1]})", PRIMARY, True, "u32")
        if name == "div_ov":
            return Value(f"v60_div_overflow{args[0].bits}({values[0]}, {values[1]})", PRIMARY, True, "u32")
        if name in ("shl", "sha", "rot"):
            word = {"shl": "shift_by", "sha": "shift_signed_by", "rot": "rotate_by"}[name]
            return Value(f"{word}({values[0]}, {values[1]}, {bits})", PRIMARY, True, "u32")
        if name in ("shl_cy", "shl_ov", "sha_cy", "sha_ov", "rot_cy", "rot_ov"):
            return Value(f"v60_{name}({values[0]}, {values[1]}, {args[0].bits})", PRIMARY, True, "u32")
        if name == "rotc":
            return Value(f"rotate_with_carry_by({values[0]}, {values[1]}, {values[2]}, {bits})", PRIMARY, True, "u32")
        if name in ("rotc_cy", "rotc_ov"):
            return Value(f"v60_{name}({values[0]}, {values[1]}, {values[2]}, {args[0].bits})", PRIMARY, True, "u32")
        if name == "movt_ov":
            return Value(f"v60_movt_overflow({values[0]}, {args[0].bits}, {args[1].value})", PRIMARY, True, "u32")
        if name == "setf":
            return Value(f"v60_condition({', '.join(values)})", PRIMARY, True, "u32")
        if name == "byte_swap":
            return Value(f"byte_swap32({values[0]})", PRIMARY, True, "u32")
        if name == "read_psw":
            return Value(f"psw_read({', '.join(values)})", PRIMARY, True, "u32")
        if name == "port_in":
            port = PORT_NAMES.get(args[0].value) if isinstance(args[0], ir.Const) else None
            return Value(f"port_in({port or values[0]})", PRIMARY, True, "int")
        if name == "interrupts_enabled":
            return Value("interrupts_enabled()", PRIMARY, True, "int")
        raise ValueError(f"unknown helper {name}")
