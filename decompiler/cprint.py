"""
Name:        cprint.py
Description: prints IR expressions as plain C, with casts and parentheses only where the value needs them
Version:     0.2.0
Created:     11-10-2026
Modified:    10-12-2026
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

from . import cpu
from . import floats
from . import scoped

UNSIGNED = {8: "uint8_t", 16: "uint16_t", 32: "uint32_t", 64: "uint64_t"}
SIGNED = {8: "int8_t", 16: "int16_t", 32: "int32_t", 64: "int64_t"}
PORT_NAMES = {}    # I/O port -> its name, for a processor with ports (tools/decompile_sound.py)
# a constant compared as a signed number whose name is no single operand (a column of a table of records,
# "NAME_ADDRESS + 0x10u": emit.py's rom_address_name keeps the text of address_text and not its precedence) is cast
# in parentheses, "(int32_t)(NAME_ADDRESS + 0x10u)": the cast of the name alone, "(int32_t)NAME_ADDRESS + 0x10u", adds
# an unsigned number to it, and the comparison is then unsigned. Off by default, for the C as it was
SIGNED_NAME_WHOLE = False

# C precedence: higher binds tighter
PRIMARY, UNARY, MULTIPLY, ADD, SHIFT, RELATION, EQUALITY = 16, 15, 13, 12, 11, 10, 9
BIT_AND, BIT_XOR, BIT_OR, LOGICAL_AND, LOGICAL_OR, CONDITIONAL = 8, 7, 6, 5, 4, 3
BITWISE = {BIT_AND, BIT_XOR, BIT_OR}


PART = re.compile(r"A([ST])(8|16|32)\((.*?)(?:, (\d+))?\)$")
INSIDE = scoped.Set()    # the AS/AT accesses (their C) that lie inside the field or variable they are written over
# the ones that reach past the end of it: C -> (name, offset, its bits, signed or None when not known)
WIDE = scoped.Dict()
# whether (x & ~M) | M, a part of a value set to all ones (st, moveq #-1 to a byte) with the rest kept, reads x | M:
# off by default; the 68000's (m68000/emit.py, the profile's MASK_FILLS)
MASK_FILLS = False
# whether the C leaves out what says nothing in it. Shifts by a constant one after another are one ((x << 1) << 1 is
# x << 2) and a value's low bits shifted out and back are a mask ((x >> 8) << 8 is x & 0xFF00u); a byte moved up inside
# an int's 16 low bits needs no cast (high << 8, not (uint32_t)high << 8), nor does a value cut to a width and read there
# as signed ((int8_t)x, not (int8_t)(uint8_t)x); and the negative of a byte or a halfword is -x, not 0u - x. Off by
# default; the 053248's (konami_cpu/emit.py)
PLAIN_C = False


def part(bits, name, offset, whole, signed=None):
    """C of an access of 'bits' at byte 'offset' of 'name', a field or variable of 'whole' bits that has no
    name for that part of it: AS8(x) for the first byte, AT8(x, 1) for the second. An access that reaches
    past the end of it (the 32 bits from a halfword on, two fields copied at once) is written the same way,
    but only the ones inside it read as a part of its value (part_read); the others are kept in WIDE, for the
    elements of an array they run on into (element_run). The macros take the place of the part in the host's
    memory, which is little endian: for a big-endian CPU (cpu.byte_order), whose memory the runtime keeps the
    other way round (m68000/emit.py), the part 'offset' bytes into the CPU's value is that many bytes from the
    host's end of it."""
    inside = offset * 8 + bits <= whole and bits < whole
    if cpu.current.byte_order == "big":
        offset = whole // 8 - bits // 8 - offset
    text = f"AS{bits}({name})" if offset == 0 else f"AT{bits}({name}, {offset})"
    if inside:
        INSIDE.add(text)
    elif offset * 8 + bits > whole and cpu.current.byte_order == "little":
        WIDE[text] = (name, offset, whole, signed)
    return text


ELEMENT = re.compile(r"(.*)\[([^\[\]]+)\]")
NARROW_CAST = re.compile(r"\(uint(8|16)_t\)(.*)")


def narrow_cast(text):
    """The bits of a value whose C is all one cast to a narrower unsigned type ((uint16_t)(x + 0x300u),
    (uint8_t)y), or None"""
    match = NARROW_CAST.fullmatch(text)
    if match is None:
        return None
    rest = match[2]
    if re.fullmatch(r"\w+", rest):
        return int(match[1])
    if not rest.startswith("("):
        return None
    depth = 0
    for position, character in enumerate(rest):
        depth += character == "("
        depth -= character == ")"
        if depth == 0:
            return int(match[1]) if position == len(rest) - 1 else None
    return None


def index_plus(index, more):
    """The C of an array's index 'more' elements on: 4 -> 5, -2 -> -1, 8 + layer * 2u -> 9 + layer * 2u,
    i -> i + 1 (a number with no u, which keeps a signed index signed)"""
    if more == 0:
        return index
    number = re.fullmatch(r"(-?)(0x[0-9A-Fa-f]+|\d+)u?", index)
    if number:
        return str(int(number[1] + number[2], 0) + more)
    leading = re.fullmatch(r"(0x[0-9A-Fa-f]+|\d+)u? \+ (.*)", index)
    if leading:
        return f"{int(leading[1], 0) + more} + {leading[2]}"
    return f"{index} + {more}"


def element_run(text, bits):
    """The elements of an array an access of 'bits' reads or writes when it starts at one of them and runs on
    into the next ones (WIDE: a sprite list's two halfwords at once, four characters of the LCD's text):
    [(byte in the access, bytes, C, the element's bits, signed or None, 0)], or None when it is not that"""
    wide = WIDE.get(text)
    if wide is None:
        return None
    name, offset, whole, signed = wide
    element = ELEMENT.fullmatch(name)
    if element is None or whole not in (8, 16) or bits % whole or (offset * 8) % whole:
        return None
    base, index = element.groups()
    step = whole // 8
    first = offset // step
    return [(number * step, step, f"{base}[{index_plus(index, first + number)}]", whole, signed, 0)
            for number in range(bits // whole)]


def shift_count(count):
    """A shift's constant count in C"""
    return str(count) if PLAIN_C else f"{count}u"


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
        return f"(uint{bits}_t)({inner} >> {shift_count(int(offset) * 8)})"
    return f"(uint{bits}_t){inner}"




def low_operation(whole, low, mask, bits):
    """For the low part of (whole & ~mask) | low, where 'low' is 'whole' itself with bits set, cleared or turned by a
    number, cut to 'mask' (0xFF, 0xFFFF): the same said of all of 'whole', or None"""
    if mask not in (0xFF, 0xFFFF):
        return None
    width = mask.bit_length()

    def plain(node):
        while isinstance(node, ir.Op) and node.name in ("zext", "fits", "trunc") \
                and min(node.bits, node.args[0].bits) >= width:
            node = node.args[0]
        return node

    cut = low
    limited = getattr(low, "bits", 0) == width      # (nothing of the operation above the part is left)
    while isinstance(cut, ir.Op) and cut.name in ("zext", "fits", "trunc"):
        limited = limited or cut.args[0].bits == width
        cut = cut.args[0]
    if not (isinstance(cut, ir.Op) and cut.name in ("or", "and", "xor") and isinstance(cut.args[1], ir.Const)
            and plain(cut.args[0]) == plain(whole)):
        return None
    number = cut.args[1].value
    if not limited and not (cut.name == "and" and number <= mask):
        return None
    number &= mask
    if cut.name == "and":
        number |= (1 << bits) - 1 & ~mask
    return ir.op(cut.name, (whole, ir.Const(number, bits)), bits)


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
        if PLAIN_C:
            same = low_operation(keep.args[0], low, full & ~keep.args[1].value, bits)
            if same is not None:
                return same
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


# a write to a part of a value (a byte or a word at a shift) of an operation on that same part, said of the whole
# value: and, or and xor for any part, as no bit goes from one to another; a sum or a difference where nothing the
# use keeps is above the part, as its carry would reach it. Off, as it was
LANE_OPS = False


def lane_of(node, shift, width):
    """The value whose part of 'width' bits at 'shift' (not 0) 'node' is; None where it is no such part."""
    while isinstance(node, ir.Op) and node.name in ("zext", "fits", "trunc") and node.bits >= width:
        node = node.args[0]
    if isinstance(node, ir.Op) and node.name == "shr" and isinstance(node.args[1], ir.Const) \
            and node.args[1].value == shift:
        return node.args[0]
    return None


def is_lane(node, value, shift, width):
    """True where 'node' is the part of 'width' bits at 'shift' of 'value'."""
    while True:
        if node == value if not shift else lane_of(node, shift, width) == value:
            return True
        if not (isinstance(node, ir.Op) and node.name in ("zext", "fits", "trunc") and node.bits >= width):
            return False
        node = node.args[0]


def lane_whole(node, kept):
    """For 'node' used for its low 'kept' bits: (x & ~(M << shift)) | (operation << shift), where the operation is on
    that part of x and M is the part's mask, as the same operation on all of x; None for anything else."""
    if not (LANE_OPS and isinstance(node, ir.Op) and node.name == "or" and node.bits <= 64):
        return None
    bits = node.bits
    full = (1 << bits) - 1
    for keep, moved in (node.args, node.args[::-1]):
        if not (isinstance(keep, ir.Op) and keep.name == "and" and isinstance(keep.args[1], ir.Const)):
            continue
        shift = 0
        if isinstance(moved, ir.Op) and moved.name == "shl" and isinstance(moved.args[1], ir.Const):
            moved, shift = moved.args[0], moved.args[1].value
        while isinstance(moved, ir.Op) and moved.name in ("zext", "fits"):
            moved = moved.args[0]
        width = getattr(moved, "bits", bits)
        if isinstance(moved, ir.Op) and moved.name == "trunc":
            moved = moved.args[0]
        if width not in (8, 16) or shift + width > bits or not isinstance(moved, ir.Op) \
                or moved.name not in ("or", "and", "xor", "add", "sub"):
            continue
        part_mask = (1 << width) - 1
        lane = part_mask << shift
        if keep.args[1].value != full & ~lane or moved.name in ("add", "sub") and shift + width < kept:
            continue
        value = keep.args[0]
        first, second = moved.args
        if is_lane(first, value, shift, width):
            other = second
        elif moved.name != "sub" and is_lane(second, value, shift, width):
            other = first
        else:
            continue
        if isinstance(other, ir.Const):
            number = (other.value & part_mask) << shift
            if moved.name == "and":
                number |= full & ~lane
            return ir.op(moved.name, (value, ir.number(number, bits)), bits)
        source = lane_of(other, shift, width) if shift else None
        if source is not None and source.bits == bits:
            part = ir.op("and", (source, ir.const(lane, bits)), bits)    # (the same part of another value)
        else:
            part = ir.zext(ir.trunc(other, width), bits)
            if shift:
                part = ir.op("shl", (part, ir.const(shift, bits)), bits)
        if moved.name == "and":
            part = ir.op("or", (part, ir.const(full & ~lane, bits)), bits)
        return ir.op(moved.name, (value, part), bits)
    return None


def lane_cut(node, kept):
    """'node' for a use that keeps only its low 'kept' bits: the writes of parts inside the operations that take
    nothing from above them said of the whole value (lane_whole)."""
    if not (LANE_OPS and isinstance(node, ir.Op)):
        return node
    if node.name == "or":
        whole = lane_whole(node, kept)
        if whole is not None:
            return whole
    if node.name in ("add", "sub", "mul", "and", "or", "xor", "not", "neg") \
            or node.name == "trunc" and node.bits >= kept:
        args = tuple(lane_cut(arg, kept) for arg in node.args)
        if any(new is not old for new, old in zip(args, node.args)):
            return ir.Op(node.name, args, node.bits)
    return node


# a byte put back at the place it was read from, said as a mask of what holds it: a field's high byte shifted back
# is "field & 0xFF00u", and a 16-bit read given a new high byte is "(word & 0xFFu) | ...". Off, as it was
LANE_PACKS = False


def pack_whole(node):
    """For (word & ~0xFF00u) | (byte << 8) with 'word' a 16-bit read: (word & 0xFFu) | (byte << 8); else None."""
    if not (LANE_PACKS and isinstance(node, ir.Op) and node.name == "or" and node.bits == 32):
        return None
    for keep, moved in (node.args, node.args[::-1]):
        if not (isinstance(keep, ir.Op) and keep.name == "and" and isinstance(keep.args[1], ir.Const)
                and keep.args[1].value == 0xFFFF00FF):
            continue
        word = keep.args[0]
        while isinstance(word, ir.Op) and word.name in ("zext", "fits"):
            word = word.args[0]
        if not (isinstance(word, ir.Load) and word.bits == 16):
            continue
        if not (isinstance(moved, ir.Op) and moved.name == "shl" and isinstance(moved.args[1], ir.Const)
                and moved.args[1].value == 8 and fits8(moved.args[0])):
            continue
        low = ir.Op("and", (keep.args[0], ir.Const(0xFF, 32)), 32)    # (not simplified: the read stays 16 bits)
        return ir.Op("or", (low, moved), 32)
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


def page_offset(node, base):
    """The offset when 'node' is the low half of a sum on 'base': (uint16_t)(base + offset), or the sum in 16
    bits of base's low half and the offset (add.h); else None."""
    while isinstance(node, ir.Op) and node.name in ("zext", "fits"):
        node = node.args[0]
    if not (isinstance(node, ir.Op) and node.bits == 16):
        return None
    if node.name == "trunc":
        total = node.args[0]
        return total.args[1] if isinstance(total, ir.Op) and total.name == "add" and total.args[0] == base else None
    if node.name == "add":
        low, offset = node.args
        if isinstance(low, ir.Op) and low.name == "trunc" and low.args[0] == base:
            return offset
    return None


# the starts of the C of a memory read that is made as many times as the original makes it (a function of the bus:
# "ngp_read"): a range test, which has its value twice, is not written with one
READ_ONCE = ()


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
    __slots__ = ("text", "prec", "exact", "ctype", "signed")

    def __init__(self, text, prec, exact, ctype, signed=0):
        self.text = text
        self.prec = prec
        self.exact = exact
        self.ctype = ctype
        self.signed = signed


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


def largest_bits(node):
    """How many bits the value of 'node' takes at most: its width, or what a mask or a shift leaves of it"""
    if isinstance(node, ir.Const):
        return node.value.bit_length()
    bits = node.bits
    if isinstance(node, ir.Op):
        if node.name in ("zext", "fits", "trunc"):
            bits = min(bits, largest_bits(node.args[0]))
        elif node.name == "and":
            bits = min(bits, *(largest_bits(arg) for arg in node.args))
        elif node.name == "shr" and isinstance(node.args[1], ir.Const):
            bits = min(bits, max(largest_bits(node.args[0]) - node.args[1].value, 0))
    return bits


def one_shift(name, node, count):
    """(what is shifted, by how many) for a shift by the constant 'count' of 'node', itself perhaps a shift the same way
    by a constant (PLAIN_C): the first of them, and their sum"""
    bits = getattr(node, "bits", 0)
    value = node
    while True:
        inner = value
        while isinstance(inner, ir.Op) and (inner.name in ("zext", "fits") or inner.name == "trunc" and (
                name == "shl" or largest_bits(inner.args[0]) <= inner.bits)) \
                and (name == "shr" or inner.args[0].bits >= bits):
            inner = inner.args[0]       # (shl: only the low 'bits' count, which the cut leaves; shr: the same number)
        if not (isinstance(inner, ir.Op) and inner.name == name and isinstance(inner.args[1], ir.Const)
                and count + inner.args[1].value < (min(bits, inner.bits) if name == "shl" else inner.bits)):
            return value, count
        value, count = inner.args[0], count + inner.args[1].value


def shifted_back(node, count, bits):
    """For 'node' << 'count', 'node' itself something shifted down as many bits: that something with a mask in the
    place of the two shifts, 'bits' wide; None for anything else"""
    width = node.bits
    while isinstance(node, ir.Op) and node.name in ("zext", "fits", "trunc"):
        node = node.args[0]
        width = min(width, node.bits)
    if not (isinstance(node, ir.Op) and node.name == "shr" and node.args[1] == ir.Const(count, node.args[1].bits)
            and count < 16 and count < min(bits, node.bits)):
        return None
    mask = (1 << width) - 1 << count & (1 << min(bits, node.bits)) - 1
    whole = ir.zext(node.args[0], bits) if node.bits < bits else ir.trunc(node.args[0], bits)
    return ir.op("and", (whole, ir.Const(mask, bits)), bits)


def masked_back(node):
    """'node' with a mask for a shift down and back up by the same constant (shifted_back), or as it is"""
    if isinstance(node, ir.Op) and node.name == "shl" and isinstance(node.args[1], ir.Const):
        return shifted_back(*one_shift("shl", node.args[0], node.args[1].value), node.bits) or node
    return node


def signed_cast(text, bits):
    """'text', one operand, read as a signed number of 'bits' bits: the cast to the unsigned type of that width it may
    start with says nothing before that (PLAIN_C)"""
    unsigned = f"({UNSIGNED[bits]})"
    if PLAIN_C and text.startswith(unsigned):
        text = text[len(unsigned):]
    return f"({SIGNED[bits]}){text}"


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


def one_operand(text):
    """True when a cast in front of 'text' takes all of it: a name, a call or a macro (NAME(...)), or text in one pair
    of parentheses."""
    if re.fullmatch(r"[A-Za-z_]\w*", text):
        return True
    if not text.endswith(")"):
        return False
    depth = 0
    for at in range(len(text) - 1, -1, -1):
        depth += {")": 1, "(": -1}.get(text[at], 0)
        if depth == 0:
            return at == 0 or re.fullmatch(r"[A-Za-z_]\w*", text[:at]) is not None
    return False


class Printer:
    """Prints expressions through 'names': register(index), flag(name), temp(temp) -> (C name, bits),
    slot(node) -> (C name, bits)."""

    def __init__(self, names):
        self.names = names

    # ---- what callers ask for ----

    def any(self, node):
        """The value right in its low node.bits bits."""
        return self.emit(node)

    def exact(self, node):
        value = self.emit(node)
        if value.exact:
            return value
        bits = node.bits
        if bits == 1:
            return Value(f"{self.wrap(value, BIT_AND)} & 1u", BIT_AND, True, "u32" if value.ctype == "u32" else value.ctype)
        return Value(f"({UNSIGNED[bits]}){self.wrap(value, UNARY)}", UNARY, True,
                     "u64" if bits == 64 else ("u32" if bits == 32 else "int"))

    def unsigned(self, node):
        """Exact, in an unsigned C type at least 32 bits wide (safe to shift, multiply, divide)."""
        value = self.exact(node)
        if value.ctype in ("u32", "u64"):
            return value
        return Value(f"(uint32_t){self.wrap(value, UNARY)}", UNARY, True, "u32")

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
            return Value(literal(node.value, node.bits), PRIMARY, True, "u64" if node.bits == 64 else "u32")
        if isinstance(node, ir.Reg):
            name, bits = self.names.register_node(node)
            kind = self.float_kind(node)
            if kind is not None:
                return Value(name, PRIMARY, True, kind)
            return Value(name, PRIMARY, True, "u32" if bits == 32 else "int")
        if isinstance(node, ir.Flag):
            return Value(self.names.flag(node.name), PRIMARY, True, "u32")
        if isinstance(node, ir.Control):
            return Value(self.names.control(node.name), PRIMARY, True, "int")
        if isinstance(node, ir.Temp):
            name, bits = self.names.temp(node)
            kind = self.float_kind(node)
            if kind is not None:
                return Value(name, PRIMARY, True, kind)
            return Value(name, PRIMARY, True, "u64" if bits == 64 else ("u32" if bits == 32 else "int"))
        if isinstance(node, ir.Stack):
            name, bits = self.names.slot(node)
            return Value(name, PRIMARY, True, "u32" if bits == 32 else "int")
        if isinstance(node, ir.Load):
            ctype = "u64" if node.bits == 64 else ("u32" if node.bits == 32 else "int")
            named = self.names.memory(node)
            if named is not None:
                text, signed = named
                part = part_read(text)
                if part is not None:
                    return Value(part, UNARY, True, ctype)
                if signed:
                    return Value(text, PRIMARY, False, "int", node.bits)
                return Value(text, PRIMARY, True, ctype)
            device = getattr(self.names, "device_register", None)
            device = device(node.address.value & 0xFFFFFF) if device and isinstance(node.address, ir.Const) else None
            if device is not None:
                reader = getattr(self.names, "device_reader", "io_read")
                return Value(f"{reader}{node.bits}({device})", PRIMARY, True, ctype)    # (a register of a device)
            register = self.names.board_register(node.address.value & 0xFFFFFF) \
                if isinstance(node.address, ir.Const) else None
            address = register or self.any(node.address).text
            return Value(f"mem_read{node.bits}({address})", PRIMARY, True, ctype)
        if isinstance(node, ir.Op):
            return self.operator(node)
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
            stepped = getattr(self.names, "board_step", None)
            stepped = stepped(args[0], bits) if stepped is not None else None
            if stepped is not None:
                # (a pointer into an array of the board's areas shifted, its low bits: the step it is in)
                return Value(stepped, UNARY, True, "int")
            # the low bits are the value; exact() cuts it where that matters
            value = self.any(lane_cut(args[0], bits))
            return Value(value.text, value.prec, False, value.ctype)
        if name == "fits":
            # known to be within 'bits' already (knownbits.py): nothing to cut
            value = self.exact(args[0])
            return Value(value.text, value.prec, True, value.ctype)
        if name == "zext":
            value = self.exact(args[0])
            if bits == 64 and value.ctype != "u64":
                return Value(f"(uint64_t){self.wrap(value, UNARY)}", UNARY, True, "u64")
            return Value(value.text, value.prec, True, value.ctype)
        if name == "sext":
            source = args[1].value
            value = self.any(args[0])
            text = value.text if value.signed == source else signed_cast(self.wrap(value, UNARY), source)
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
        if name == "neg" and PLAIN_C and isinstance(args[0], ir.Op) and args[0].name == "sub" and args[0].bits == bits \
                and args[0].args[0] != ir.Const(0, bits):
            return self.emit(ir.op("sub", tuple(reversed(args[0].args)), bits))      # (-(a - b) is b - a)
        if name == "neg":
            # 0u - x rather than -x: the same in unsigned arithmetic, and no compiler warns about it
            value = self.any(args[0])
            if PLAIN_C and bits <= 16 and value.ctype == "int":
                # (an int in C, whose low bits are the same: no compiler warns about that one)
                text = self.wrap(value, UNARY)
                return Value(f"-({text})" if text.startswith("-") else f"-{text}", UNARY, False, "int")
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
            symbol = "==" if name == "eq" else "!="
            rom_field = getattr(self.names, "rom_field_pointer", None)
            if rom_field is not None and args[1] == ir.Const(0, args[1].bits) and isinstance(args[0], ir.Op) \
                    and args[0].name == "or":
                # (values put together and tested for 0, one of them a ROM field's pointer: each tested, NULL for
                # the pointer; (a | b) == 0 is a == 0 && b == 0)
                operands, pending = [], [args[0]]
                while pending:
                    one = pending.pop(0)
                    if isinstance(one, ir.Op) and one.name == "or":
                        pending[0:0] = list(one.args)
                    else:
                        operands.append(one)
                if any(rom_field(operand) is not None for operand in operands):
                    tests = [self.emit(ir.op(name, (operand, ir.Const(0, operand.bits)), node.bits)).text
                             for operand in operands]
                    return Value((" && " if name == "eq" else " || ").join(tests),
                                 LOGICAL_AND if name == "eq" else LOGICAL_OR, True, "int")
            board = getattr(self.names, "board_member_zero", None)
            held = board(args[0], args[1]) if board is not None else None
            if held is not None:
                return Value(f"{held} {symbol} NULL", EQUALITY, True, "int")    # (a native record's pointer, or none)
            kept = self.kept_against_zero(args[0], args[1])
            if kept is not None:
                tested = self.mixed_against_zero(kept, args[0], args[1], name == "eq")
                if tested is not None:
                    return tested
                return Value(f"{kept} {symbol} NULL", EQUALITY, True, "int")    # (a pointer the C keeps, or none)
            pointers_of = getattr(self.names, "board_pointers", None)
            both = pointers_of(args[0], args[1]) if pointers_of is not None else None
            if both is not None:
                return Value(f"{both[0]} {symbol} {both[1]}", EQUALITY, True, "int")    # (into one array)
            left, right = self.exact(args[0]), self.exact(args[1])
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
                kept = self.kept_against_zero(right_node, ir.Const(0, 32))
                if kept is not None:
                    tested = self.mixed_against_zero(kept, right_node, ir.Const(0, 32), False)
                    return tested if tested is not None else Value(f"{kept} != NULL", EQUALITY, True, "int")
                return Value(f"{self.wrap(self.exact(right_node), RELATION)} != 0u", EQUALITY, True, "int")
            if name == "ult" and right_node == ir.Const(1, right_node.bits) and not isinstance(left_node, ir.Const):
                kept = self.kept_against_zero(left_node, ir.Const(0, 32))
                if kept is not None:
                    tested = self.mixed_against_zero(kept, left_node, ir.Const(0, 32), True)
                    return tested if tested is not None else Value(f"{kept} == NULL", EQUALITY, True, "int")
                return Value(f"{self.wrap(self.exact(left_node), RELATION)} == 0u", EQUALITY, True, "int")
            pointers_of = getattr(self.names, "board_pointers", None)
            both = pointers_of(left_node, right_node) if pointers_of is not None else None
            if both is not None:
                # (two pointers into one array of the board's areas: compared as pointers)
                return Value(f"{both[0]} {'<' if name == 'ult' else '<='} {both[1]}", RELATION, True, "int")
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
            return Value(f"{self.wrap(condition, CONDITIONAL + 1)} ? {self.wrap(yes, CONDITIONAL + 1)} : "
                         f"{self.wrap(no, CONDITIONAL)}", CONDITIONAL, True, self.joined(yes, no))
        if name in ("udiv", "urem"):
            # by a constant that is not 0 (expressions.py)
            left = self.exact(args[0])
            symbol = "/" if name == "udiv" else "%"
            return Value(f"{self.wrap(left, MULTIPLY)} {symbol} {literal(args[1].value, args[1].bits)}",
                         MULTIPLY, True, left.ctype)
        if name in ("sdiv", "srem"):
            width = args[0].bits
            left = signed_cast(self.wrap(self.any(args[0]), UNARY), width)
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
        if name.startswith("record_next:"):
            # (the record after a record of values closed by 0: the member the loader makes, memory.CLOSED_RECORD_NEXTS)
            return Value(f"{self.wrap(self.any(args[0]), PRIMARY)}->{name[len('record_next:'):]}", PRIMARY, True, "u32")
        raise ValueError(f"unknown operator {name}")

    def arithmetic(self, node):
        name, (left_node, right_node), bits = node.name, node.args, node.bits
        moved = getattr(self.names, "moved_place", None)
        if moved is not None and name in ("add", "sub") and isinstance(right_node, ir.Const) and bits == 32:
            # a pointer the C keeps to the record it walks, plus a constant: the place in the record there
            distance = right_node.value & 0xFFFFFFFF
            distance = distance - (1 << 32) if distance & 0x80000000 else distance
            text = moved(left_node, distance if name == "add" else -distance)
            if text is not None:
                return Value(text, PRIMARY, True, "u32")
        if PLAIN_C and name == "sub" and left_node == ir.Const(0, left_node.bits):
            return self.emit(ir.op("neg", (right_node,), bits))
        left, right = self.any(left_node), self.any(right_node)
        ctype = self.joined(left, right)
        small = name == "mul" and isinstance(right_node, ir.Const) and right_node.value < 0x8000 \
            and narrow_source(left_node) <= 16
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
        return Value(text, prec, exact, ctype)

    def kept_against_zero(self, left, right):
        """The C name of a pointer the C keeps when one side of a comparison reads it, whole, and the other
        is 0 (its address is 0 only when it points at no place: NULL); else None."""
        kept = getattr(self.names, "kept", None)
        if kept is None:
            return None
        for one, other in ((left, right), (right, left)):
            while isinstance(one, ir.Op) and one.name in ("zext", "fits") and one.bits >= 32:
                one = one.args[0]
            if isinstance(other, ir.Const) and other.value == 0 and getattr(one, "bits", 0) == 32:
                name = kept(one)
                if name is not None:
                    return name
        return None

    def mixed_against_zero(self, kept, left, right, equal):
        """The test for 0 of a field that holds a link or a number (memory.ROM_MIXED) whose pointer is 'kept',
        when one side reads it (or a variable it was read into) and the other is 0: both the pointer and the
        number (kept == NULL && number == 0u); else None."""
        number = getattr(self.names, "mixed_zero", None)
        if number is None:
            return None
        for one, other in ((left, right), (right, left)):
            if isinstance(other, ir.Const) and other.value == 0:
                found = number(one)
                if found is not None:
                    if equal:
                        return Value(f"{kept} == NULL && {found} == 0u", LOGICAL_AND, True, "int")
                    return Value(f"{kept} != NULL || {found} != 0u", LOGICAL_OR, True, "int")
        return None

    def pointer_base(self, node):
        """True for a pointer, or a pointer plus a constant (screen + 0x2000u)."""
        if isinstance(node, ir.Op) and node.name == "add" and isinstance(node.args[1], ir.Const):
            node = node.args[0]
        return isinstance(node, ir.Reg) and self.names.pointer(node)

    def bitwise(self, node):
        name, (left_node, right_node), bits = node.name, node.args, node.bits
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
                and left_node.args[1] == ir.Const(0xFFFF0000, 32) and self.pointer_base(left_node.args[0]):
            offset = page_offset(right_node, left_node.args[0])
            if offset is not None:
                # a place so many bytes on from a pointer, in the pointer's 64 KB page: the original adds in
                # 16 bits, which wrap there (the ring of road segments at screen + 0x2000u): PAGE_ADD(base,
                # offset) in game/support.h
                base = self.any(left_node.args[0])
                return Value(f"PAGE_ADD({base.text}, {self.any(offset).text})", PRIMARY, True, "u32")
        if name == "or" and bits == 32 and isinstance(left_node, ir.Op) and left_node.name == "and" \
                and left_node.args[1] == ir.Const(0xFFFFFF00, 32) and self.names.pointer(left_node.args[0]) \
                and fits8(right_node) and left_node.args[0] not in ir.walk(right_node):
            # (not where the low byte is worked out from the same value: that is the value's own byte)
            # a pointer moved to another place of its 256-byte page (another port of the I/O chip it points
            # at): IN_PAGE(base, low) in game/support.h
            base = self.any(left_node.args[0])
            return Value(f"IN_PAGE({base.text}, {self.any(right_node).text})", PRIMARY, True, "u32")
        packed = pack_whole(node)
        if packed is not None:
            return self.any(packed)
        if PLAIN_C and name == "or":
            # (the part a value keeps, shifted out and back: x & ~0xFFu)
            left_node, right_node = (masked_back(arg) for arg in (left_node, right_node))
            node = ir.op("or", (left_node, right_node), bits)
            if not (isinstance(node, ir.Op) and node.name == "or"):
                return self.any(node)
            left_node, right_node = node.args
        merged = bitwise_merge(node)
        if merged is not None:
            # (x & ~0xFFu) | (uint8_t)(x | y) is x | (y & 0xFFu): what the original does to the low byte
            # alone, said of the whole (bitwise operations carry nothing from one bit to another)
            return self.any(merged)
        whole = lane_whole(node, bits)
        if whole is not None:
            return self.any(whole)
        if name == "or" and bits == 32 and ir.Const(0x200000, 32) in (left_node, right_node):
            link = right_node if left_node == ir.Const(0x200000, 32) else left_node
            while isinstance(link, ir.Op) and link.name in ("zext", "fits"):
                link = link.args[0]
            if isinstance(link, ir.Load) and link.bits == 16 and self.names.link(link):
                # an object reached through a link field from no object: in the work RAM's page
                return Value(f"LINKED(WORK_RAM, {self.any(link).text})", PRIMARY, True, "u32")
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
        return Value(f"{self.wrap(left, prec)} {symbol} {self.wrap(right, prec)}", prec, exact, ctype)

    def high_byte_of(self, node):
        """The C of the field or variable whose second byte 'node' reads (AT8(x, 1)); None for anything else."""
        while isinstance(node, ir.Op) and node.name in ("zext", "fits"):
            node = node.args[0]
        if not (isinstance(node, ir.Load) and node.bits == 8):
            return None
        named = self.names.memory(node)
        if named is None or part_read(named[0]) is None:
            return None
        match = PART.match(named[0])
        if match.group(1) != "T" or match.group(4) != "1":
            return None
        field = named[0][4:-1].rsplit(", ", 1)[0]
        return field if one_operand(field) or re.fullmatch(r"[\w>().\-\[\]]+", field) else f"({field})"

    def shift(self, node):
        name, (value_node, count_node), bits = node.name, node.args, node.bits
        constant = count_node.value if isinstance(count_node, ir.Const) else None
        limit = 64 if bits == 64 else 32
        if name == "shl" and LANE_PACKS and constant == 8 and 16 <= bits <= 32:
            field = self.high_byte_of(value_node)
            if field is not None:
                return Value(f"{field} & 0xFF00u", BIT_AND, True, "u32")
        if PLAIN_C and constant is not None and name in ("shl", "shr"):
            value_node, constant = one_shift(name, value_node, constant)
            kept = shifted_back(value_node, constant, bits) if name == "shl" else None
            if kept is not None:
                return self.any(kept)
        if name == "shl":
            value = self.any(value_node)
            if PLAIN_C and constant is not None and value.ctype == "int" and value.exact \
                    and largest_bits(value_node) + constant <= 16:
                return Value(f"{self.operand(value)} << {constant}", SHIFT,
                             largest_bits(value_node) + constant <= bits, "int")
            if value.ctype == "int":
                value = Value(f"(uint32_t){self.wrap(value, UNARY)}", UNARY, value.exact, "u32")
            if constant is not None and constant < limit:
                return Value(f"{self.operand(value)} << {constant}", SHIFT, bits == limit, value.ctype)
            helper = "shl64" if bits == 64 else "shl32"
            count = self.exact(count_node).text
            return Value(f"{helper}({value.text}, (int)({count}))", PRIMARY, bits == limit, value.ctype)
        if name == "shr":
            value = self.exact(value_node)
            if constant is not None and constant < limit:
                return Value(f"{self.operand(value)} >> {constant}", SHIFT, True, value.ctype)
            helper = "shr64" if bits == 64 else "shr32"
            value = self.unsigned(value_node)
            count = self.exact(count_node).text
            return Value(f"{helper}({value.text}, (int)({count}))", PRIMARY, True, value.ctype)
        # sar: the value read as signed at its width
        value = self.any(value_node)
        signed = signed_cast(self.wrap(value, UNARY), bits)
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
        if READ_ONCE and any(start in text for start in READ_ONCE):
            return None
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
        link = getattr(self.names, "link_zero", None)
        if link is not None and width == 32:
            # (a link of the program's data compared with 0 as a signed number: an address is always positive, so
            # 0 < link is link != NULL and link <= 0 is link == NULL; sprite_animation's frames, a link when positive)
            if name == "lt" and isinstance(left_node, ir.Const) and left_node.value == 0:
                found = link(right_node)
                if found is not None:
                    return Value(f"{found} != NULL", EQUALITY, True, "int")
            # (one that may be how far back its walk goes, a number below 0: no link)
            if name == "le" and isinstance(left_node, ir.Const) and left_node.value == 0:
                found = self.names.link_not_negative(right_node)
                if found is not None:
                    return Value(f"{found} != NULL", EQUALITY, True, "int")
            if name == "lt" and isinstance(right_node, ir.Const) and right_node.value == 0:
                found = self.names.link_not_negative(left_node)
                if found is not None:
                    return Value(f"{found} == NULL", EQUALITY, True, "int")
            if name == "le" and isinstance(right_node, ir.Const) and right_node.value == 0:
                found = link(left_node)
                if found is not None:
                    return Value(f"{found} == NULL", EQUALITY, True, "int")

        def side(operand):
            if isinstance(operand, ir.Const):
                number = self.number_name(operand)
                if number is not None:
                    return number    # a number of the function by its name (a screen's edge)
                named = self.constant_name(operand)
                if named is not None:
                    if SIGNED_NAME_WHOLE and not one_operand(named):
                        named = f"({named})"    # (the cast takes all of it: SIGNED_NAME_WHOLE)
                    return f"({SIGNED[width]}){named}"    # (an address compared as a signed number)
                return signed_literal(operand.value, width)
            value = self.any(operand)
            if value.signed == width:
                return self.wrap(value, SHIFT)    # already that signed type
            return signed_cast(self.wrap(value, UNARY), width)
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
