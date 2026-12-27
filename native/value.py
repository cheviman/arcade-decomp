"""
Name:        value.py
Description: the expressions of the decompiled C as values of an exact width, made simpler, and back into C
Version:     0.1.0
Created:     24-12-2026
Modified:    24-12-2026
Author:      Sebastian Toyos

A value is a tuple:
    ("c", bits, number)
    ("leaf", bits, signed, key, kids)       what a name, a field, a call gives; key says which, kids are the values in it
    (operation, bits, value...)             add sub mul and or xor not neg shl shr sar rem quo urem uquo, with two values of
                                            its width (the shifts, a number); trunc zext sext, of one value of another width;
                                            eq ne ult ule slt sle, 1 bit from two of a width; land lor lnot
Nothing in a value depends on what C does with its integers: read() says it in exact widths and write() finds the C, with
the casts that are needed and no other.
"""
from . import tree

COMPARISONS = ("eq", "ne", "ult", "ule", "slt", "sle")
LOGIC = ("land", "lor", "lnot")
VARIABLE_SHIFTS = ("vshl", "vshr", "vsar")       # by a count that is a value too, always less than 32
COMMUTES = ("add", "mul", "and", "or", "xor", "eq", "ne")


def full(bits):
    return (1 << bits) - 1


def number(value, bits):
    return ("c", bits, value & full(bits))


def leaf(bits, signed, key, *kids):
    return ("leaf", bits, signed, key, kids)


def kids_of(value):
    if value[0] == "c":
        return ()
    if value[0] == "leaf":
        return value[4]
    if value[0] in ("shl", "shr", "sar"):
        return (value[2],)
    return value[2:]


def with_kids(value, kids):
    if value[0] == "c":
        return value
    if value[0] == "leaf":
        return value[:4] + (tuple(kids),)
    if value[0] in ("shl", "shr", "sar"):
        return value[:2] + tuple(kids) + value[3:]
    return value[:2] + tuple(kids)


def walk(value):
    yield value
    for kid in kids_of(value):
        yield from walk(kid)


def contains(value, part):
    return value == part or any(contains(kid, part) for kid in kids_of(value))


def replace(value, change):
    """'value' with change(part) in the place of each part it gives something for, from the outside in"""
    new = change(value)
    if new is not None:
        return new
    kids = kids_of(value)
    if not kids:
        return value
    changed = [replace(kid, change) for kid in kids]
    return with_kids(value, changed) if any(a is not b for a, b in zip(changed, kids)) else value


# ======== what bits a value can have ========

FACTS = {}      # a leaf's key -> the bits it can have set (the profile's, and what the passes find)


SURE = {}       # a leaf's key -> the bits it always has set


def power(value):
    """How many places a product by 'value' moves the other number, or None (a power of two, 2 or more)"""
    if value[0] == "c" and value[2] > 1 and not value[2] & (value[2] - 1):
        return value[2].bit_length() - 1
    return None


def bits_sure(value):
    """The bits of 'value' that are always 1"""
    kind, bits = value[0], value[1]
    if kind == "c":
        return value[2]
    if not SURE:
        return 0
    if kind == "leaf":
        return SURE.get(value[3], 0) & full(bits)
    if kind in ("zext", "trunc"):
        return bits_sure(value[2]) & full(bits)
    if kind == "sext":
        inner = bits_sure(value[2])
        return inner | (full(bits) ^ full(value[2][1])) if inner >> (value[2][1] - 1) else inner
    if kind == "and":
        return bits_sure(value[2]) & bits_sure(value[3])
    if kind == "or":
        return bits_sure(value[2]) | bits_sure(value[3])
    if kind == "shl":
        return bits_sure(value[2]) << value[3] & full(bits)
    if kind == "mul" and power(value[3]):
        return bits_sure(value[2]) * value[3][2] & full(bits)
    if kind == "shr":
        return bits_sure(value[2]) >> value[3]
    if kind == "sar":
        inner = bits_sure(value[2])
        return inner >> value[3] | ((full(bits) ^ full(bits - value[3])) if inner >> (bits - 1) else 0)
    if kind == "select":
        return bits_sure(value[3]) & bits_sure(value[4])
    return 0


def bits_set(value):
    """The bits of 'value' that may be 1"""
    kind, bits = value[0], value[1]
    if kind == "c":
        return value[2]
    if kind == "leaf":
        return FACTS.get(value[3], full(bits)) & full(bits)
    if kind in ("zext", "trunc"):
        return bits_set(value[2]) & full(bits)
    if kind == "sext":
        inner = bits_set(value[2])
        return inner | (full(bits) ^ full(value[2][1])) if inner >> (value[2][1] - 1) else inner
    if kind == "and":
        return bits_set(value[2]) & bits_set(value[3])
    if kind in ("or", "xor"):
        return bits_set(value[2]) | bits_set(value[3])
    if kind == "shl":
        return bits_set(value[2]) << value[3] & full(bits)
    if kind == "shr":
        return bits_set(value[2]) >> value[3]
    if kind == "sar":
        inner = bits_set(value[2])
        return inner >> value[3] | ((full(bits) ^ full(bits - value[3])) if inner >> (bits - 1) else 0)
    if kind in COMPARISONS or kind in LOGIC:
        return 1
    if kind == "add":
        most = bits_set(value[2]) + bits_set(value[3])
        return full(most.bit_length()) if most <= full(bits) else full(bits)
    if kind == "mul" and power(value[3]):
        return bits_set(value[2]) * value[3][2] & full(bits)
    if kind == "mul":
        most = bits_set(value[2]) * bits_set(value[3])
        return full(most.bit_length()) if most <= full(bits) else full(bits)
    if kind == "select":
        return bits_set(value[3]) | bits_set(value[4])
    if kind in ("uquo", "urem"):
        return full(bits_set(value[2]).bit_length())
    return full(bits)


# ======== making a value ========

def trunc(value, bits):
    return cut(value, 0, bits)


def zext(value, bits):
    if value[1] == bits:
        return value
    if value[0] == "c":
        return ("c", bits, value[2])
    if value[0] == "zext":
        return zext(value[2], bits)
    return ("zext", bits, value)


def sext(value, bits):
    if value[1] == bits:
        return value
    if value[0] == "c":
        number_ = value[2] - (1 << value[1]) if value[2] >> (value[1] - 1) else value[2]
        return number(number_, bits)
    if value[0] == "sext":
        return sext(value[2], bits)
    if value[0] == "zext":
        return zext(value[2], bits)
    if not bits_set(value) >> (value[1] - 1):
        return zext(value, bits)
    return ("sext", bits, value)


def cut(value, low, bits):
    """The 'bits' bits of 'value' from bit 'low' on"""
    kind, width = value[0], value[1]
    if low == 0 and bits == width:
        return value
    if low >= width:
        return ("c", bits, 0)
    if low + bits > width:
        return fitted(shift("shr", value, low), bits)
    if kind == "c":
        return number(value[2] >> low, bits)
    known = bits_set(value) >> low & full(bits)
    if (not known or known == bits_sure(value) >> low & full(bits)) and pure(value):
        return ("c", bits, known)
    if kind in ("zext", "sext"):
        inner = value[2]
        if low + bits <= inner[1]:
            return cut(inner, low, bits)
        if low >= inner[1]:
            if kind == "zext":
                return ("c", bits, 0)
        elif kind == "zext":
            return fitted(shift("shr", inner, low), bits)
        else:
            return fitted(shift("sar", inner, low), bits, True)
    if kind == "trunc":
        return cut(value[2], low, bits)
    if kind in ("and", "or", "xor"):
        return make(kind, cut(value[2], low, bits), cut(value[3], low, bits))
    if kind == "not":
        return make("not", cut(value[2], low, bits))
    if kind == "select":
        return ("select", bits, value[2], cut(value[3], low, bits), cut(value[4], low, bits))
    if low == 0 and kind == "vshl":
        return (kind, bits, cut(value[2], 0, bits), value[3])
    if low == 0 and kind in ("add", "sub", "mul"):
        return make(kind, cut(value[2], 0, bits), cut(value[3], 0, bits))
    if low == 0 and kind == "neg":
        return make("neg", cut(value[2], 0, bits))
    if low and kind in ("add", "sub") and (not bits_set(value[3]) & full(low) or kind == "add" and not bits_set(value[2]) & full(low)):
        # (nothing is carried over from below)
        return make(kind, cut(value[2], low, bits), cut(value[3], low, bits))
    if kind == "shl":
        count = value[3]
        if low >= count:
            return cut(value[2], low - count, bits)
        if low + bits <= count:
            return ("c", bits, 0)
        return shift("shl", cut(value[2], 0, bits), count - low)
    if kind == "shr":
        return cut(value[2], low + value[3], bits) if low + value[3] < width else ("c", bits, 0)
    if kind == "sar":
        if low + value[3] + bits <= width:
            return cut(value[2], low + value[3], bits)
        if low + value[3] < width:
            return fitted(shift("sar", value[2], low + value[3]), bits, True)
    if low:
        return ("trunc", bits, ("shr", width, value, low))
    return ("trunc", bits, value)


def fitted(value, bits, signed=False):
    """'value' in another width, wider or narrower"""
    if bits >= value[1]:
        return (sext if signed else zext)(value, bits)
    return cut(value, 0, bits) if value[0] not in ("shr", "sar") else ("trunc", bits, value)


def shift(kind, value, count):
    bits = value[1]
    if count == 0:
        return value
    if count >= bits:
        if kind != "sar":
            return ("c", bits, 0)
        count = bits - 1
    if value[0] == "c":
        if kind == "shl":
            return number(value[2] << count, bits)
        if kind == "shr":
            return number(value[2] >> count, bits)
        return number((value[2] - (1 << bits) if value[2] >> (bits - 1) else value[2]) >> count, bits)
    if kind == "sar" and not bits_set(value) >> (bits - 1):
        kind = "shr"
    if kind == "shr" and not bits_set(value) >> count and pure(value):
        return ("c", bits, 0)
    if value[0] == kind:
        return shift(kind, value[2], count + value[3])
    if kind == "shr":
        if value[0] == "zext":
            return zext(shift("shr", value[2], count), bits) if count < value[2][1] else ("c", bits, 0)
        if value[0] in ("and", "or", "xor"):
            left, right = shift("shr", value[2], count), shift("shr", value[3], count)
            if value[0] == "and" and right[0] == "c" or "c" in (left[0], right[0]) or value[0] == "or":
                return make(value[0], left, right)
        if value[0] == "shl":
            # (x << 16) >> 16: what the first shift left
            if value[3] == count:
                return make("and", value[2], number(full(bits - count), bits))
        if value[0] == "sar" and False:
            pass
    if kind == "sar" and value[0] == "sext" and count < value[2][1]:
        return sext(shift("sar", value[2], count), bits)
    if kind == "sar" and value[0] == "shl" and value[3] == count and bits - count in (8, 16):
        return sext(trunc(value[2], bits - count), bits)
    return (kind, bits, value, count)


def join(high, low):
    """The 32-bit value whose halves are 'high' and 'low'"""
    if low[0] == "trunc" and cut(low[2], 16, 16) == high and low[2][1] == 32:
        return low[2]
    if high[0] == low[0] and high[0] in ("and", "or", "xor") and "c" not in (high[2][0], low[2][0]):
        return make(high[0], join(high[2], low[2]), join(high[3], low[3]))
    if high == ("c", 16, 0):
        return zext(low, 32)
    if high == cut(sext(low, 32), 16, 16):
        return sext(low, 32)
    return make("or", shift("shl", zext(high, 32), 16), zext(low, 32))


def span(value):
    """The least and the most 'value' can be, as a signed number"""
    kind, bits = value[0], value[1]
    least, most = -(1 << (bits - 1)), full(bits - 1)
    if kind == "c":
        plain = value[2] - (1 << bits) if value[2] >> (bits - 1) else value[2]
        return plain, plain
    if kind == "sext":
        return span(value[2])
    if kind in ("add", "sub", "mul"):
        (a, b), (c, d) = span(value[2]), span(value[3])
        ends = [a + c, b + d] if kind == "add" else [a - d, b - c] if kind == "sub" else [a * c, a * d, b * c, b * d]
        if least <= min(ends) and max(ends) <= most:
            return min(ends), max(ends)
    elif kind == "shl":
        low, high = span(value[2])
        if least <= low << value[3] and high << value[3] <= most:
            return low << value[3], high << value[3]
    elif kind == "sar":
        low, high = span(value[2])
        return low >> value[3], high >> value[3]
    elif kind == "neg":
        low, high = span(value[2])
        if low > least:
            return -high, -low
    known = bits_set(value)
    return (0, known) if not known >> (bits - 1) else (least, most)


def pure(value):
    """Whether working 'value' out does nothing else"""
    return all(part[0] != "leaf" or part[3][0] not in ("call", "read") for part in walk(value))


def make(kind, *args):
    """The operation, as simple as it can be said"""
    bits = args[0][1]
    if kind == "neg":
        if args[0][0] == "c":
            return number(-args[0][2], bits)
        if args[0][0] == "neg":
            return args[0][2]
        if args[0][0] == "sub":
            return make("sub", args[0][3], args[0][2])
        return ("neg", bits, args[0])
    if kind == "not":
        if args[0][0] == "c":
            return number(~args[0][2], bits)
        return args[0][2] if args[0][0] == "not" else ("not", bits, args[0])
    if kind == "lnot":
        return negated(args[0])
    left, right = args
    if left[0] == "c" and right[0] != "c" and kind in COMMUTES:
        left, right = right, left
    constant = right[2] if right[0] == "c" else None
    if left[0] == "c" and constant is not None:
        return fold(kind, bits, left[2], constant)
    if kind in COMPARISONS:
        return compare(kind, left, right)
    if kind in LOGIC:
        for one, other in ((left, right), (right, left)):
            if one[0] == "c":
                if one[2] == (kind == "land"):
                    return other
                if one is left or pure(other):
                    return one
        return (kind, 1, left, right)
    if kind == "sub":
        if constant is not None:
            return make("add", left, number(-constant, bits))
        if left[0] == "c" and left[2] == 0:
            return make("neg", right)
        if left == right and pure(left):
            return ("c", bits, 0)
        if right[0] == "neg":
            return make("add", left, right[2])
        return ("sub", bits, left, right)
    if kind == "add":
        if constant == 0:
            return left
        if constant is not None and left[0] == "add" and left[3][0] == "c":
            return make("add", left[2], number(left[3][2] + constant, bits))
        if right[0] == "neg":
            return make("sub", left, right[2])
        if left[0] == "neg":
            return make("sub", right, left[2])
        if left == right and pure(left):
            return make("mul", left, ("c", bits, 2))
        return ("add", bits, left, right)
    if kind == "mul":
        if constant == 0 and pure(left):
            return right
        if constant == 1:
            return left
        if constant is not None and left[0] == "mul" and left[3][0] == "c":
            return make("mul", left[2], number(left[3][2] * constant, bits))
        return ("mul", bits, left, right)
    if kind == "and":
        if constant is not None:
            known = bits_set(left)
            if constant & known == known:
                return left
            if constant & known == bits_sure(left) & constant and pure(left):
                return ("c", bits, constant & known)
            if left[0] == "and" and left[3][0] == "c":
                return make("and", left[2], number(left[3][2] & constant, bits))
            if left[0] in ("or", "xor"):
                one, other = bits_set(left[2]) & constant, bits_set(left[3]) & constant
                if not other and pure(left[3]):
                    return make("and", left[2], right)
                if not one and pure(left[2]):
                    return make("and", left[3], right)
            for width in (8, 16):
                if width < bits and constant <= full(width):
                    # (what is worked out in more bits than are kept)
                    inner = trunc(left, width)
                    if inner[0] != "trunc" or left[0] == "trunc":
                        return zext(make("and", inner, number(constant, width)), bits)
                    if constant == full(width):
                        return zext(inner, bits)
                    break
            if left[0] == "zext" and constant & full(left[2][1]) != constant:
                return make("and", left, number(constant & full(left[2][1]), bits))
            if left[0] == "sext" and constant <= full(left[2][1]):
                return zext(make("and", left[2], number(constant, left[2][1])), bits)
        if left == right and pure(left):
            return left
        return ("and", bits, left, right)
    if kind in ("or", "xor"):
        if constant == 0:
            return left
        if constant is not None:
            if kind == "or" and constant == full(bits) and pure(left):
                return right
            if kind == "or" and constant and not constant & ~bits_sure(left):
                return left
            if left[0] == kind and left[3][0] == "c":
                return make(kind, left[2], number(fold(kind, bits, left[3][2], constant)[2], bits))
            if kind == "or" and left[0] == "and" and left[3][0] == "c" and constant | left[3][2] == full(bits):
                return make("or", left[2], right)
            if kind == "or" and left[0] == "zext" and left[2][0] == "trunc" and left[2][2][1] == bits \
                    and constant | full(left[2][1]) == full(bits):
                return make("or", left[2][2], right)
            if kind == "xor" and constant == full(bits):
                return make("not", left)
        if left == right and pure(left):
            return left if kind == "or" else ("c", bits, 0)
        if left[0] == "zext" and right[0] == "zext" and left[2][1] == right[2][1]:
            return zext(make(kind, left[2], right[2]), bits)
        # the high half and the low one of the same value, put back
        for one, other in ((left, right), (right, left)):
            if one[0] == "and" and one[3][0] == "c" and other[0] == "zext" and one[3][2] == full(bits) ^ full(other[2][1]):
                if trunc(one[2], other[2][1]) == other[2]:
                    return one[2]
        return (kind, bits, left, right)
    if kind in ("uquo", "urem", "quo", "rem"):
        if kind == "uquo" and constant and constant & (constant - 1) == 0:
            return shift("shr", left, constant.bit_length() - 1)
        return (kind, bits, left, right)
    raise ValueError(kind)


def fold(kind, bits, a, b):
    signed_a, signed_b = (value - (1 << bits) if value >> (bits - 1) else value for value in (a, b))
    if kind in COMPARISONS:
        return ("c", 1, int({"eq": a == b, "ne": a != b, "ult": a < b, "ule": a <= b, "slt": signed_a < signed_b,
                             "sle": signed_a <= signed_b}[kind]))
    if kind in ("land", "lor"):
        return ("c", 1, a & b if kind == "land" else a | b)
    if kind in ("uquo", "urem", "quo", "rem"):
        if b == 0:
            return (kind, bits, ("c", bits, a), ("c", bits, b))
        if kind in ("uquo", "urem"):
            return number(a // b if kind == "uquo" else a % b, bits)
        quotient = abs(signed_a) // abs(signed_b) * (1 if (signed_a < 0) == (signed_b < 0) else -1)
        return number(quotient if kind == "quo" else signed_a - quotient * signed_b, bits)
    return number({"add": a + b, "sub": a - b, "mul": a * b, "and": a & b, "or": a | b, "xor": a ^ b}[kind], bits)


OPPOSITE = {"eq": ("ne", False), "ne": ("eq", False), "ult": ("ule", True), "ule": ("ult", True), "slt": ("sle", True),
            "sle": ("slt", True)}


def negated(value):
    """What is true when the 1-bit 'value' is not"""
    if value[0] == "c":
        return ("c", 1, 1 - value[2])
    if value[0] in OPPOSITE:
        kind, turned = OPPOSITE[value[0]]
        return (kind, 1, value[3], value[2]) if turned else (kind, 1, value[2], value[3])
    if value[0] == "lnot":
        return value[2]
    if value[0] in ("land", "lor"):
        return ("lor" if value[0] == "land" else "land", 1, negated(value[2]), negated(value[3]))
    return ("lnot", 1, value)


def compare(kind, left, right):
    bits = left[1]
    for one, other in ((left, right), (right, left)):
        if one[0] not in ("zext", "sext"):
            continue
        inner = one[2][1]
        if other[0] == one[0] and other[2][1] == inner:
            narrow = kind if one[0] == "sext" or kind in ("eq", "ne") else {"slt": "ult", "sle": "ule"}.get(kind, kind)
            if one[0] == "zext" or kind in ("eq", "ne", "slt", "sle"):
                return make(narrow, left[2], right[2])
        if other[0] == "c":
            back = zext if one[0] == "zext" else sext
            small = number(other[2], inner)
            if back(small, bits) != other:
                continue
            narrow = kind if one[0] == "sext" or kind in ("eq", "ne") else {"slt": "ult", "sle": "ule"}.get(kind, kind)
            if one[0] == "zext" or kind in ("eq", "ne", "slt", "sle"):
                return make(narrow, one[2], small) if one is left else make(narrow, small, one[2])
    if kind in ("eq", "ne") and right[0] == "c":
        if right[2] == 0 and left[0] in ("sub",):
            return make(kind, left[2], left[3])
        if right[2] == 0 and left[0] == "neg":
            return make(kind, left[2], right)
        if left[0] == "zext" and left[2][1] == 1:
            if right[2] <= 1:
                return left[2] if (right[2] == 1) == (kind == "eq") else negated(left[2])
        if left[1] == 1 and left[0] != "leaf":
            return left if (right[2] == 1) == (kind == "eq") else negated(left)
        if left[0] == "add" and left[3][0] == "c":
            return make(kind, left[2], number(right[2] - left[3][2], bits))
        if right[2] & ~bits_set(left) and pure(left):
            return ("c", 1, int(kind == "ne"))
    if kind == "slt" and right == ("c", bits, 0) and not bits_set(left) >> (bits - 1) and pure(left):
        return ("c", 1, 0)
    return (kind, 1, left, right)


def simple(value):
    """'value' made again from its parts, each as simple as it can be said"""
    kids = [simple(kid) for kid in kids_of(value)]
    kind, bits = value[0], value[1]
    if kind in VARIABLE_SHIFTS:
        return shift(kind[1:], kids[0], kids[1][2]) if kids[1][0] == "c" else (kind, bits, *kids)
    if kind == "select":
        return (kids[1] if kids[0][2] else kids[2]) if kids[0][0] == "c" else ("select", bits, *kids)
    if kind == "c":
        return value
    if kind == "leaf":
        if value[3] in SURE and bits_set(value) == bits_sure(value) and value[3][0] in ("local", "deref"):
            return ("c", bits, bits_set(value))
        return with_kids(value, kids)
    if kind == "trunc":
        return cut(kids[0], 0, bits)
    if kind == "zext":
        return zext(kids[0], bits)
    if kind == "sext":
        return sext(kids[0], bits)
    if kind in ("shl", "shr", "sar"):
        return shift(kind, kids[0], value[3])
    return make(kind, *kids)


# ======== from C ========

WIDTHS = {"uint8_t": (8, False), "uint16_t": (16, False), "uint32_t": (32, False), "int8_t": (8, True), "int16_t": (16, True),
          "int32_t": (32, True), "int": (32, True), "bool": (8, False), "char": (8, False)}
C_BINARY = {"+": "add", "-": "sub", "*": "mul", "&": "and", "|": "or", "^": "xor"}
PARTS = {"AS8": 8, "AS16": 16, "AS32": 32, "AT8": 8, "AT16": 16, "AT32": 32}


class Lifter:
    """Reads the C of one function. 'local' has its variables' (bits, signed), 'symbols' the program's names, 'functions'
    each function's (type, [(type, name)])"""

    def __init__(self, symbols, functions, local):
        self.symbols, self.functions, self.local = symbols, functions, local

    def whole(self, bits, signed, key, *kids):
        """A leaf as C takes it in an expression: 32 bits, and whether it is unsigned there"""
        made = leaf(bits, signed, key, *kids)
        if bits == 32:
            return made, not signed
        return (sext if signed else zext)(made, 32), False

    def read(self, c):
        """(the value in 32 bits, whether C has it as an unsigned)"""
        if isinstance(c, tree.Num):
            return number(c.value, 32), "u" in c.text.lower() or c.value > 0x7FFFFFFF
        if isinstance(c, tree.Name):
            return self.name(c.name)
        if isinstance(c, tree.Cast):
            if c.type.stars or c.type.name not in WIDTHS:
                raise SyntaxError(f"a cast to {tree.type_text(c.type)}")
            bits, signed = WIDTHS[c.type.name]
            inner, _ = self.read(c.value)
            if bits == 32:
                return inner, not signed
            return (sext if signed else zext)(trunc(inner, bits), 32), False
        if isinstance(c, tree.Unary):
            if c.op == "*":
                bits, signed = self.local["*" + c.value.name]
                return self.whole(bits, signed, ("deref", c.value.name))
            if c.op == "&":
                return leaf(32, False, ("ref", c.value.name)), True
            if c.op == "!":
                return zext(negated(self.test(c.value)), 32), False
            inner, unsigned = self.read(c.value)
            if c.op == "~":
                return make("not", inner), unsigned
            if c.op == "-":
                return make("neg", inner), unsigned
            return inner, unsigned
        if isinstance(c, tree.Binary):
            if c.op in ("&&", "||"):
                return zext(make("land" if c.op == "&&" else "lor", self.test(c.left), self.test(c.right)), 32), False
            left, a = self.read(c.left)
            right, b = self.read(c.right)
            unsigned = a or b
            if c.op in C_BINARY:
                return make(C_BINARY[c.op], left, right), unsigned
            if c.op in ("<<", ">>"):
                if right[0] != "c":
                    raise SyntaxError(f"a shift by {tree.show(c.right)}")
                return shift("shl" if c.op == "<<" else "shr" if a else "sar", left, right[2]), a
            if c.op in ("/", "%"):
                return make(("u" if unsigned else "") + ("quo" if c.op == "/" else "rem"), left, right), unsigned
            return zext(self.comparison(c.op, left, right, unsigned), 32), False
        if isinstance(c, tree.Choice):
            yes, a = self.read(c.yes)
            no, b = self.read(c.no)
            return ("select", 32, self.test(c.test), yes, no), a or b
        if isinstance(c, tree.Call):
            return self.call(c)
        if isinstance(c, tree.Member):
            record = self.symbols.names[c.base.name]
            field = self.symbols.structs[record.struct].fields[c.field]
            return self.whole(field.bits, field.signed, ("field", c.base.name, c.field), self.read(c.base.args[0])[0])
        if isinstance(c, tree.Index):
            table = self.symbols.names[c.base.name]
            return self.whole(table.bits, table.signed, ("table", c.base.name), self.read(c.index)[0])
        raise SyntaxError(f"cannot read {tree.show(c)}")

    @staticmethod
    def comparison(op, left, right, unsigned):
        if op in ("==", "!="):
            return make("eq" if op == "==" else "ne", left, right)
        if op in (">", ">="):
            left, right = right, left
        return make(("u" if unsigned else "s") + ("lt" if op in ("<", ">") else "le"), left, right)

    def test(self, c):
        """A condition, as 1 bit"""
        value, _ = self.read(c)
        if value[0] == "zext" and value[2][1] == 1:
            return value[2]
        return make("ne", value, ("c", 32, 0))

    def name(self, name):
        if name in self.local:
            bits, signed = self.local[name]
            return self.whole(bits, signed, ("local", name))
        symbol = self.symbols.names.get(name)
        if symbol is not None:
            if symbol.kind == "number":
                return leaf(32, symbol.address < 0, ("number", name)), symbol.address >= 0
            if symbol.kind in ("variable", "datum"):
                return self.whole(symbol.bits, symbol.signed, ("global", name))
            if symbol.kind == "table":
                return leaf(32, False, ("name", name)), True
        if name in self.symbols.addresses:
            return leaf(32, False, ("number", name)), True
        return leaf(32, False, ("name", name)), True

    def call(self, c):
        name = c.name
        if name in PARTS:
            inner, _ = self.read(c.args[0])
            bits = PARTS[name]
            width = self.width(c.args[0])
            offset = self.signed_number(c.args[1]) if len(c.args) > 1 else 0
            if offset >= 0 and offset * 8 + bits <= width:
                return zext(cut(inner, offset * 8, bits), 32), bits == 32
            return self.whole(bits, False, ("part", name, offset), trunc(inner, width))
        if name in ("LINKED", "IN_PAGE"):
            low = 16 if name == "LINKED" else 8
            base, link = self.read(c.args[0])[0], self.read(c.args[1])[0]
            return make("or", make("and", base, number(~full(low), 32)), link), True
        if name == "m68k_shift" and c.args[2:3] and isinstance(c.args[2], tree.Num) and isinstance(c.args[4], tree.Num):
            kind, bits, count = c.args[0].name, c.args[4].value, c.args[2].value
            inner = trunc(self.read(c.args[1])[0], bits)
            if kind in ("M68K_ROL", "M68K_ROR"):
                count = count % bits if kind == "M68K_ROL" else -count % bits
                return zext(make("or", shift("shl", inner, count), shift("shr", inner, bits - count)), 32), bits == 32
        if name in ("shl32", "shr32", "sar32"):
            inner, count = self.read(c.args[0])[0], c.args[1]
            count = trunc(self.read(count)[0], 5)
            return ("v" + name[:3], 32, inner, count), name != "sar32"
        symbol = self.symbols.names.get(name)
        if symbol is not None:
            address = self.read(c.args[0])[0]
            if symbol.kind == "array":
                return self.whole(symbol.bits, symbol.signed, ("array", name), address)
            if symbol.kind == "element":
                return self.whole(symbol.bits, symbol.signed, ("element", name), address)
        if name[:3] == "RAM" and name[3:] in ("8", "16", "32"):
            return self.whole(int(name[3:]), False, ("element", name), self.read(c.args[0])[0])
        if name in ("TABLE8", "TABLE16", "TABLE32"):
            return self.whole(int(name[5:]), False, ("inside", name, c.args[0].name), self.read(c.args[1])[0])
        args = [self.read(arg)[0] for arg in c.args]
        if name[:-1].rstrip("123") in ("io_read", "mem_read") or name.startswith(("io_read", "mem_read")):
            bits = int(name.split("read")[1])
            made = leaf(bits, False, ("read", name), *args)
            return zext(made, 32), True
        if name in self.functions:
            kind = self.functions[name][0]
            params = self.functions[name][1]
            args = [trunc(arg, WIDTHS[param.name][0]) if not param.stars else arg for arg, (param, _) in zip(args, params, strict=True)]
            if kind.name == "void":
                return leaf(32, False, ("call", name), *args), True
            bits, signed = WIDTHS[kind.name]
            return self.whole(bits, signed, ("call", name), *args)
        return leaf(32, False, ("call", name), *args), True

    def signed_number(self, c):
        value = self.read(c)[0]
        return value[2] - (1 << 32) if value[2] >> 31 else value[2]

    def width(self, c):
        """The bits of the variable or the field 'c' names"""
        if isinstance(c, tree.Name):
            return self.local[c.name][0] if c.name in self.local else self.symbols.names[c.name].bits
        if isinstance(c, tree.Member):
            return self.symbols.structs[self.symbols.names[c.base.name].struct].fields[c.field].bits
        if isinstance(c, tree.Call):
            return self.symbols.names[c.name].bits
        if isinstance(c, tree.Unary):
            return self.local["*" + c.value.name][0]
        raise SyntaxError(tree.show(c))

    def place(self, c):
        """(the leaf that is written, the bit it is written from, how many bits)"""
        if isinstance(c, tree.Call) and c.name in PARTS:
            bits, width = PARTS[c.name], self.width(c.args[0])
            offset = self.signed_number(c.args[1]) if len(c.args) > 1 else 0
            if offset >= 0 and offset * 8 + bits <= width:
                return self.place(c.args[0])[0], offset * 8, bits
        value = self.read(c)[0]
        while value[0] in ("zext", "sext"):
            value = value[2]
        if value[0] != "leaf":
            raise SyntaxError(f"not a place: {tree.show(c)}")
        return value, 0, value[1]


# ======== back to C ========

class Said:
    """A piece of C: 'form' says what its number is to the value's: "z" the value itself, "s" the value as a signed one,
    "m" equal in the value's low bits; 'unsigned', whether C has it as an unsigned of 32 bits; 'low' and 'high', what it can
    be"""
    __slots__ = ("c", "form", "unsigned", "low", "high")

    def __init__(self, c, form, unsigned, low, high):
        self.c, self.form, self.unsigned, self.low, self.high = c, form, unsigned, low, high


def hexadecimal(value):
    if value < 0:
        return tree.Num(value, f"-{-value}" if value > -10 else f"-0x{-value:X}")
    return tree.Num(value, str(value) if value < 10 else f"0x{value:X}" + ("u" if value > 0x7FFFFFFF else ""))


def decimal(value):
    return tree.Num(value, str(value))


class Writer:
    """Writes values as C. 'signed' says whether a leaf is a signed variable; the profile's names are the leaves' own"""

    def __init__(self, functions, symbols):
        self.functions, self.symbols = functions, symbols

    def range(self, form, bits):
        return (0, full(bits)) if form == "z" else (-(1 << (bits - 1)), full(bits - 1))

    def cast(self, name, said, form, bits):
        low, high = self.range(form, bits)
        return Said(tree.Cast(tree.Type(name, 0), said.c), form, name == "uint32_t", low, high)

    def done(self, value):
        """A call that is a statement"""
        return self.write(value, "m").c

    def write(self, value, want="m"):
        """'want': "z" or "s" for the exact number, "x" for either, "m" for any that has the value's low bits"""
        bits = value[1]
        said = self.say(value, want)
        if want == "m" or said.form == want or (want == "x" and said.form in ("z", "s")):
            if want == "s" and said.unsigned:
                if said.high <= 0x7FFFFFFF and bits < 32:
                    return said
                return self.cast("int32_t", said, "s", 32)
            return said
        if said.form in ("z", "s") and 0 <= said.low and said.high <= full(bits - 1):
            if want == "s" and said.unsigned and bits == 32:
                return self.cast("int32_t", said, "s", 32)
            return said                         # (below the sign bit: both)
        if said.form == "m" and want in ("z", "x") and 0 <= said.low and said.high <= full(bits):
            return Said(said.c, "z", said.unsigned, said.low, said.high)
        if said.form == "m" and want in ("s", "x") and not said.unsigned and -(1 << (bits - 1)) <= said.low and said.high <= full(bits - 1):
            return Said(said.c, "s", False, said.low, said.high)
        if bits not in (8, 16, 32):
            if want == "s":
                raise ValueError(f"a signed value of {bits} bits")
            return Said(tree.Binary("&", said.c, hexadecimal(full(bits))), "z", said.unsigned, 0, full(bits))
        return self.cast(("int" if want == "s" else "uint") + f"{bits}_t", said, "s" if want == "s" else "z", bits)

    def leaf(self, value):
        _, bits, signed, key, kids = value
        low, high = self.range("s" if signed else "z", bits)
        if not signed:
            high = bits_set(value)
        return Said(self.leaf_text(key, kids), "s" if signed else "z", not signed and bits == 32, low, high)

    def leaf_text(self, key, kids):
        kind = key[0]
        if kind in ("local", "global", "number", "name"):
            return tree.Name(key[1])
        if kind == "deref":
            return tree.Unary("*", tree.Name(key[1]))
        if kind == "ref":
            return tree.Unary("&", tree.Name(key[1]))
        if kind == "field":
            return tree.Member(tree.Call(key[1], [self.write(kids[0]).c]), key[2], True)
        if kind in ("table", "array") and kids[0][0] == "c":
            # (a number of elements of the address space: past its end is before the first)
            symbol = self.symbols.names[key[1]]
            size = symbol.step or symbol.bits // 8
            place = kids[0][2] * size & full(32)
            if place % size == 0:
                place = (place - (1 << 32) if place >> 31 else place) // size
                kids = (number(place, 32),) + tuple(kids[1:])
        if kind == "table":
            return tree.Index(tree.Name(key[1]), self.write(kids[0]).c)
        if kind in ("array", "element"):
            return tree.Call(key[1], [self.write(kids[0]).c])
        if kind == "part":
            args = [self.write(kids[0]).c] + ([hexadecimal(key[2])] if key[1].startswith("AT") else [])
            return tree.Call(key[1], args)
        if kind == "inside":
            return tree.Call(key[1], [tree.Name(key[2]), self.write(kids[0]).c])
        if kind == "made":
            return tree.Call(key[1], [self.write(kid, "s" if kid[0] == "c" else "m").c for kid in kids])
        if kind in ("call", "read"):
            known = self.functions.get(key[1])
            args = []
            for index, kid in enumerate(kids):
                if known and not known[1][index][0].stars:
                    args.append(self.argument(key[1], known[1][index][1], kid))
                else:
                    args.append(self.write(kid, "m" if known or kind == "read" else "z").c)
            return tree.Call(key[1], args)
        raise TypeError(key)

    def place_text(self, leaf):
        """A leaf as it is written to"""
        return self.leaf_text(leaf[3], leaf[4])

    def argument(self, called, param, value):
        """What a call hands a parameter"""
        return self.write(value, "m").c

    def say(self, value, want):
        kind, bits = value[0], value[1]
        if kind == "leaf":
            return self.leaf(value)
        if kind == "c":
            plain = value[2]
            if (want == "s" or (want == "m" and plain > full(bits) - 0x100 and bits == 32)) and plain >> (bits - 1):
                return Said(hexadecimal(plain - (1 << bits)), "s", False, plain - (1 << bits), plain - (1 << bits))
            return Said(hexadecimal(plain), "z", plain > 0x7FFFFFFF, plain, plain)
        if kind == "trunc":
            inner = value[2]
            if inner[0] in ("shr", "sar") and bits + inner[3] <= inner[1]:
                # (what is shifted in is cut off: the sign does not matter)
                of = self.write(inner[2], "x")
                if of.unsigned or of.form == "z":
                    low, high = of.low >> inner[3], of.high >> inner[3]
                else:
                    low, high = of.low >> inner[3], of.high >> inner[3]
                return Said(tree.Binary(">>", of.c, decimal(inner[3])), "m", of.unsigned, low, high)
            of = self.write(inner, "m")
            return Said(of.c, "m", of.unsigned, of.low, of.high)
        if kind == "zext":
            if value[2][1] == 1:
                return self.write(value[2], "z")
            of = self.write(value[2], "z")
            return Said(of.c, "z", of.unsigned, of.low, of.high)
        if kind == "sext":
            of = self.write(value[2], "s")
            return Said(of.c, "s", of.unsigned, of.low, of.high)
        if kind in COMPARISONS:
            return Said(self.comparison(value), "z", False, 0, 1)
        if kind in ("land", "lor"):
            return Said(tree.Binary("&&" if kind == "land" else "||", self.test(value[2]), self.test(value[3])), "z", False, 0, 1)
        if kind == "select":
            ask = "s" if want == "s" else "z"
            a, b = self.write(value[3], ask), self.write(value[4], ask)
            return Said(tree.Choice(self.test(value[2]), a.c, b.c), ask, a.unsigned or b.unsigned, min(a.low, b.low), max(a.high, b.high))
        if kind == "lnot":
            return Said(tree.Unary("!", self.write(value[2], "z").c), "z", False, 0, 1)
        if kind in ("shl", "shr", "sar"):
            return self.shifted(value, want)
        if kind in VARIABLE_SHIFTS:
            of, count = self.write(value[2], {"vshl": "m", "vshr": "z", "vsar": "s"}[kind]), self.write(value[3], "z")
            c = tree.Binary("<<" if kind == "vshl" else ">>", of.c, count.c)
            if kind == "vshl":
                if bits == 32 and not of.unsigned and value[2][0] != "c":
                    of = self.cast("uint32_t", of, "z", 32)
                    c = tree.Binary("<<", of.c, count.c)
                return Said(c, "m" if bits < 32 else "z" if of.unsigned else "s", of.unsigned, 0 if of.unsigned else -(1 << 31),
                            full(32) if of.unsigned else full(31))
            return Said(c, "z" if kind == "vshr" else "s", of.unsigned, min(of.low, 0), of.high)
        if kind in ("neg", "not"):
            of = self.write(value[2], "x" if kind == "neg" else "m")
            if kind == "neg":
                if of.unsigned:
                    return Said(tree.Binary("-", hexadecimal(0), of.c), "z" if bits == 32 else "m", True, 0, full(32))
                return Said(tree.Unary("-", of.c), "s" if bits == 32 else "m", False, -of.high, -of.low)
            return Said(tree.Unary("~", of.c), ("z" if of.unsigned else "s") if bits == 32 else ("s" if of.form == "s" else "m"),
                        of.unsigned, 0 if of.unsigned else ~of.high, full(32) if of.unsigned else ~of.low)
        return self.binary(value, want)

    def test(self, value):
        return self.write(value, "z").c

    def shifted(self, value, want):
        kind, bits, inner, count = value
        if kind == "shl":
            of = self.write(inner, "m")
            low, high = of.low << count, of.high << count
            c = tree.Binary("<<", of.c, decimal(count))
            if inner[0] == "shl" or isinstance(of.c, tree.Binary) and of.c.op == "<<":
                pass
            if of.unsigned:
                return Said(c, "z" if bits == 32 else "m", True, 0, full(32) if high > full(32) else high)
            if bits == 32 and high > 0x7FFFFFFF and of.low >= 0:
                # (an unsigned's shift: into the sign bit)
                return Said(tree.Binary("<<", self.cast("uint32_t", of, "z", 32).c, decimal(count)), "z", True, 0, full(32))
            return Said(c, "s" if bits == 32 else "m", False, low, high)
        if kind == "shr":
            of = self.write(inner, "z")
            if bits == 32 and not of.unsigned and of.low < 0:
                of = self.cast("uint32_t", of, "z", 32)
            return Said(tree.Binary(">>", of.c, decimal(count)), "z", of.unsigned, of.low >> count, of.high >> count)
        of = self.write(inner, "s")
        return Said(tree.Binary(">>", of.c, decimal(count)), "s", False, of.low >> count, of.high >> count)

    def binary(self, value, want):
        kind, bits, left, right = value
        op = {"add": "+", "sub": "-", "mul": "*", "and": "&", "or": "|", "xor": "^", "quo": "/", "uquo": "/", "rem": "%",
              "urem": "%"}[kind]
        if kind in ("quo", "rem"):
            a, b = self.write(left, "s"), self.write(right, "s")
            return Said(tree.Binary(op, a.c, b.c), "s", False, *self.range("s", bits))
        if kind in ("uquo", "urem"):
            a, b = self.write(left, "z"), self.write(right, "z")
            if bits == 32 and not (a.unsigned or b.unsigned) and (a.high > full(31) or b.high > full(31)):
                a = self.cast("uint32_t", a, "z", 32)
            return Said(tree.Binary(op, a.c, b.c), "z", a.unsigned or b.unsigned, 0, a.high)
        if kind == "add" and right[0] == "c" and right[2] >> (bits - 1):
            # (less, not more by nearly the whole)
            op, right = "-", number(-right[2], bits)
        if kind == "and" and right[0] == "c":
            mask, cleared = right[2], full(bits) & ~right[2]
            if len(f"{cleared:X}") < len(f"{mask:X}") and cleared:
                a = self.write(left, want if want in ("z", "s") else "m")
                c = tree.Binary("&", a.c, tree.Unary("~", hexadecimal(cleared)))
                return Said(c, a.form, a.unsigned, min(a.low, -(1 << 31) if a.low < 0 else 0), a.high)
            a = self.write(left, "m")
            return Said(tree.Binary("&", a.c, hexadecimal(mask)), "z", a.unsigned, 0, mask)
        if kind in ("and", "or", "xor"):
            ask = want if want in ("z", "s") else "m"
            a, b = self.write(left, ask), self.write(right, ask)
            unsigned = a.unsigned or b.unsigned
            if bits == 32:
                form = "z" if unsigned else "s"
            elif a.form == b.form:
                form = a.form
            elif kind == "and" and "z" in (a.form, b.form):
                form = "z"
            elif 0 <= a.low and 0 <= b.low and a.form != "m" != b.form:
                form = "z"
            else:
                form = "m"
            if a.low >= 0 and b.low >= 0:
                low, high = 0, full(max(a.high, b.high).bit_length())
            else:
                low, high = -(1 << 31), full(31)
            if unsigned:
                low, high = 0, full(32) if high < 0 or low < 0 else high
            return Said(tree.Binary(op, a.c, b.c), form, unsigned, low, high)
        a, b = self.write(left, "m"), self.write(right, "m")
        unsigned = a.unsigned or b.unsigned
        if op == "+":
            low, high = a.low + b.low, a.high + b.high
        elif op == "-":
            low, high = a.low - b.high, a.high - b.low
        else:
            ends = [x * y for x in (a.low, a.high) for y in (b.low, b.high)]
            low, high = min(ends), max(ends)
        if unsigned and (low < 0 or high > full(32)):
            low, high = 0, full(32)
        if bits == 32:
            if unsigned:
                return Said(tree.Binary(op, a.c, b.c), "z", True, low, high)
            return Said(tree.Binary(op, a.c, b.c), "s", False, max(low, -(1 << 31)), min(high, full(31)))
        return Said(tree.Binary(op, a.c, b.c), "m", unsigned, low, high)

    def comparison(self, value):
        kind, _, left, right = value
        bits = left[1]
        op = {"eq": "==", "ne": "!=", "ult": "<", "ule": "<=", "slt": "<", "sle": "<="}[kind]
        if kind in ("eq", "ne"):
            a, b = self.write(left, "x"), self.write(right, "x")
            if bits < 32 and a.form != b.form and not (self.both(a, bits) or self.both(b, bits)):
                if right[0] == "c":
                    b = self.write(right, a.form)
                else:
                    # (the one that takes no second cast)
                    form = b.form if isinstance(a.c, tree.Cast) else a.form
                    a, b = self.write(left, form), self.write(right, form)
            elif right[0] == "c":
                b = self.write(right, a.form)
        else:
            form = "z" if kind[0] == "u" else "s"
            a, b = self.write(left, form), self.write(right, form)
            if form == "z" and bits == 32 and not a.unsigned and not b.unsigned and (a.low < 0 or b.low < 0):
                a = self.cast("uint32_t", a, "z", 32)
            if form == "s" and (a.unsigned or b.unsigned) and (a.low < 0 or b.low < 0):
                a = self.cast("int32_t", a, "s", 32) if a.unsigned else a
                b = self.cast("int32_t", b, "s", 32) if b.unsigned else b
        # a number goes on the right: x >= 5, not 4 < x; 4 < x is x > 4
        if left[0] == "c" and right[0] != "c":
            return tree.Binary({"<": ">", "<=": ">=", "==": "==", "!=": "!="}[op], b.c, a.c)
        return tree.Binary(op, a.c, b.c)

    @staticmethod
    def both(said, bits):
        return 0 <= said.low and said.high <= full(bits - 1)
