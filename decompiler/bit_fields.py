# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        bit_fields.py
Description: a value put together from parts of others, as those parts: which bits of what go where
Version:     0.1.0
Created:     23-12-2026
Modified:    23-12-2026
Author:      Sebastian Toyos

A CPU that writes the low byte or word of a register and then shifts, rotates or exchanges the whole of it builds a value a
part at a time: ((uint16_t)((((x << 8) & ~0xFFu) | a) * 2u) & ~0xFFu) | b. What it builds is an "or" of parts of a few
values, each moved to its place: ((a & 0x7Fu) << 1) ... fields() finds them from the outside in, with the bits that are
wanted: what is shifted out, or written over later, is asked of nothing and is not there. rewritten() is the same value
written as that "or".
"""
from v60 import ir

MOST = 10                  # parts of one value, at most: past that the steps read better than the sum
CARRIES = ("zext", "trunc", "fits")


def full(bits):
    return (1 << bits) - 1


def constant(node):
    return node.value if isinstance(node, ir.Const) else None


def rotation(node):
    """(value, places to the left) of a rotation by a constant, or None"""
    if node.name not in ("helper:ror", "helper:rol") or constant(node.args[1]) is None:
        return None
    count = node.args[1].value % node.bits
    if node.args[0].bits != node.bits or not count:
        return None
    return node.args[0], count if node.name == "helper:rol" else node.bits - count


def shift_left(node):
    """(value, places) of a shift to the left by a constant, however it is written, or None"""
    left, right = node.args[0], node.args[1] if len(node.args) > 1 else None
    if node.name == "shl" and constant(right) is not None and right.value < node.bits:
        return left, right.value
    if node.name == "add" and left == right:
        return left, 1
    if node.name == "mul" and constant(right) and right.value & (right.value - 1) == 0:
        return left, right.value.bit_length() - 1
    return None


def fields(node, want):
    """[(value, its bits, places to the left)] whose "or" is 'node' in the bits 'want'; value is None for a constant"""
    want &= full(node.bits)
    if not want:
        return []
    if isinstance(node, ir.Const):
        return [(None, node.value & want, 0)] if node.value & want else []
    if isinstance(node, ir.Op):
        if node.name in CARRIES:
            return fields(node.args[0], want)
        if node.name == "and":
            for value, mask in (node.args, node.args[::-1]):
                if constant(mask) is not None:
                    return fields(value, want & mask.value)
        if node.name == "or":
            return fields(node.args[0], want) + fields(node.args[1], want)
        turned = rotation(node)
        if turned is not None:
            value, places = turned
            return moved(value, want, places) + moved(value, want, places - node.bits)
        shifted = shift_left(node)
        if shifted is not None:
            return moved(shifted[0], want, shifted[1])
        if node.name == "shr" and constant(node.args[1]) is not None and node.args[1].value < node.bits:
            return moved(node.args[0], want, -node.args[1].value)
    return [(node, want, 0)]


def moved(value, want, places):
    wanted = want >> places if places >= 0 else want << -places
    return [(part, bits, by + places) if part is not None else
            (None, bits << places if places >= 0 else bits >> -places, 0) for part, bits, by in fields(value, wanted)]


def keeps_part(node):
    """The value whose upper part an "or" keeps ((VALUE & ~0xFFu) | x), or None"""
    if not (isinstance(node, ir.Op) and node.name == "or"):
        return None
    for arm in node.args:
        if isinstance(arm, ir.Op) and arm.name == "and" and constant(arm.args[1]) is not None:
            cleared = full(node.bits) & ~arm.args[1].value
            if cleared and cleared & (cleared + 1) == 0:
                value = arm.args[0]
                while isinstance(value, ir.Op) and value.name in CARRIES:
                    value = value.args[0]
                return value
    return None


def parts_below(node):
    """The "or"s, and what they are made of, that fields() goes through"""
    yield node
    if isinstance(node, ir.Op):
        if node.name in CARRIES or node.name in ("and", "or", "shr") or rotation(node) or shift_left(node):
            for arg in node.args:
                yield from parts_below(arg)


def rewritten(node, bits=None):
    """'node' as the "or" of its parts, when it puts a part of a worked out value into another, or when the bits
    wanted ('bits', the width of what takes it) leave nothing of one it keeps; None to leave it as it is"""
    kept = [value for value in map(keeps_part, parts_below(node)) if value is not None]
    if not kept:
        return None
    want = full(node.bits if bits is None else min(bits, node.bits))
    found = {}
    for value, mask, places in fields(node, want):
        key = (value, places)
        found[key] = found.get(key, 0) | mask
    values = [value for value, _ in found if value is not None]
    lost = [value for value in kept if not isinstance(value, ir.Op) and value not in values]
    if not lost and not any(isinstance(value, ir.Op) and value.name != "sext" for value in kept):
        return None
    if not found or len(found) > MOST:
        return None
    if any(values.count(value) > 1 and not isinstance(value, (ir.Reg, ir.Temp)) for value in values):
        return None    # (what is worked out once, or read from a device, is not worked out twice)
    built = None
    for (value, places), mask in found.items():
        part = placed(value, mask, places, node.bits)
        built = part if built is None else ir.op("or", (built, part), node.bits)
    return built if built != node else None


def placed(value, mask, places, bits):
    if value is None:
        return ir.Const(mask, bits)
    width = value.bits
    reach = full(width)
    if places > 0:
        reach &= full(bits) >> places
        width = bits
    elif places < 0:
        reach &= ~full(-places)
    part = value if value.bits >= width else ir.zext(value, width)
    if mask & reach != reach and mask in (0xFF, 0xFFFF) and part.bits > 16:
        part = ir.zext(ir.trunc(part, mask.bit_length()), part.bits)
    elif mask & reach != reach:
        part = ir.op("and", (part, ir.Const(mask, part.bits)), part.bits)
    if places > 0:
        if part.bits > bits:
            part = ir.trunc(part, bits)
        return ir.op("shl", (part, ir.Const(places, 8)), bits)
    if places < 0:
        part = ir.op("shr", (part, ir.Const(-places, 8)), part.bits)
    return ir.trunc(part, bits) if part.bits > bits else ir.zext(part, bits)
