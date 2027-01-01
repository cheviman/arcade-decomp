# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        bytes.py
Description: one byte of a 16-bit value written alone, as a byte
Version:     0.1.0
Created:     30-12-2026
Modified:    30-12-2026
Author:      Sebastian Toyos

A CPU of 8 bits writes one byte of a word and leaves the other, and the C says it with masks:
"object->floor_z = (object->floor_z & 0xFF00u) | height;". Here:

  - Alone   it is "LOW_BYTE(object->floor_z) = height;", or HIGH_BYTE(...) (the runtime's macros, the same for both orders of
            the bytes). What goes in the low one has to fit in it, by its type or its range: the masks would put the rest
            of it in the high one.
            A local variable is not cut in two: only "x += step << 8;" is.
  - Whole   the two bytes of one value put together again, "(x & 0xFF00u) | (uint8_t)x", are the value; and so are two
            writes one after the other: the two bytes of a word ("HIGH_BYTE(a) = b >> 8; LOW_BYTE(a) = b;" is "a = b;"), a
            word and the byte after it copied as a byte and a word ("HIGH_BYTE(a) = b >> 8;
            ACROSS16(a, 1) = ((b & 0xFFu) << 8) | b_fraction;" is "a = b; a_fraction = b_fraction;"), and a word cleared
            but for the byte that is written next ("x &= 0xFFu; LOW_BYTE(x) = y;" is "x = y;").

A byte that the program uses as a variable of its own (a wait counted in a word's high byte) is better a name in symbols.txt,
"480B var step_wait u8" beside the word's, which the C has from the start.
"""
import copy
import re
from collections import Counter

from .c_text import Expression
from .casts import Body, Types, headers_of
from .copies import bare, number_of, said as c_of
from .fields import closed, number
from .leftovers import Unit

HIGH, LOW = "HIGH_BYTE", "LOW_BYTE"
STEPS = {"+": "++", "-": "--"}


def binary(node, mark):
    """The two sides of "a MARK b", or (None, None)"""
    node = bare(node)
    return node.parts if node.kind == "binary" and node.value == mark else (None, None)


def mask_of(node):
    """The number a mask is, 16 bits of it ("~0xFFu" too), or None"""
    node = bare(node)
    if node.kind == "unary" and node.value == "~" and number_of(node.parts[0]) is not None:
        return ~number_of(node.parts[0]) & 0xFFFF
    return number_of(node)


def masked(node):
    """(what, the mask) of "what & 0xFFu", or (None, None)"""
    left, right = binary(node, "&")
    return (left, mask_of(right)) if left is not None else (None, None)


def called(node):
    return node.parts[0].value if node.kind == "call" and node.parts[0].kind == "name" else None


def call(name, *parts):
    return Expression("call", None, [Expression("name", name, [], 0, 0), *parts], 0, 0)


def assign(left, right, mark="="):
    return Expression("assign", mark, [left, right], 0, 0)


class Bytes:
    def __init__(self, unit, types, after, count):
        """'after': {a word of the memory: the name of the byte right after it}"""
        self.unit, self.after, self.count = unit, after, count
        self.body = Body(unit, types)
        self.touched = False

    def wide(self, node):
        """Is it a place of 16 bits?"""
        node = bare(node)
        kind = self.body.kind(node) if node.kind in ("name", "member") else None
        return kind is not None and kind[0] == "int" and kind[1] == 16

    def fits(self, node):
        value = self.body.value(node)
        return value is not None and 0 <= value.low and value.high <= 0xFF

    def is_half(self, node, target, half):
        """Is it that byte of the same place, "(uint8_t)x", "x & 0xFFu", "x >> 8"?"""
        node = bare(node)
        text = c_of(target)
        if half == HIGH:
            left, right = binary(node, ">>")
            return left is not None and number_of(right) == 8 and c_of(bare(left)) == text
        if node.kind == "cast" and node.value == "uint8_t":
            return c_of(bare(node.parts[0])) == text
        left, mask = masked(node)
        return left is not None and mask == 0xFF and c_of(bare(left)) == text

    def low_core(self, node, target):
        """What goes in the low byte, whose cut to a byte the place itself does: (the node, may it go by the place?)"""
        node = bare(node)
        if node.kind == "cast" and node.value == "uint8_t":
            return node.parts[0], True
        left, mask = masked(node)
        if left is not None and mask == 0xFF:
            return left, True
        return node, self.fits(node)

    def written(self, target, half, value):
        """The byte of 'target' set to 'value' (its low 8 bits)"""
        value = bare(value)
        if target.kind == "name":
            return self.higher(target, value) if half == HIGH else None
        place = call(half, copy.deepcopy(target))
        self.count["alone"] += 1
        for mark in ("+", "-", "^", "|", "&"):
            left, right = binary(value, mark)
            if left is None:
                continue
            # (the low byte of a sum or of bits is that of the low bytes: the whole place stands for its byte)
            sides = [(left, right)] + ([(right, left)] if mark != "-" else [])
            for one, other in sides:
                if self.is_half(one, target, half) or half == LOW and c_of(bare(one)) == c_of(target):
                    if mark in STEPS and number_of(other) == 1:
                        return Expression("postfix", STEPS[mark], [place], 0, 0)
                    return assign(place, copy.deepcopy(bare(other)), mark + "=")
        return assign(place, value)

    def higher(self, target, value):
        """What a local variable's high byte goes up by, as "x += step << 8;"; or None (its address is not for the taking:
        the other passes follow a variable by its name)"""
        for one, other in (binary(value, "+"), binary(value, "+")[::-1]):
            if one is not None and self.is_half(one, target, HIGH):
                self.count["a variable's"] += 1
                return assign(target, Expression("binary", "<<", [closed(copy.deepcopy(bare(other))), number(8)], 0, 0), "+=")
        return None

    def assigned(self, node):
        """An assignment that writes one byte of its place, as that; or None"""
        target, value = node.parts
        if node.value != "=" or target.kind not in ("name", "member") or not self.wide(target):
            return None
        kept, new = binary(value, "|")
        if kept is None:
            return None
        whole, mask = masked(kept)
        if whole is None or c_of(bare(whole)) != c_of(target) or mask not in (0xFF, 0xFF00):
            return None
        if mask == 0xFF00:
            core, right = self.low_core(new, target)
            if not right:
                self.count["left, more than a byte may go in"] += 1
                return None
            return self.written(target, LOW, core)
        if number_of(new) is not None and number_of(new) & 0xFF == 0:
            return self.written(target, HIGH, number(number_of(new) >> 8 & 0xFF))
        up, by = binary(new, "<<")
        if up is None or number_of(by) != 8:
            return None
        left, mask = masked(up)
        return self.written(target, HIGH, left if left is not None and mask == 0xFF else up)

    def together(self, node):
        """ "(x & 0xFF00u) | (uint8_t)x" as x cut to 16 bits, or "(x & ~0xFFu) | ((x & 0xC0u) + 0xFu)" as one sum; or None"""
        kept, low = binary(node, "|") if node.kind == "binary" else (None, None)
        if kept is None:
            return None
        whole, mask = masked(kept)
        if whole is None or mask != 0xFF00:
            return None
        if self.is_half(low, bare(whole), LOW):
            value = self.body.value(whole)
            self.count["whole"] += 1
            if value is not None and 0 <= value.low and value.high <= 0xFFFF:
                return whole
            return Expression("cast", "uint16_t", [closed(copy.deepcopy(whole))], 0, 0)
        part, more = binary(low, "+")
        if part is not None and number_of(more) is not None:
            again, bits = masked(part)
            if again is not None and bits is not None and c_of(bare(again)) == c_of(bare(whole)) \
                    and bits + number_of(more) <= 0xFF and self.wide(whole):
                self.count["whole"] += 1
                return Expression("binary", "+", [closed(Expression("binary", "&", [whole, number(0xFF00 | bits)], 0, 0)),
                                                  more], 0, 0)
        return None

    def through(self, node):
        """'node' with its bytes by their names"""
        if node.kind == "assign":
            new = self.assigned(node)
            if new is not None:
                self.touched = True
                new.parts[1:] = [self.through(part) for part in new.parts[1:]]
                return new
        new = self.together(node)
        if new is not None:
            self.touched = True
            return self.through(new)
        node.parts[:] = [self.through(part) for part in node.parts]
        if node.kind == "paren" and (node.parts[0].kind in ("name", "member", "call", "paren", "number")
                                     or node.parts[0].kind == "cast" and node.parts[0].value in ("uint8_t", "uint16_t")):
            return node.parts[0]
        if node.kind == "assign" and node.parts[1].kind == "paren":
            node.parts[1] = node.parts[1].parts[0]
        if node.kind == "cast" and node.value in ("int16_t", "uint16_t") and self.touched:
            inner = bare(node.parts[0])
            if inner.kind == "cast" and inner.value == "uint16_t":
                node.parts[0] = inner.parts[0]
        # (the place it goes in is of 16 bits: it does the cut)
        if node.kind == "assign" and node.value == "=" and node.parts[1].kind == "cast" and node.parts[1].value == "uint16_t" \
                and self.touched and node.parts[0].kind in ("name", "member") and self.wide(node.parts[0]):
            return assign(node.parts[0], bare(node.parts[1].parts[0]))
        return node

    def copied(self, first, second):
        """The two writes that a byte and a word copied one after the other are, or None"""
        if not (first.kind == second.kind == "assign" and first.value == second.value == "="):
            return None
        high, across = first.parts[0], second.parts[0]
        if called(high) != HIGH or called(across) != "ACROSS16" or number_of(across.parts[2]) != 1 \
                or c_of(high.parts[1]) != c_of(across.parts[1]):
            return None
        target = high.parts[1]
        value, by = binary(first.parts[1], ">>")
        up, fraction = binary(second.parts[1], "|")
        low, eight = binary(up, "<<") if up is not None else (None, None)
        whole, mask = masked(low) if low is not None else (None, None)
        if value is None or whole is None or number_of(by) != 8 or number_of(eight) != 8 or mask != 0xFF \
                or c_of(bare(whole)) != c_of(bare(value)) or not self.fits(fraction):
            return None
        after = self.after.get(c_of(target))
        if after is None:
            return None
        self.count["copied with the byte after them"] += 1
        return [assign(target, bare(value)), assign(Expression("member", "." + after, target.parts, 0, 0), bare(fraction))]

    def halved(self, first, second):
        """The one write that the two bytes of a value written one after the other are, or None"""
        if not (first.kind == second.kind == "assign" and first.value == second.value == "="):
            return None
        halves = {called(one.parts[0]): one for one in (first, second)}
        if set(halves) != {HIGH, LOW}:
            return None
        (_, target), (_, again) = halves[HIGH].parts[0].parts, halves[LOW].parts[0].parts
        value, by = binary(halves[HIGH].parts[1], ">>")
        whole = bare(halves[LOW].parts[1])
        if value is None or number_of(by) != 8 or c_of(again) != c_of(target) or c_of(bare(value)) != c_of(whole) \
                or whole.kind not in ("name", "member") or c_of(whole) == c_of(target):
            return None
        self.count["both written"] += 1
        return [assign(target, whole)]

    def cleared(self, first, second):
        """The one write that a word cleared but for the byte written next is, or None"""
        if not (first.kind == second.kind == "assign" and first.value == "&=" and second.value == "="
                and mask_of(first.parts[1]) == 0xFF and called(second.parts[0]) == LOW):
            return None
        target = first.parts[0]
        if c_of(second.parts[0].parts[1]) != c_of(target) or not self.wide(target):
            return None
        value = bare(second.parts[1])
        self.count["cleared and written"] += 1
        return [assign(target, value if self.fits(value) else Expression("cast", "uint8_t", [closed(value)], 0, 0))]

    def joined(self, statements):
        """The writes next to each other that are one"""
        for statement in statements:
            self.joined(statement.body)
            self.joined(statement.other)
        for at in range(len(statements) - 2, -1, -1):
            pair = statements[at:at + 2]
            if any(each.kind != "expression" or len(each.expressions) != 1 for each in pair):
                continue
            first, second = (each.expressions[0] for each in pair)
            new = self.copied(first, second) or self.halved(first, second) or self.cleared(first, second)
            if new is None:
                continue
            for statement, node in zip(pair, new):
                statement.expressions = [node]
            del statements[at + len(new):at + 2]

    def run(self):
        for statement in self.unit.statements():
            statement.expressions[:] = [self.through(each) for each in statement.expressions]
        if self.touched:
            self.joined(self.unit.function.body)
        self.unit.changed = self.touched
        return self.touched


def tidy(texts, prototypes, parts, opened, said):
    """The program's C and prototypes ({entry: text}), changed; see plainer.py"""
    types, count, found = Types(headers_of(parts, opened, prototypes, said), said), Counter(), {}
    known = {(field.address, field.bits): field.name for field in opened.structure.fields.values() if not field.count
             and field.families == {None}}
    after = {f"ram.{name}": known[place + 2, 8] for (place, bits), name in known.items() if bits == 16 and (place + 2, 8) in known}
    wanted = re.compile(r"0xFF(?:00)?u?\)+ \|")
    for key, text in texts.items():
        if not wanted.search(text):
            continue
        unit = Unit(text)
        if not unit.same and unit.function.body:
            raise SystemExit(f"bytes: {unit.name}: not written back as it was")
        if unit.function.body and Bytes(unit, types, after, count).run():
            found[key] = unit.text()
    print(f"bytes:      {len(found)} functions; " + ", ".join(f"{number} {what}" for what, number in count.most_common()))
    return {key: found.get(key, text) for key, text in texts.items()}, prototypes
