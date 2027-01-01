# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        wide_sums.py
Description: a sum or subtraction an 8-bit CPU does in two steps, 16 bits and then a byte with the carry, as one
Version:     0.1.0
Created:     29-12-2026
Modified:    29-12-2026
Author:      Sebastian Toyos

A 24-bit value (a position and its fraction) moves by a 16-bit speed like this on the 053248:

    LDD #$0D,X      its low 16 bits
    ADDD #$0F,X     plus the speed
    STD #$0D,X
    LDB #$0F,X      the speed's high byte,
    SEX             whose sign is the byte that goes above it
    ADCA #$0C,X     plus the value's high byte and the carry
    STA #$0C,X

Where the 16-bit sum stands, this puts the whole one, at 32 bits: (value << 8 | fraction) + (signed) speed. The low 16
bits, the high byte and the memory they go to are parts of it, and nobody reads the carry. It works on the lifted code
of a block, before the data flow, following what every register and temporary holds.

A decimal sum is "ADDA; DAA": the byte's sum, its half carry and its carry, and the correction they make. Here it is
bcd_add8 of the two bytes (and the carry that came in), and two of them, one byte above the other and joined by the
carry, bcd_add16 of the two words.

What has to be sure, or the sum stays as it is: the carry the second step reads is the first one's; nothing between them
calls or writes the memory of what is read again earlier (two places are apart when they are the same register's or two
constants, and their bytes do not meet). What is read earlier is work RAM or the program's data, where reading does
nothing else (does_something).
"""
from v60 import ir

from . import cleanup, structure

ZERO = ("c", 0)
WIDE = "_wide"      # how the name of a whole sum's temporary ends (tADDRESS_90_wide: "local FUNCTION ADDRESS t90 NAME")


# ---- what a value is, followed through a block ----

def high(value):
    kind = value[0]
    if kind == "c":
        return ("c", (value[1] >> 8) & 0xFF)
    return value[1] if kind == "pair" else ("hi", value)


def low(value):
    kind = value[0]
    if kind == "c":
        return ("c", value[1] & 0xFF)
    return value[2] if kind == "pair" else ("lo", value)


def pair(first, second):
    if first[0] == "c" and second[0] == "c":
        return ("c", first[1] << 8 | second[1])
    if first[0] == "hi" and second == ("lo", first[1]):
        return first[1]
    return ("pair", first, second)


def sign(value):
    return ("c", 0xFF if value[1] & 0x80 else 0) if value[0] == "c" else ("sign", value)


def parts_of(name):
    """What the whole sum in the temporary 'name' has: (its low 16 bits, the 16 above its lowest byte, its byte 2)"""
    bytes_ = [("part", name, place) for place in range(3)]
    return pair(bytes_[1], bytes_[0]), pair(bytes_[2], bytes_[1]), bytes_[2]


def part_of(node):
    """The parts of a whole sum that trunc(sum) or trunc(sum >> 8 or 16) is, or None"""
    inner, place = node.args[0], 0
    if isinstance(inner, ir.Op) and inner.name == "shr" and isinstance(inner.args[1], ir.Const):
        inner, place = inner.args[0], inner.args[1].value
    if not (isinstance(inner, ir.Temp) and inner.bits == 32 and inner.name.endswith(WIDE)):
        return None
    word, above, top = parts_of(inner.name)
    return {(16, 0): word, (16, 8): above, (8, 0): word[2], (8, 8): word[1], (8, 16): top}.get((node.bits, place))


def either(first, second):
    """first | second for two bytes one of which is 0, or None"""
    return second if first == ZERO else first if second == ZERO else None


def does_something(address):
    """Does reading a place (a value) do more than read it: a register of the board, at its address or by an index from
    it? A pointer and a small offset is a record's field."""
    effect = cleanup.EFFECT_READS
    if effect is None:
        return False
    base, offset = apart(address)
    if base is None:
        return effect(offset)
    table = next((part[1] for part in base[3:] if part[0] == "c"), None) if base[:2] == ("op", "add") else None
    return table is not None and effect(table) or cleanup.FIELD_OFFSETS <= offset < 0x8000 and effect(offset)


class State:
    """What the registers and the temporaries hold at a place of a block"""

    def __init__(self, places):
        self.places = places
        self.flags = {}
        self.memory = {}        # {(address, bytes): value}: what the last load or store of it left known
        self.registers = {}
        self.temps = {}         # {name: value}
        self.holders = {}       # {value: the first Temp that holds it}
        self.count = 0

    def unknown(self):
        self.count += 1
        return ("unknown", self.count)

    def value(self, node):
        if isinstance(node, ir.Const):
            return ("c", node.value)
        if isinstance(node, ir.Reg):
            return self.registers.get(node.index, ("in", node.index, node.bits))
        if isinstance(node, ir.Temp):
            return self.temps.get(node.name) or ("temp", node.name)
        if isinstance(node, ir.Flag):
            return self.flags.get(node.name, ("flag", node.name))
        if isinstance(node, ir.Stack):    # (what the function pushed, once stack.py made it a slot)
            return self.loaded(slot(node.offset), node.bits)
        if not isinstance(node, ir.Op):
            return self.unknown()
        name, args = node.name, node.args
        if node.bits == 16 and name in ("and", "or", "shl", "zext", "sext"):
            found = self.bytes_of(name, args)
            if found is not None:
                return found
        if name == "trunc" and args[0].bits == 32 and part_of(node) is not None:
            return part_of(node)
        if name == "trunc" and node.bits == 8 and args[0].bits == 16:
            inner = args[0]
            if isinstance(inner, ir.Op) and inner.name == "shr" and inner.args[1] == ir.Const(8, 8):
                return high(self.value(inner.args[0]))
            return low(self.value(inner))
        values = tuple(self.value(arg) for arg in args)
        if name == "add" and node.bits == 16 and values[1][0] == "c":
            base, offset = apart(values[0])
            offset = (offset + values[1][1]) & 0xFFFF
            return ("c", offset) if base is None else base if offset == 0 else ("at", base, offset)
        return ("op", name, node.bits) + values

    def bytes_of(self, name, args):
        if name == "zext":
            return pair(ZERO, self.value(args[0])) if args[0].bits == 8 else None
        if name == "sext":
            value = self.value(args[0])
            return pair(sign(value), value) if args[0].bits == 8 else None
        first, second = self.value(args[0]), self.value(args[1])
        if name == "shl":
            return pair(low(first), ZERO) if second == ("c", 8) else None
        if name == "and":
            return {("c", 0xFF): pair(ZERO, low(first)), ("c", 0xFF00): pair(high(first), ZERO)}.get(second)
        above, below = either(high(first), high(second)), either(low(first), low(second))
        return pair(above, below) if above is not None and below is not None else None

    def byte_at(self, address):
        """The byte known to be at 'address', or None"""
        if (address, 1) in self.memory:
            return self.memory[address, 1]
        for whole, part in ((address, high), (beside(address, -1), low)):
            if (whole, 2) in self.memory:
                return part(self.memory[whole, 2])
        return None

    def loaded(self, address, bits):
        """What a load of 'address' gives: what is known to be there, or a value of its own"""
        if (address, bits // 8) in self.memory:
            return self.memory[address, bits // 8]
        if bits == 8:
            if self.byte_at(address) is not None:
                return self.byte_at(address)
        else:
            above, below = self.byte_at(address), self.byte_at(beside(address, 1))
            if above is not None:    # (its high byte was read before: "LDB #$0F,X; SEX" and then "ADDD #$0F,X")
                return pair(above, below if below is not None else self.loaded(beside(address, 1), 8))
        self.count += 1
        value = self.memory[address, bits // 8] = ("load", address, bits, self.count)
        return value

    def stored(self, address, bits, value):
        kept = {}
        for (place, count), held in self.memory.items():
            if not meet(place, count, address, bits // 8, self.places):
                kept[place, count] = held
            elif count == 2:    # (the byte of a word it leaves)
                for one, part in ((place, high(held)), (beside(place, 1), low(held))):
                    if not meet(one, 1, address, bits // 8, self.places):
                        kept.setdefault((one, 1), part)
        self.memory = kept
        self.memory[address, bits // 8] = value

    def copy(self):
        other = State(self.places)
        other.flags = dict(self.flags)
        other.memory, other.registers = dict(self.memory), dict(self.registers)
        other.temps, other.holders, other.count = dict(self.temps), dict(self.holders), self.count
        return other

    def step(self, statement):
        if isinstance(statement, ir.SetTemp):
            node = statement.value
            if isinstance(node, ir.Load):
                place = self.value(node.address)
                value = self.unknown() if does_something(place) else self.loaded(place, node.bits)
            elif statement.temp.name.endswith(WIDE):
                value = ("wide", statement.temp.name)
            else:
                value = self.value(node)
            self.temps[statement.temp.name] = value
            self.holders.setdefault(value, statement.temp)
        elif isinstance(statement, ir.SetReg):
            self.registers[statement.index] = self.value(statement.value)
        elif isinstance(statement, ir.SetFlag):
            self.flags[statement.name] = self.value(statement.value)
        elif isinstance(statement, ir.Store):
            self.stored(self.value(statement.address), statement.bits, self.value(statement.value))
        elif isinstance(statement, ir.SetStack):
            self.stored(slot(statement.offset), statement.bits, self.value(statement.value))
        elif isinstance(statement, (ir.Call, ir.Effect)):
            self.registers, self.memory = {}, {}
            self.count += 1
            self.flags = {name: ("after", self.count, name) for name in ("h", "s", "z", "ov", "cy")}
            for index in range(64):
                self.registers[index] = ("after", self.count, index)


def apart(value):
    """(what an address starts from, None for a constant one; how far from it)"""
    if value[0] == "c":
        return None, value[1]
    return (value[1], value[2]) if value[0] == "at" else (value, 0)


def beside(address, count):
    """The address 'count' bytes on"""
    base, offset = apart(address)
    offset = (offset + count) & 0xFFFF
    return ("c", offset) if base is None else base if offset == 0 else ("at", base, offset)


def slot(offset):
    """The address of a stack slot, which is no place of the memory"""
    return "at", ("stack",), offset & 0xFFFF


class Places:
    """What is known of where a pointer points: the stack's register (what is pushed is no variable, as everywhere in
    the decompiler), {register at the function's entry: (first, last) address of the records it points at one of} and
    {(register at the entry, offset): (first, last)} what the pointer kept at that offset of its record points at"""

    def __init__(self, stack=None, records=None, held=None):
        self.stack, self.records, self.held = stack, records or {}, held or {}

    def span(self, value, count):
        """(first, last) of the 'count' bytes at an address, or None"""
        base, offset = apart(value)
        if base is None:
            return offset, offset + count - 1
        offset = offset - 0x10000 if offset & 0x8000 else offset
        if base[0] == "in" and base[1] in self.records:
            first, last = self.records[base[1]]
            return first + offset, last + offset + count - 1
        if base[0] == "load" and base[2] == 16:
            record, place = apart(base[1])
            if record is not None and record[0] == "in" and (record[1], place) in self.held:
                first, last = self.held[record[1], place]
                return first + offset, last + offset + count - 1
        # (a table and a signed byte: LEAX A,X)
        if base[:3] == ("op", "add", 16) and base[3][0] == "c" and base[4][0] == "pair" \
                and base[4][1] == ("sign", base[4][2]):
            return base[3][1] - 0x80 + offset, base[3][1] + 0x7F + offset + count - 1
        return None

    def stacked(self, value):
        base = apart(value)[0]
        return base is not None and (base == ("stack",) or base[:2] == ("in", self.stack)
                                     or base[0] == "after" and base[2] == self.stack)

    def apart(self, first, first_bytes, second, second_bytes):
        if self.stacked(first) != self.stacked(second):
            return True
        one, other = self.span(first, first_bytes), self.span(second, second_bytes)
        return one is not None and other is not None and (one[1] < other[0] or other[1] < one[0])


def meet(first, first_bytes, second, second_bytes, places):
    """Can the bytes at two addresses be the same ones?"""
    (base, offset), (other, place) = apart(first), apart(second)
    if base != other:
        return not places.apart(first, first_bytes, second, second_bytes)
    return (place - offset) & 0xFFFF < first_bytes or (offset - place) & 0xFFFF < second_bytes


# ---- the sums ----

class Sum:
    """A 16-bit sum of a block and the byte above it"""

    def __init__(self, block, values, places):
        self.block, self.values, self.places = block, values, places

    def writes_between(self, first, last, address, size):
        """Does a statement of first..last write (or call something that may) the 'size' bytes at 'address'?"""
        for position in range(first, last):
            statement = self.block.statements[position]
            if isinstance(statement, (ir.Call, ir.Effect)):
                return True
            if isinstance(statement, ir.Store) \
                    and meet(address, size, self.values[position][0], statement.bits // 8, self.places):
                return True
        return False


def matched_step(value, name):
    """The two bytes of "x + y + carry" (or x - y - carry), or None"""
    if not (isinstance(value, ir.Op) and value.name == name and value.bits == 8):
        return None
    inner, carry = value.args
    if carry != ir.zext(ir.Flag("cy"), 8) or not (isinstance(inner, ir.Op) and inner.name == name):
        return None
    return inner.args


class Folder:
    """The sums of one block"""

    def __init__(self, block, word_at, places):
        self.block = block
        self.places = places
        self.word_at = word_at
        self.done, self.left = [], []
        self.wides = {}         # {temporary of a whole sum: its parts_of()}
        self.begin = State(places)

    def follow(self):
        """The state before each statement, and the values of the memory statements: the address, what is stored"""
        state = self.begin.copy()
        self.states, self.values, self.loaded = [], [], {}
        for position, statement in enumerate(self.block.statements):
            self.states.append(state.copy())
            if isinstance(statement, ir.Store):
                self.values.append((state.value(statement.address), state.value(statement.value)))
            elif isinstance(statement, ir.SetTemp) and isinstance(statement.value, ir.Load):
                self.values.append((state.value(statement.value.address), None))
            else:
                self.values.append((None, None))
            state.step(statement)
            if isinstance(statement, ir.SetTemp) and isinstance(statement.value, ir.Load):
                self.loaded.setdefault(state.temps[statement.temp.name], position)
        self.final = state

    def run(self):
        start = 0
        while True:
            self.follow()
            found = self.next_sum(start)
            if found is None:
                return
            first, last = found
            why = self.fold(first, last)
            origin = getattr(self.block.statements[first], "origin", 0)
            (self.left if why else self.done).append((origin, why))
            start = first + 1 if why else self.block.statements.index(self.wide) + 1

    def gather(self):
        """What the original puts together again, or reads back from memory, of a whole sum: a part of it"""
        self.follow()
        told = {}
        for name, (word, above, top) in self.wides.items():
            told.update({(word, 16): (name, 0), (above, 16): (name, 8), (word[2], 8): (name, 0), (word[1], 8): (name, 8),
                         (top, 8): (name, 16)})
        for position, statement in enumerate(self.block.statements):
            if not isinstance(statement, (ir.SetTemp, ir.SetReg)):
                continue
            state = self.states[position + 1] if position + 1 < len(self.states) else self.final
            if isinstance(statement, ir.SetTemp):
                # (a register read whole is the variable the register is)
                if statement.temp.name.endswith(WIDE) or isinstance(statement.value, ir.Reg):
                    continue
                key = state.temps[statement.temp.name], statement.temp.bits
            else:
                key = state.registers[statement.index], statement.value.bits
            if key in told:
                name, place = told[key]
                whole = ir.Temp(name, 32)
                statement.value = ir.trunc(ir.op("shr", (whole, ir.Const(place, 8)), 32) if place else whole, key[1])

    def next_sum(self, start):
        statements = self.block.statements
        for position in range(start, len(statements)):
            statement = statements[position]
            if not (isinstance(statement, ir.SetFlag) and statement.name == "cy"
                    and isinstance(statement.value, ir.Op) and statement.value.name in ("carry_add", "carry_sub")
                    and statement.value.args[0].bits == 16 and statement.value.args[2] == ir.Const(0, 1)):
                continue
            name = statement.value.name[6:]
            for later in range(position + 1, len(statements)):
                other = statements[later]
                if isinstance(other, ir.SetTemp) and matched_step(other.value, name) is not None:
                    return position, later
                if isinstance(other, ir.SetFlag) and other.name == "cy" or isinstance(other, (ir.Call, ir.Effect)):
                    break
        return None

    # ---- the decimal sums ----

    def decimals(self):
        """Every "sum of two bytes, corrected" of the block as bcd_add8, and the pairs of them as bcd_add16"""
        self.follow()
        statements, singles = self.block.statements, []
        for position, statement in enumerate(statements):
            if not (isinstance(statement, ir.SetTemp) and isinstance(statement.value, ir.Op)
                    and statement.value.name == "helper:daa"):
                continue
            state = self.states[position]
            found = self.byte_sum(position, state.value(statement.value.args[0]))
            origin = getattr(statement, "origin", 0)
            if found is None:
                self.left.append((origin, "what it corrects is no sum of this block"))
                continue
            start, first, second, carry = found
            singles.append((start, position, first, second, carry))
            self.done.append((origin, "decimal"))
        for start, position, first, second, carry in reversed(singles):
            args = (first, second, carry)
            added = []
            if not isinstance(carry, ir.Const):    # (the carry as it was before the sum)
                kept = ir.Temp(f"t{getattr(statements[start], 'origin', 0):06X}_99_carry_in", 1)
                added = [ir.SetTemp(kept, carry)]
                added[0].origin = getattr(statements[start], "origin", None)
                args = (first, second, kept)
            carried = statements[position + 1]
            statements[position].value = ir.op("helper:bcd_add8", args, 8)
            carried.value = ir.op("helper:bcd_add8_carry", args, 1)
            statements[start:start] = added
        if singles:
            self.decimal_words()

    def byte_sum(self, position, corrected):
        """The sum a DAA corrects: (where it is, its two bytes, the carry that came in); None if it is none"""
        statements = self.block.statements
        following = statements[position + 1] if position + 1 < len(statements) else None
        if not (isinstance(following, ir.SetTemp) and isinstance(following.value, ir.Op)
                and following.value.name == "helper:daa_cy" and following.value.args == statements[position].value.args):
            return None
        flags = {}
        for back in range(position - 1, -1, -1):
            other = statements[back]
            if isinstance(other, (ir.Call, ir.Effect)):
                return None
            if isinstance(other, ir.SetFlag) and other.name in ("h", "cy"):
                flags.setdefault(other.name, back)
            if len(flags) == 2:
                break
        if len(flags) < 2:
            return None
        half, whole = statements[flags["h"]], statements[flags["cy"]]
        if not (isinstance(whole.value, ir.Op) and whole.value.name == "carry_add" and whole.value.args[0].bits == 8
                and getattr(half, "origin", None) == getattr(whole, "origin", None)):
            return None
        first, second, carry = whole.value.args
        total = ir.op("add", (first, second), 8)
        if carry != ir.Const(0, 1):
            total = ir.op("add", (total, ir.zext(carry, 8)), 8)
        for start in range(flags["h"], -1, -1):
            other = statements[start]
            if isinstance(other, ir.SetTemp) and other.value == total:
                wanted = ir.trunc(ir.op("shr", (ir.op("xor", (ir.op("xor", (first, second), 8), other.temp), 8),
                                                ir.Const(4, 8)), 8), 1)
                if half.value == wanted and self.states[start + 1].temps[other.temp.name] == corrected:
                    return start, first, second, carry
                return None
        return None

    def decimal_words(self):
        """bcd_add8 of two low bytes and, with its carry, of the two bytes above them: bcd_add16 of the words"""
        self.follow()
        statements = self.block.statements
        adds = [position for position, statement in enumerate(statements) if isinstance(statement, ir.SetTemp)
                and isinstance(statement.value, ir.Op) and statement.value.name == "helper:bcd_add8"]
        for first, last in zip(adds, adds[1:]):
            state, late = self.states[first], self.states[last]
            low_args = [state.value(arg) for arg in statements[first].value.args]
            high_args = [late.value(arg) for arg in statements[last].value.args]
            carried = self.states[first + 2].temps[statements[first + 1].temp.name]
            if low_args[2] != ("c", 0) or high_args[2] != carried:
                continue
            self.sum = Sum(self.block, self.values, self.places)
            self.prefix = f"t{getattr(statements[first], 'origin', 0):06X}_9"
            before, words, tops = [], [], []
            for below, above in zip(low_args[:2], high_args[:2]):
                if below[0] == "load" and above[0] == "load" and beside(above[1], 1) == below[1] \
                        and above in self.loaded and below in self.loaded \
                        and not self.sum.writes_between(self.loaded[below], first, below[1], 1) \
                        and not self.sum.writes_between(min(first, self.loaded[above]),
                                                        max(first, self.loaded[above]), above[1], 1):
                    words.append(self.load(above[1], 16, state, before))
                    tops.append(self.loaded[above])
            if len(words) != 2 or None in words:
                self.left.append((getattr(statements[last], "origin", 0), "its two words are not known"))
                continue
            for position, word in zip(tops, words):
                if position < first:    # (read before the sum: the word is not there yet)
                    continue
                statements[position].value = ir.trunc(ir.op("shr", (word, ir.Const(8, 8)), 16), 8)
            whole = ir.Temp(f"{self.prefix}0{WIDE}", 16)
            low_temp, high_temp = statements[first].temp, statements[last].temp
            low_value, high_value = self.final.temps[low_temp.name], self.final.temps[high_temp.name]
            statements[last].value = ir.trunc(ir.op("shr", (whole, ir.Const(8, 8)), 16), 8)
            statements[first].value = ir.trunc(whole, 8)
            self.join_bytes(first, last, low_value, high_value, whole)
            added = before + [ir.SetTemp(whole, ir.op("helper:bcd_add16", tuple(words), 16))]
            for statement in added:
                statement.origin = getattr(statements[first], "origin", None)
            statements[first:first] = added
            return

    def join_bytes(self, first, last, low_value, high_value, whole):
        """The two bytes stored one beside the other: the word"""
        statements = self.block.statements
        for early in range(first, last):
            statement = statements[early]
            if not (isinstance(statement, ir.Store) and statement.bits == 8 and self.values[early][1] == low_value):
                continue
            target = beside(self.values[early][0], -1)
            for late in range(last, len(statements)):
                if self.values[late] == (target, high_value) and not self.touched(early + 1, late, target):
                    place = self.express(target, self.states[early], [])
                    if place is not None:
                        word = ir.Store(place, whole, 16)
                        word.origin = getattr(statement, "origin", None)
                        statements[early] = word
                        del statements[late]
                    return

    def touched(self, first, last, address):
        """Does a statement of first..last read or write the byte at 'address', or call something?"""
        for position in range(first, last):
            statement = self.block.statements[position]
            if isinstance(statement, (ir.Call, ir.Effect)):
                return True
            reading = isinstance(statement, ir.SetTemp) and isinstance(statement.value, ir.Load)
            if self.values[position][0] is not None and (reading or isinstance(statement, ir.Store)) \
                    and meet(address, 1, self.values[position][0],
                             (statement.value.bits if reading else statement.bits) // 8, self.places):
                return True
        return False

    # ---- a value where the sum stands ----

    def express(self, value, state, before):
        """The IR of a 'value' at a place where 'state' holds, the loads it needs added to 'before'; None if some of
        it is not there"""
        if value[0] == "c":
            return ir.Const(value[1], 16)
        if value in state.holders:
            return state.holders[value]
        for index, held in state.registers.items():
            if held == value:
                return ir.Reg(index, 16)
        if value[0] == "in" and value[1] not in state.registers:
            return ir.Reg(value[1], value[2])
        if value[0] == "at":
            base = self.express(value[1], state, before)
            return None if base is None else ir.op("add", (base, ir.Const(value[2], 16)), 16)
        if value[0] in ("hi", "lo"):
            whole = self.express(value[1], state, before)
            if whole is None or whole.bits != 16:
                return None
            return ir.trunc(ir.op("shr", (whole, ir.Const(8, 8)), 16) if value[0] == "hi" else whole, 8)
        return None

    def load(self, address, bits, state, before):
        """A new load of 'address' at the sum, in a temporary"""
        place = self.express(address, state, before)
        if place is None:
            return None
        node = ir.Load(place, bits)
        if does_something(address):
            return None
        temp = ir.Temp(f"{self.prefix}{len(before) + 1}_part", bits)
        before.append(ir.SetTemp(temp, node))
        return temp

    def term(self, word, byte, state, before, first, last):
        """The 32-bit value byte:word is (values), as IR at the sum; None where it cannot be said there"""
        if byte[0] == "c" and word[0] == "c":
            whole = byte[1] << 16 | word[1]
            return ir.Const(whole - (0x1000000 if byte[1] & 0x80 else 0), 32)
        for held, (low_word, _, top_byte) in self.wides.items():    # (the two parts of a sum joined before)
            if (low_word, top_byte) == (word, byte):
                return ir.Temp(held, 32)
        low_part = self.express(word, state, before)
        if low_part is None or low_part.bits != 16:
            return None
        if byte == ZERO:
            return ir.zext(low_part, 32)
        if byte == sign(high(word)):
            return ir.sext(low_part, 32)
        if word[0] == "load" and byte[0] == "load" and word in self.loaded and byte in self.loaded:
            base, offset = apart(word[1])
            other, place = apart(byte[1])
            if base == other and (offset - place) & 0xFFFF == 1 \
                    and not self.sum.writes_between(self.loaded[word], first, word[1], 2) \
                    and not self.sum.writes_between(min(first, self.loaded[byte]), max(first, self.loaded[byte]),
                                                    byte[1], 1):
                top = self.load(byte[1], 16, state, before)
                fraction = self.load(beside(byte[1], 2), 8, state, before) if top is not None else None
                if fraction is not None:
                    self.tops.append((self.loaded[byte], top))
                    return ir.op("or", (ir.op("shl", (ir.zext(top, 32), ir.Const(8, 8)), 32), ir.zext(fraction, 32)),
                                 32)
        above = self.express(byte, state, before)
        if above is None and byte[0] == "load" and byte in self.loaded \
                and not self.sum.writes_between(first, self.loaded[byte], byte[1], 1):
            above = self.load(byte[1], 8, state, before)
        if above is None or above.bits != 8:
            return None if above is None or not isinstance(above, ir.Const) \
                else ir.op("or", (ir.Const(above.value << 16, 32), ir.zext(low_part, 32)), 32)
        return ir.op("or", (ir.op("shl", (ir.zext(above, 32), ir.Const(16, 8)), 32), ir.zext(low_part, 32)), 32)

    def fold(self, first, last):
        """Puts the whole sum at 'first' for it and the byte at 'last'; says why not"""
        statements = self.block.statements
        origin = getattr(statements[first], "origin", None)
        state = self.states[first]
        self.sum = Sum(self.block, self.values, self.places)
        carry = statements[first].value
        name = carry.name[6:]
        words = [state.value(arg) for arg in carry.args[:2]]
        late = self.states[last]
        step = [late.value(arg) for arg in matched_step(statements[last].value, name)]
        result = next((position for position in range(first - 1, -1, -1)
                       if isinstance(statements[position], ir.SetTemp)
                       and statements[position].value == ir.op(name, carry.args[:2], 16)), None)
        if result is None:
            return "the 16-bit result is not there"
        self.prefix = f"t{origin:06X}_9"
        orders = [(0, 1), (1, 0)] if name == "add" else [(0, 1)]
        # (which byte goes above which word: the one beside it in memory, or its sign)
        best = None
        for order in orders:
            self.tops = []
            before = []
            terms = [self.term(words[side], step[order[side]], state, before, first, last) for side in (0, 1)]
            if None in terms:
                continue
            told = sum(1 for term in terms if isinstance(term, ir.Const) or term.name in ("sext", "zext")) \
                + 2 * len(self.tops)
            if best is None or told > best[0]:
                best = (told, terms, before, list(self.tops), order)
        if best is None:
            return "a part of it is not known where the 16-bit sum stands"
        _, terms, before, tops, _ = best
        if name == "add" and isinstance(terms[0], ir.Const):
            terms.reverse()
        if name == "add" and isinstance(terms[1], ir.Const) and terms[1].value & 0x80000000:
            name, terms[1] = "sub", ir.Const(-terms[1].value, 32)
        wide = ir.Temp(f"{self.prefix}0{WIDE}", 32)
        self.wide = ir.SetTemp(wide, ir.op(name, tuple(terms), 32))
        self.wides[wide.name] = parts_of(wide.name)
        whole = state.value(ir.Temp(statements[result].temp.name, 16))
        byte_temp = statements[last].temp
        # (the parts of it)
        statements[last].value = ir.trunc(ir.op("shr", (wide, ir.Const(16, 8)), 32), 8)
        for position, top in tops:
            if position < result:    # (read before the sum: the word is not there yet)
                continue
            statements[position].value = ir.trunc(ir.op("shr", (top, ir.Const(8, 8)), 16), 8)
        low_statement = statements[result]
        low_statement.value = ir.trunc(wide, 16)
        self.join_stores(first, last, whole, byte_temp, wide)
        added = before + [self.wide]
        for statement in added:
            statement.origin = origin
        place = statements.index(low_statement)
        statements[place:place] = added
        return None

    def join_stores(self, first, last, whole, byte_temp, wide):
        """The low 16 bits and the high byte stored one beside the other: a word and the byte after it"""
        statements = self.block.statements
        end = len(statements)
        byte_value = self.final.temps[byte_temp.name]
        removed = []
        for early in range(first, last):
            statement = statements[early]
            if not (isinstance(statement, ir.Store) and statement.bits == 16 and self.values[early][1] == whole):
                continue
            target = beside(self.values[early][0], -1)
            for late in range(early + 1, end):
                other = statements[late]
                if isinstance(other, (ir.Call, ir.Effect)):
                    break
                if isinstance(other, ir.Store) and other.bits == 8 and late > last \
                        and self.values[late] == (target, byte_value):
                    if not self.word_at(target):
                        break
                    before = []
                    place = self.express(target, self.states[early], before)
                    after = self.express(beside(target, 2), self.states[early], before)
                    if place is None or after is None:
                        break
                    word = ir.Store(place, ir.trunc(ir.op("shr", (wide, ir.Const(8, 8)), 32), 16), 16)
                    byte = ir.Store(after, ir.trunc(wide, 8), 8)
                    word.origin = byte.origin = getattr(statement, "origin", None)
                    removed.append((early, late, word, byte))
                    break
                # (a byte of the two places that something reads or writes on the way keeps the stores where they are)
                address = self.values[late][0]
                reading = isinstance(other, ir.SetTemp) and isinstance(other.value, ir.Load)
                if address is not None and (reading or isinstance(other, ir.Store)) \
                        and meet(target, 1, address, (other.value.bits if reading else other.bits) // 8, self.places):
                    break
        for early, late, word, byte in removed:
            statements[early] = [word, byte]
            statements[late] = []
        statements[:] = [one for entry in statements for one in (entry if isinstance(entry, list) else [entry])]


def fold(function, word_at=lambda address: True, stack=None, records=None, held=None):
    """The sums of 'function' in one step, in place: ([origins done], [(origin, why not)]). 'word_at' tells whether the
    game keeps a word at a constant address (its variables), given as the values above say addresses; 'stack' is the
    stack pointer's register, and 'records' {register: (first, last)} what the function's parameters point at one of; 'held' {(register, offset): (first,
    last)} the same of the pointers their records hold"""
    done, left = [], []
    written, calls = set(), False
    before = {}
    for label, block in function.blocks.items():
        for following in block.successors():
            before.setdefault(following, set()).add(label)
        for statement in block.statements:
            calls = calls or isinstance(statement, (ir.Call, ir.Effect))
            if isinstance(statement, ir.SetReg):
                written.add(statement.index)
    folders = {}
    for label in structure.reverse_postorder(function.blocks, function.entry):
        block = function.blocks[label]
        ways = before.get(label, set())
        # (a block only one other leads to goes on with what that one left)
        previous = folders.get(next(iter(ways))) if len(ways) == 1 and label != function.entry else None
        if previous is None:
            # (a parameter is still in its register where a block starts if nothing in the function writes it)
            places = Places(stack, {index: span for index, span in (records or {}).items()
                                    if label == function.entry or not calls and index not in written},
                            {(index, offset): span for (index, offset), span in (held or {}).items()
                             if label == function.entry or not calls and index not in written})
        else:
            places = previous.places
        folder = folders[label] = Folder(block, word_at, places)
        if previous is not None:
            folder.begin = previous.final.copy()
            folder.begin.temps, folder.begin.holders = {}, {}
        folder.decimals()
        folder.run()
        folder.gather()
        done += [origin for origin, _ in folder.done]
        left += folder.left
    return done, left
