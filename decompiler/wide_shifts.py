# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        wide_shifts.py
Description: what an 8-bit CPU does to a register pair a byte at a time, the carry between the two, as one step of the
             pair: a shift, a sum; and a byte turned through the carry several places, as one
Version:     0.1.0
Created:     30-12-2026
Modified:    30-12-2026
Author:      Sebastian Toyos

    ASRA; RORB              D = (signed) D >> 1
    LSRA; RORB              D = D >> 1
    ASLB; ROLA              D = D << 1
    ADDB m; ADCA #n         D = D + ((n << 8) | m), and SUBB; SBCA the same way
    ASLB; ROLA; ASLB; ROLA  D = D << 2
    RORA; RORA; RORA        A = (A >> 3) | (A << 6) | (carry << 5), and to the left

It works on the lifted code of a block, before the data flow, as wide_sums.py does, on the instructions (the statements
of one 'origin') whose form it knows. The whole value is kept where the first byte's step stands; at the last step the
register, its result and the carry it leaves are said by the whole value. What the first step left (half a shift) nobody
reads any more, and the cleanup takes it out with the carry. If something between the two writes the pair or the carry,
or calls, they stay as they are.
"""
from v60 import ir

ZERO = ir.Const(0, 1)


def byte_of(pair, high):
    whole = ir.Reg(pair, 16)
    return ir.trunc(ir.op("shr", (whole, ir.Const(8, 8)), 16), 8) if high else ir.trunc(whole, 8)


def carry_at(bits):
    return ir.zext(ir.Flag("cy", 1), bits)


class Step:
    """One instruction on a byte of the pair: its kind (asr lsr asl ror rol add adc sub sbc), whether the byte is the
    high one, and where its statements are: what it was (position), the result, the carry and the register"""
    __slots__ = ("kind", "high", "start", "result", "carry", "register", "operand", "origin")


def written(statement, pair):
    """(high, the byte) of a write of one byte of the pair, or None"""
    if not isinstance(statement, ir.SetReg) or statement.index != pair:
        return None
    value = statement.value
    if not (isinstance(value, ir.Op) and value.name == "or" and isinstance(value.args[0], ir.Op)
            and value.args[0].name == "and" and value.args[0].args[0] == ir.Reg(pair, 16)
            and isinstance(value.args[0].args[1], ir.Const)):
        return None
    kept, byte = value.args[0].args[1].value, value.args[1]
    if kept == 0xFF and isinstance(byte, ir.Op) and byte.name == "shl" and byte.args[1] == ir.Const(8, 8):
        byte, high = byte.args[0], True
    elif kept == 0xFF00:
        high = False
    else:
        return None
    if isinstance(byte, ir.Op) and byte.name == "zext" and byte.args[0].bits == 8:
        return high, byte.args[0]
    return None


def kind_of(value, was, found):
    """What the byte 'value' is of the one the register had, 'was': (kind, its other operand), or None"""
    if not isinstance(value, ir.Op):
        return None
    args = value.args
    one = ir.Const(1, 8)
    if value.name in ("sar", "shr", "shl") and args == (was, one):
        return {"sar": "asr", "shr": "lsr", "shl": "asl"}[value.name], None
    if value == ir.op("or", (ir.op("shr", (was, one), 8), ir.op("shl", (carry_at(8), ir.Const(7, 8)), 8)), 8):
        return "ror", None
    if value == ir.op("or", (ir.op("shl", (was, one), 8), carry_at(8)), 8):
        return "rol", None
    if value.name in ("add", "sub"):
        if args[0] == was:
            return value.name, args[1]
        if args[1] == carry_at(8) and isinstance(args[0], ir.Op) and args[0].name == value.name \
                and args[0].args[0] == was:
            return {"add": "adc", "sub": "sbc"}[value.name], args[0].args[1]
    return None


def steps_of(block, pair):
    """The Steps of the block, in order"""
    found = []
    statements = block.statements
    first = 0
    while first < len(statements):
        origin = getattr(statements[first], "origin", None)
        end = first + 1
        while end < len(statements) and getattr(statements[end], "origin", None) == origin:
            end += 1
        step = one_step(statements, first, end, pair) if origin is not None else None
        if step is not None:
            step.origin = origin
            found.append(step)
        first = end
    return found


def one_step(statements, first, end, pair):
    registers = [position for position in range(first, end) if isinstance(statements[position], ir.SetReg)
                 and statements[position].index == pair]    # (LDB ,X+ steps X too)
    carries = [position for position in range(first, end) if isinstance(statements[position], ir.SetFlag)
               and statements[position].name == "cy"]
    if len(registers) != 1 or len(carries) != 1 or any(isinstance(statement, (ir.Call, ir.Effect, ir.Store))
                                                       for statement in statements[first:end]):
        return None
    byte = written(statements[registers[0]], pair)
    if byte is None:
        return None
    temps = {statement.temp.name: (position, statement) for position, statement in enumerate(statements[first:end], first)
             if isinstance(statement, ir.SetTemp)}
    high, value = byte
    wide = None
    if isinstance(value, ir.Op) and value.name == "trunc" and isinstance(value.args[0], ir.Temp):
        value, wide = value.args[0], value.args[0].bits    # (ROL's, whose temporary has the bit it puts out too)
    if not isinstance(value, ir.Temp) or value.name not in temps:
        return None
    result, statement = temps[value.name]
    was = next((found.temp for _, found in temps.values() if found.value == byte_of(pair, high)), None)
    if was is None:
        return None
    if wide is not None:
        turned = ir.op("or", (ir.op("shl", (ir.zext(was, wide), ir.Const(1, wide)), wide), carry_at(wide)), wide)
        kind = ("rol", None) if statement.value == turned else None
    else:
        kind = kind_of(statement.value, was, temps)
    if kind is None:
        return None
    if kind[1] is not None and not isinstance(kind[1], (ir.Temp, ir.Const)):
        return None    # (what is added has to be there still where the whole sum is worked out)
    step = Step()
    step.kind, step.operand = kind
    step.high, step.start, step.result, step.carry, step.register = high, first, result, carries[0], registers[0]
    return step


def quiet(statements, first, end, pair):
    """True if nothing from 'first' to 'end' writes the pair or the carry, or calls"""
    return not any(isinstance(statement, (ir.Call, ir.Effect)) or isinstance(statement, ir.SetReg)
                   and statement.index == pair or isinstance(statement, ir.SetFlag) and statement.name == "cy"
                   for statement in statements[first:end])


PAIRS = {("asr", True, "ror"): "sar", ("lsr", True, "ror"): "shr", ("asl", False, "rol"): "shl",
         ("add", False, "adc"): "add", ("sub", False, "sbc"): "sub"}


def carry_before(statements, position):
    """The carry an instruction finds: a constant where the block sets it to one, else the flag"""
    for statement in reversed(statements[:position]):
        if isinstance(statement, (ir.Call, ir.Effect)):
            break
        if isinstance(statement, ir.SetFlag) and statement.name == "cy":
            return statement.value if isinstance(statement.value, ir.Const) else ir.Flag("cy", 1)
    return ir.Flag("cy", 1)


def put(statements, position, added, origin):
    for statement in added:
        statement.origin = origin
    statements[position:position] = added


def says(statements, step, whole, carry):
    """The last step's result, register and carry by the whole value's temporary"""
    result = statements[step.result]
    byte = ir.trunc(ir.op("shr", (whole, ir.Const(8, 8)), 16), 8) if step.high else ir.trunc(whole, 8)
    result.value = byte if result.temp.bits == 8 else ir.zext(byte, result.temp.bits)
    statements[step.register].value = whole
    statements[step.carry].value = carry


def join_two(statements, first, last, pair):
    """The two steps of a pair as one"""
    name = PAIRS[first.kind, first.high, last.kind]
    prefix = f"t{first.origin:06X}_9"
    before, after = ir.Temp(f"{prefix}1_whole", 16), ir.Temp(f"{prefix}2_whole", 16)
    if name in ("add", "sub"):
        # (the high byte's operand is read where the last step stands: the sum is worked out there)
        other = ir.op("or", (ir.op("shl", (ir.zext(last.operand, 16), ir.Const(8, 8)), 16),
                             ir.zext(first.operand, 16)), 16)
        value = ir.op(name, (before, other), 16)
        carry = ir.op(f"carry_{name}", (before, other, ZERO), 1)
    else:
        value = ir.op(name, (before, ir.Const(1, 8)), 16)
        carry = ir.trunc(ir.op("shr", (before, ir.Const(15, 8)), 16), 1) if name == "shl" else ir.trunc(before, 1)
    # (the flags of the last step that look at its operand and result keep doing it; a turn's overflow, which looks at
    # the bit it puts out, is left to the bytes)
    if statements[last.result].temp.bits != 8:
        turned = statements[last.result]
        kept = ir.Temp(turned.temp.name + "_byte", turned.temp.bits)
        extra = ir.SetTemp(kept, turned.value)
        for position in range(last.result + 1, last.register):
            statement = statements[position]
            if isinstance(statement, ir.SetFlag) and statement.name == "ov":
                statement.value = ir.rebuild(statement.value, lambda node: kept if node == turned.temp else None)
        added = [extra, ir.SetTemp(after, value)]
    else:
        added = [ir.SetTemp(after, value)]
    says(statements, last, after, carry)
    put(statements, last.result, added, last.origin)
    kept = ir.SetTemp(before, ir.Reg(pair, 16))
    put(statements, first.start, [kept], first.origin)
    return Joined(name, before, kept, added[-1], statements[last.register + len(added) + 1])


class Joined:
    """A shift or a sum made one: its operation, the temporary with the value it starts from, and the statements that set
    that, the whole result and the register"""
    __slots__ = ("name", "before", "kept", "whole", "register", "count")

    def __init__(self, name, before, kept, whole, register):
        self.name, self.before, self.kept, self.whole, self.register = name, before, kept, whole, register
        self.count = 1


def chain(statements, joined, pair):
    """A shift of what the one before it the same way left is a longer shift of what that one started from"""
    places = {id(statement): place for place, statement in enumerate(statements)}
    joined = sorted((one for one in joined if one.name in ("shl", "shr", "sar")), key=lambda one: places[id(one.kept)])
    for one, other in zip(joined, joined[1:]):
        if one.name == other.name and one.count + other.count < 16 \
                and not any(isinstance(statement, (ir.Call, ir.Effect)) or isinstance(statement, ir.SetReg)
                            and statement.index == pair
                            for statement in statements[places[id(one.register)] + 1:places[id(other.kept)]]):
            other.count += one.count
            other.before = one.before
            other.whole.value = ir.op(other.name, (other.before, ir.Const(other.count, 8)), 16)


def join_turns(statements, steps, pair):
    """A byte turned through the carry several places, as one"""
    first, last, count = steps[0], steps[-1], len(steps)
    prefix = f"t{first.origin:06X}_9"
    was, turned = ir.Temp(f"{prefix}1_byte", 8), ir.Temp(f"{prefix}2_turned", 8)
    kept = carry_before(statements, first.start)
    away, back = ("shr", "shl") if first.kind == "ror" else ("shl", "shr")
    parts = [ir.op(away, (was, ir.Const(count, 8)), 8)]
    if count > 1:
        parts.append(ir.op(back, (was, ir.Const(9 - count, 8)), 8))
    added = [ir.SetTemp(was, byte_of(pair, first.high))]
    if kept != ZERO:
        carried = ir.Temp(f"{prefix}3_carried", 1)
        added.append(ir.SetTemp(carried, kept))
        place = 8 - count if first.kind == "ror" else count - 1
        parts.append(ir.op("shl", (ir.zext(carried, 8), ir.Const(place, 8)), 8))
    value = parts[0]
    for part in parts[1:]:
        value = ir.op("or", (value, part), 8)
    out = count - 1 if first.kind == "ror" else 8 - count
    result = statements[last.result]
    statements[last.carry].value = ir.trunc(ir.op("shr", (was, ir.Const(out, 8)), 8), 1)
    result.value = turned
    put(statements, last.result, [ir.SetTemp(turned, value)], last.origin)
    put(statements, first.start, added, first.origin)


def join(block, pair):
    """The steps of 'block' on the bytes of the register 'pair' (16 bits) that go together, as one: their origins"""
    done, joined = [], []
    statements = block.statements
    again = True
    while again:
        again = False
        steps = steps_of(block, pair)
        for place, first in enumerate(steps[:-1]):
            last = steps[place + 1]
            if first.origin in done:
                continue
            if not quiet(statements, first.register + 1, last.start, pair):
                continue
            if (first.kind, first.high, last.kind) in PAIRS and last.high != first.high:
                joined.append(join_two(statements, first, last, pair))
                done.append(first.origin)
                again = True
                break
            if first.kind in ("ror", "rol") and statements[first.result].temp.bits == 8:
                turns = [first]
                for other in steps[place + 1:]:
                    if (other.kind, other.high) != (first.kind, first.high) \
                            or not quiet(statements, turns[-1].register + 1, other.start, pair):
                        break
                    turns.append(other)
                if 1 < len(turns) < 8:
                    join_turns(statements, turns, pair)
                    done += [turn.origin for turn in turns]
                    again = True
                    break
    chain(statements, joined, pair)
    return done
