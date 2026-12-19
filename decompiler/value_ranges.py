"""
Name:        value_ranges.py
Description: the range of values each register can hold before each statement of a function, narrowed on the edges
             of its branches by what they compare (memory.VALUE_RANGE_FOLDS, field_values.py's fold)
Version:     0.1.0
Created:     18-12-2026
Modified:    18-12-2026
Author:      Sebastian Toyos

knownbits.py says which bits of a value are known zero; a branch on a comparison says more than bits can hold: after
"if ((int8_t)slide > 0) slide = 0u - slide;" the byte is between -0x80 and 0 on both ways out, which bits cannot say
(0 has none, -1 all). OutRunners' player_car_animate then adds the byte's negation (0 to 0x80) to a model times 16
(0 to 0x70) in an add.b: the byte's sum cannot carry, and the partial write is the plain sum.

A range is an interval (low, high) of whole numbers, high - low below 2^bits, that stands for those numbers taken
modulo 2^bits: (-0x80, 0) for a byte is 80-FF and 00, read signed. unsigned() and signed() give the same set as
numbers of each reading when it does not wrap there. A state holds, for a register, the range of its whole 32 bits
and the ranges narrowed for its low byte and halfword by the comparisons ((index, bits) -> range); what it does not
hold is unknown. Statements are followed as knownbits.KnownBits follows them (a call forgets what it hands back and
the context registers; a move forgets R27 and R28), divux with a divisor known to be 1 or more gives the quotient's
and the remainder's ranges. At each Branch the comparison narrows its operands on each edge (eq, ne, lt, le, ult,
ule; a register, its low part (trunc, fits) or a zext / sext of one); an edge whose ranges cannot hold is not taken.
Where edges meet the ranges join (the smallest interval holding both); a block that keeps changing (VISITS) forgets
what still changes, so every function settles.
"""
from v60 import ir

VISITS = 64         # how many times a block's start may change before what still changes there is forgotten
EMPTY = ()          # an interval no value is in: the edge that would need it is not taken
NEGATED = {"eq": ("ne", False), "ne": ("eq", False), "lt": ("le", True), "le": ("lt", True), "ult": ("ule", True),
           "ule": ("ult", True)}    # name -> (the name of its negation, whether the operands swap)
MOVES = ("move_string", "move_bits_down", "move_bits_up", "search_bytes")


def made(low, high, bits):
    """(low, high) if it holds fewer than 2^bits numbers (as a set modulo 2^bits), else None (any value)."""
    return (low, high) if high - low < (1 << bits) else None


def unsigned(interval, bits):
    """The interval as numbers 0 .. 2^bits - 1, or None where it wraps there (or is unknown)."""
    if not interval:
        return None
    low, high = interval
    shift = (low >> bits) << bits
    return (low - shift, high - shift) if high - shift < (1 << bits) else None


def signed(interval, bits):
    """The interval as numbers -2^(bits-1) .. 2^(bits-1) - 1, or None where it wraps there (or is unknown)."""
    if not interval:
        return None
    half = 1 << (bits - 1)
    low, high = interval
    shift = ((low + half) >> bits) << bits
    return (low - shift, high - shift) if high - shift < half else None


def full_unsigned(bits):
    return 0, (1 << bits) - 1


def full_signed(bits):
    return -(1 << (bits - 1)), (1 << (bits - 1)) - 1


def hull(first, second, bits):
    """The smallest interval holding both (in a reading where neither wraps), or None."""
    if not first or not second:
        return None
    for view in (unsigned, signed):
        one, other = view(first, bits), view(second, bits)
        if one is not None and other is not None:
            return made(min(one[0], other[0]), max(one[1], other[1]), bits)
    return None


def meet(first, second, bits):
    """The numbers in both: EMPTY if none; one of them where no reading holds both without wrapping."""
    if first is None:
        return second
    if second is None:
        return first
    for view in (unsigned, signed):
        one, other = view(first, bits), view(second, bits)
        if one is not None and other is not None:
            low, high = max(one[0], other[0]), min(one[1], other[1])
            return (low, high) if low <= high else EMPTY
    return first


def stride_of(node):
    """The power of two every value of an index expression is a multiple of, as its form shows (1 if none)."""
    if isinstance(node, ir.Op) and node.name in ("zext", "fits", "trunc") and len(node.args) == 1:
        return stride_of(node.args[0])
    if isinstance(node, ir.Op) and node.name == "mul" and len(node.args) == 2:
        for first, second in (node.args, node.args[::-1]):
            if isinstance(second, ir.Const) and second.value > 0:
                return (second.value & -second.value) * stride_of(first)
    if isinstance(node, ir.Op) and node.name == "shl" and len(node.args) == 2 and isinstance(node.args[1], ir.Const) \
            and node.args[1].value < 32:
        return (1 << node.args[1].value) * stride_of(node.args[0])
    return 1


class RangeFlow:
    """The ranges before each statement of 'function' (self.before: id(statement) -> state); 'call_results' and
    'context' as knownbits.KnownBits takes them, 'load_range' the range of a load (None: unknown)."""

    def __init__(self, function, call_results, context, load_range=None):
        self.function = function
        self.call_results = call_results
        self.context = set(context)
        self.load_range = load_range or (lambda node: None)
        self.before = {}

    # ---- a register's ranges ----

    @staticmethod
    def get(state, index, bits):
        found = state.get((index, bits))
        if found is not None:
            return found
        for wider in (16, 32):
            if wider > bits and (index, wider) in state:
                return made(*state[(index, wider)], bits)
        return None

    @staticmethod
    def forget(state, index):
        for key in [key for key in state if key[0] == index]:
            del state[key]

    def set_reg(self, state, index, interval):
        self.forget(state, index)
        if interval:
            state[(index, 32)] = interval

    def narrow(self, state, index, bits, interval):
        """Narrows the register's low 'bits' to 'interval'; False if no value is left."""
        new = meet(self.get(state, index, bits), interval, bits)
        if new == EMPTY:
            return False
        if new is None:
            return True
        state[(index, bits)] = new
        for other in (8, 16, 32):
            known = state.get((index, other))
            if other < bits:
                low = meet(self.get(state, index, other), made(*new, other), other)
                if low == EMPTY:
                    return False
                if low is not None:
                    state[(index, other)] = low
            elif other > bits and known is not None:
                # (the wider value is the low part zero or sign extended: it narrows with it)
                for view in (unsigned, signed):
                    if view(known, other) is not None and view(known, bits) is not None \
                            and view(known, other) == view(known, bits) and view(new, bits) is not None:
                        state[(index, other)] = view(new, bits)
                        break
        return True

    # ---- one expression ----

    def value(self, node, state, temps):
        """The range of 'node' (for its bits), or None."""
        bits = node.bits
        if isinstance(node, ir.Const):
            value = node.value & ((1 << bits) - 1)
            return value, value
        if isinstance(node, ir.Reg):
            return self.get(state, node.index, bits)
        if isinstance(node, ir.Temp):
            return temps.get(node.name)
        if isinstance(node, ir.Load):
            return self.load_range(node)
        if not isinstance(node, ir.Op):
            return None
        name, args = node.name, node.args
        if name == "zext" and len(args) == 1:
            inner = unsigned(self.value(args[0], state, temps), args[0].bits)
            return inner if inner is not None else full_unsigned(args[0].bits)
        if name == "sext" and len(args) == 2 and isinstance(args[1], ir.Const):
            width = args[1].value
            inner = signed(self.value(args[0], state, temps), width)
            return inner if inner is not None else full_signed(width)
        if name in ("trunc", "fits") and len(args) == 1:
            if isinstance(args[0], ir.Reg):
                return self.get(state, args[0].index, bits)     # (with what the branches narrowed its low part to)
            inner = self.value(args[0], state, temps)
            return made(*inner, bits) if inner else None
        if name == "neg" and len(args) == 1:
            inner = self.value(args[0], state, temps)
            return made(-inner[1], -inner[0], bits) if inner else None
        if name in ("add", "sub") and len(args) == 2:
            first, second = (self.value(arg, state, temps) for arg in args)
            if not first or not second:
                return None
            if name == "add":
                return made(first[0] + second[0], first[1] + second[1], bits)
            return made(first[0] - second[1], first[1] - second[0], bits)
        if name in ("mul", "shl") and len(args) == 2 and isinstance(args[1], ir.Const):
            inner = self.value(args[0], state, temps)
            factor = args[1].value if name == "mul" else 1 << args[1].value if args[1].value < bits else 0
            return made(inner[0] * factor, inner[1] * factor, bits) if inner and factor else None
        if name == "shr" and len(args) == 2 and isinstance(args[1], ir.Const) and args[1].value < bits:
            inner = unsigned(self.value(args[0], state, temps), bits) or full_unsigned(bits)
            return inner[0] >> args[1].value, inner[1] >> args[1].value
        if name == "sar" and len(args) == 2 and isinstance(args[1], ir.Const) and args[1].value < bits:
            inner = signed(self.value(args[0], state, temps), bits) or full_signed(bits)
            return inner[0] >> args[1].value, inner[1] >> args[1].value
        if name == "and" and len(args) == 2 and isinstance(args[1], ir.Const):
            inner = unsigned(self.value(args[0], state, temps), bits)
            mask = args[1].value & ((1 << bits) - 1)
            return (0, min(inner[1], mask)) if inner else (0, mask)
        if name == "or" and len(args) == 2:
            first, second = (unsigned(self.value(arg, state, temps), bits) for arg in args)
            if first is None or second is None:
                return None
            return max(first[0], second[0]), (1 << max(first[1], second[1]).bit_length()) - 1
        if name == "select" and len(args) == 3:
            return hull(self.value(args[1], state, temps), self.value(args[2], state, temps), bits)
        return None

    # ---- statements ----

    def step(self, statement, state, temps):
        if isinstance(statement, ir.SetTemp):
            temps[statement.temp.name] = self.value(statement.value, state, temps)
        elif isinstance(statement, ir.SetReg):
            interval = self.value(statement.value, state, temps) if statement.value.bits == 32 else None
            self.set_reg(state, statement.index, interval)
        elif isinstance(statement, ir.Call):
            for index in self.call_results.get(id(statement), ()):
                self.forget(state, index)
            for index in self.context:
                self.forget(state, index)
        elif isinstance(statement, ir.Effect):
            if statement.name in MOVES:
                for index in (27, 28):
                    self.forget(state, index)
            if statement.name == "refresh_read":
                self.forget(state, statement.args[1].value)
            if statement.name == "search_bits_up":
                self.forget(state, statement.args[4].value)
                self.forget(state, 28)
            if statement.name in ("divx", "divux"):
                self.division(statement, state, temps)
            for index in self.context:
                self.forget(state, index)

    def division(self, statement, state, temps):
        register = statement.args[1]
        if not isinstance(register, ir.Const) or register.value >= 29:
            return
        index = register.value
        quotient = remainder = None
        divisor = unsigned(self.value(statement.args[0], state, temps), 32)
        dividend = unsigned(self.get(state, index, 32), 32)
        if statement.name == "divux" and divisor is not None and divisor[0] >= 1 and dividend is not None \
                and self.get(state, index + 1, 32) == (0, 0):
            # (a 64-bit dividend whose high word is 0: the quotient into the register, the remainder after it)
            quotient = (dividend[0] // divisor[1], dividend[1] // divisor[0])
            remainder = (0, min(divisor[1] - 1, dividend[1]))
        self.set_reg(state, index, quotient)
        self.set_reg(state, index + 1, remainder)

    # ---- the edges ----

    def assign(self, node, interval, state):
        """Narrows what 'node' reads to 'interval' (for node's bits); False if no value is left."""
        if isinstance(node, ir.Reg):
            return self.narrow(state, node.index, node.bits, interval)
        if isinstance(node, ir.Op) and node.name in ("trunc", "fits") and len(node.args) == 1 \
                and isinstance(node.args[0], ir.Reg):
            return self.narrow(state, node.args[0].index, node.bits, interval)
        if isinstance(node, ir.Op) and node.name == "zext" and len(node.args) == 1:
            inner = unsigned(interval, node.bits)
            if inner is not None and inner[1] < (1 << node.args[0].bits):
                return self.assign(node.args[0], inner, state)
        if isinstance(node, ir.Op) and node.name == "sext" and len(node.args) == 2 \
                and isinstance(node.args[1], ir.Const):
            width = node.args[1].value
            inner = signed(interval, node.bits)
            if inner is not None and full_signed(width)[0] <= inner[0] and inner[1] <= full_signed(width)[1]:
                return self.assign(node.args[0], inner, state)
        return True

    def refine(self, condition, truth, state, temps):
        """The state on the edge where 'condition' is 'truth', or None if that edge cannot be taken."""
        if not (isinstance(condition, ir.Op) and condition.name in NEGATED and len(condition.args) == 2):
            return state
        name, (first, second) = condition.name, condition.args
        if not truth:
            name, swap = NEGATED[name]
            if swap:
                first, second = second, first
        bits = first.bits
        one, other = self.value(first, state, temps), self.value(second, state, temps)
        if name in ("eq", "ne"):
            both = meet(one, other, bits)
            if name == "eq":
                if both == EMPTY:
                    return None
                if both is None:
                    return state
                return state if self.assign(first, both, state) and self.assign(second, both, state) else None
            for value, place, node in ((other, one, first), (one, other, second)):
                place = unsigned(place, bits)
                value = unsigned(value, bits)
                if value is None or value[0] != value[1] or place is None:
                    continue
                if place == value:
                    return None
                if place[0] == value[0] and not self.assign(node, (place[0] + 1, place[1]), state):
                    return None
                if place[1] == value[0] and not self.assign(node, (place[0], place[1] - 1), state):
                    return None
            return state
        view, full = (signed, full_signed) if name in ("lt", "le") else (unsigned, full_unsigned)
        one, other = view(one, bits) or full(bits), view(other, bits) or full(bits)
        gap = 1 if name in ("lt", "ult") else 0
        low = (one[0], min(one[1], other[1] - gap))
        high = (max(other[0], one[0] + gap), other[1])
        if low[0] > low[1] or high[0] > high[1]:
            return None
        if not self.assign(first, low, state) or not self.assign(second, high, state):
            return None
        return state

    def edges(self, block, state, temps):
        """[(successor, its state)] of the block's end."""
        end = block.end
        if isinstance(end, ir.Branch):
            found = []
            for truth, label in ((True, end.target), (False, end.otherwise)):
                refined = self.refine(end.condition, truth, dict(state), temps)
                if refined is not None:
                    found.append((label, refined))
            return found
        return [(label, dict(state)) for label in block.successors()]

    # ---- the function ----

    def join(self, first, second):
        """The ranges where the edges 'first' and 'second' meet (a register's low parts from its wider ranges)."""
        found = {}
        for index, bits in set(first) | set(second):
            interval = hull(self.get(first, index, bits), self.get(second, index, bits), bits)
            if interval is not None:
                found[(index, bits)] = interval
        return found

    def run(self):
        blocks = self.function.blocks
        entry = self.function.entry
        start = {entry: {}}
        visits = {}
        pending = [entry]
        while pending:
            label = pending.pop()
            state, temps = dict(start[label]), {}
            for statement in blocks[label].statements:
                self.step(statement, state, temps)
            for successor, out in self.edges(blocks[label], state, temps):
                if successor not in blocks:
                    continue
                if successor not in start:
                    start[successor] = out
                    pending.append(successor)
                    continue
                joined = self.join(start[successor], out)
                if joined != start[successor]:
                    visits[successor] = visits.get(successor, 0) + 1
                    if visits[successor] > VISITS:
                        joined = {key: interval for key, interval in joined.items()
                                  if start[successor].get(key) == interval}
                    start[successor] = joined
                    pending.append(successor)
        for label, state in start.items():
            state, temps = dict(state), {}
            for statement in blocks[label].statements:
                self.before[id(statement)] = (dict(state), dict(temps))
                self.step(statement, state, temps)
        return self

    def largest(self, statement, node, bits):
        """The largest value 'node' (read unsigned, in 'bits') has before 'statement', or None."""
        found = self.before.get(id(statement))
        if found is None:
            return None
        interval = unsigned(self.value(node, *found), bits)
        return interval[1] if interval is not None else None
