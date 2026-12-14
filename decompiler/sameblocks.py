"""
Name:        sameblocks.py
Description: checks that a function's cleaned code gives each call, memory write, jump and way out the values that
             the code it was made from gives them, in the bits something needs: block by block, on many values
Version:     0.1.0
Created:     30-11-2026
Modified:    30-11-2026
Author:      Sebastian Toyos

The cleaning takes statements out, moves values into others and drops the masks it knows do nothing, but it leaves the
blocks, and in each one the calls, the effects and the memory writes in their order. So each block is compared by
itself, the code before and after, whatever way the program comes to it:
  - they start with the same value in every bit that the cleaned block needs there (needs.py, on the cleaned code),
    and with other values in all the rest. Both start as their own code lets them: with the bits it always leaves
    zero or one on every way to the block (Known), and no others. A bit that the cleaned code always leaves zero or
    one there, and that the code before does not need, is no bit that has to be the same: if the code before did
    depend on it, with its other values it would give something else;
  - every memory write and effect has to have the same address, value and arguments, and every call has to find the
    same bits of each register and flag that it needs (its functions' needs on the code before any cleaning, for what
    is live after it);
  - a value the cleaning marks as fitting in fewer bits (Op "fits": the C has no cast there) has to fit in them;
  - a call leaves the same new values in what it may write: in some of the runs, what it does not always write stays
    as it was in each. The memory is another one after it;
  - a write may be to any address: in some of the runs (FORGETFUL), all the memory but what was just written is
    another one after each write, so a read that went past a write, or that a value read before it took the place of,
    gives something else, whatever their addresses are;
  - at the end they take the same way, and where the condition is a comparison, they compare the same values. They
    have the same value in every bit that each block they can go on to needs, whichever way these values take;
    where the function ends, in every bit that is live there and that the C hands on (what it drops is
    handed_back.py's).
With that true of each block, it is true of any way through the function. It is tried on LANES sets of values, not
proved: values that differ only in a few rare cases (one number of a comparison) can pass. The memory holds numbers
made from the address. A helper's value is a number made from its arguments. A switch whose two versions work out
different things (the address, and the index into its table) is not compared, and is counted (switches).

It uses nothing of the cleaning, nor of the liveness it goes by.
"""
from collections import Counter

from v60 import ir

from . import needs
from .needs import FULL, Known, Space, width

LANES = 15
EVERY = range(LANES)
FORGETFUL = frozenset((4, 9, 14))    # the runs where each write changes all the rest of the memory


def mix(*values):
    found = 0x811C9DC5
    for value in values:
        found = ((found ^ (value & FULL)) * 0x01000193) & FULL
        found ^= found >> 15
    return found


def signed(value, bits):
    return value - (1 << bits) if value >> bits - 1 & 1 else value


def number(name):
    """A number for a name, the same in every run."""
    return mix(*name.encode())


# ---- the values ----

class Memory:
    """The memory of one version of a block: a number made from the address, and what it wrote."""

    def __init__(self, seed, numbers=()):
        self.seed = seed
        self.writes = 0
        self.bytes = [{} for _ in EVERY]
        # in some lanes, one of the block's own numbers (of 2 or 4 bytes) everywhere, from some offset on: so that
        # what it compares with one of them is it now and then
        self.numbers = [numbers[mix(seed, lane, 5) % len(numbers)]
                        if numbers and lane % 3 == 2 and lane not in FORGETFUL else None for lane in EVERY]

    def read(self, addresses, size):
        found = []
        for lane in EVERY:
            own, value = self.bytes[lane], 0
            seed = self.seed + self.writes if lane in FORGETFUL else self.seed
            for offset in range(size):
                address = addresses[lane] + offset & 0xFFFFFF
                byte = own.get(address)
                if byte is None and self.numbers[lane] is not None:
                    number, size_of = self.numbers[lane]
                    byte = number >> 8 * ((address + lane // 3) % size_of) & 0xFF
                elif byte is None:
                    byte = mix(seed, lane, address) >> 9 & (0xFF if lane & 3 else 3)
                value |= byte << 8 * offset
            found.append(value)
        return found

    def write(self, addresses, values, size):
        self.writes += 1
        for lane in EVERY:
            if lane in FORGETFUL:
                self.bytes[lane] = {}
            for offset in range(size):
                self.bytes[lane][addresses[lane] + offset & 0xFFFFFF] = values[lane] >> 8 * offset & 0xFF


class State:
    """The values of one version of a block: {key: its value in each lane}, worked out when they are first asked for."""

    def __init__(self, first, seed, numbers):
        self.first = first    # key -> its values where the block starts
        self.values = {}
        self.numbers = numbers
        self.memory = Memory(seed, numbers)
        self.too_wide = None    # a value marked as fitting in some bits ("fits") that does not

    def other_memory(self, seed):
        self.memory = Memory(seed, self.numbers)

    def get(self, key):
        found = self.values.get(key)
        if found is None:
            found = self.values[key] = self.first(key)
        return found

    def of(self, node):
        """The expression's value in each lane."""
        bits = node.bits
        whole = (1 << bits) - 1
        if isinstance(node, ir.Const):
            return [node.value] * LANES
        if isinstance(node, ir.Reg):
            values = self.get(("r", node.index))
            return values if bits >= 32 else [value & whole for value in values]
        if isinstance(node, ir.Temp):
            return [value & whole for value in self.get(("t", node.name))]
        if isinstance(node, ir.Flag):
            return self.get(("f", node.name))
        if isinstance(node, ir.Stack):
            return [value & whole for value in self.get(("s", node.offset))]
        if isinstance(node, ir.Load):
            return self.memory.read(self.of(node.address), (bits + 7) // 8)
        name = node.name
        a = [self.of(arg) for arg in node.args]
        if name == "and":
            return [x & y & whole for x, y in zip(*a)]
        if name == "or":
            return [(x | y) & whole for x, y in zip(*a)]
        if name in ("zext", "trunc", "fits"):
            if name == "fits" and any(x & ~whole for x in a[0]):
                self.too_wide = node
            return [x & whole for x in a[0]]
        if name == "add":
            return [x + y & whole for x, y in zip(*a)]
        if name == "sub":
            return [x - y & whole for x, y in zip(*a)]
        if name == "shr":
            return [x >> (y & (63 if bits > 32 else 31)) & whole for x, y in zip(*a)]
        if name == "shl":
            return [x << (y & (63 if bits > 32 else 31)) & whole for x, y in zip(*a)]
        if name == "xor":
            return [(x ^ y) & whole for x, y in zip(*a)]
        if name == "eq":
            return [int(x == y) for x, y in zip(*a)]
        if name == "ne":
            return [int(x != y) for x, y in zip(*a)]
        if name == "ult":
            return [int(x < y) for x, y in zip(*a)]
        if name == "ule":
            return [int(x <= y) for x, y in zip(*a)]
        if name == "mul":
            return [x * y & whole for x, y in zip(*a)]
        if name == "not":
            return [~x & whole for x in a[0]]
        if name == "neg":
            return [-x & whole for x in a[0]]
        first = node.args[0].bits
        if name in ("lt", "le"):
            return [int(signed(x, first) < signed(y, first) if name == "lt" else signed(x, first) <= signed(y, first))
                    for x, y in zip(*a)]
        if name == "sext":
            own = node.args[1].value
            return [signed(x & width(own), own) & whole for x in a[0]]
        if name == "sar":
            return [signed(x, first) >> (y & (63 if bits > 32 else 31)) & whole for x, y in zip(*a)]
        if name == "select":
            return [y if x else z for x, y, z in zip(*a)]
        if name == "carry_add":
            return [x + y + c >> first & 1 for x, y, c in zip(*a)]
        if name == "carry_sub":
            return [int(x < y + c) for x, y, c in zip(*a)]
        if name in ("overflow_add", "overflow_sub"):
            sign, limit = 1 if name == "overflow_add" else -1, 1 << first - 1
            return [int(not -limit <= signed(x, first) + sign * (signed(y, first) + c) < limit) for x, y, c in zip(*a)]
        if name.startswith("helper:"):
            own = number(name)
            return [mix(own, *values) & whole for values in zip(*a)]
        raise RuntimeError(f"sameblocks.py: {name}")

    def assign(self, statement):
        values = self.of(statement.value)
        if isinstance(statement, ir.SetReg):
            self.values["r", statement.index] = values
        elif isinstance(statement, ir.SetFlag):
            self.values["f", statement.name] = values
        elif isinstance(statement, ir.SetStack):
            self.values["s", statement.offset] = [value & width(statement.bits) for value in values]
        else:
            self.values["t", statement.temp.name] = values


ASSIGNED = (ir.SetReg, ir.SetFlag, ir.SetStack, ir.SetTemp)
COMPARISONS = ("eq", "ne", "lt", "le", "ult", "ule")


class Compare:
    """The comparison of a program's functions: 'before' is the Needs of the code before the cleaning, 'ends' what is
    live where each function ends (Needs.ends). run() says what is different; 'counts' what was compared."""

    def __init__(self, before, ends):
        self.before = before
        self.ends = ends
        self.counts = Counter()
        self.faults = []

    def run(self, entry, function, taken, handed):
        """Compares function 'entry' with its cleaned version. 'taken' are the registers and flags (keys) that it can
        take from what calls it: the C's others start at 0. 'handed' is what of it reaches the code that runs after it
        (a set of bits): the registers that are global variables, whole, and its results, in the bits the C hands
        back. Returns the cleaned code's needs where it starts."""
        old = self.before.code[entry]
        new = needs.Code(function)
        if set(old.blocks) != set(new.blocks):
            self.fault(entry, None, "its blocks are others")
            return 0
        exit_live = self.ends[entry] & handed & ~old.preserved
        into = self.before.live(entry, exit_live, code=new)
        old_into = self.before.live(entry, exit_live)
        start = {}
        for code in (old, new):
            for block in code.blocks.values():
                for statement in block.statements + [block.end]:
                    for expression in ir.statement_expressions(statement):
                        for node in ir.walk(expression):
                            if isinstance(node, ir.Reg) and ("r", node.index) not in taken:
                                start["r", node.index] = FULL, 0
                            elif isinstance(node, ir.Flag) and ("f", node.name) not in taken:
                                start["f", node.name] = 1, 0
                            elif isinstance(node, ir.Stack):
                                start["s", node.offset] = FULL, 0
        old_known, new_known = Known(self.before, old, {}), Known(self.before, new, start)
        same = {}    # label -> {key: the bits that have to be the same where it starts}
        for label in new.order:
            needed, known = self.wanted(old, old_into.get(label, 0)), new_known.at.get(label, {})
            same[label] = {}
            for key, mask in self.wanted(new, into[label]).items():
                zero, one = known.get(key, (0, 0))
                mask &= ~(zero | one) | needed.get(key, 0)
                if mask:
                    same[label][key] = mask
        for label in old.order:
            if label in new.place and label in old_known.at:    # (not what follows a call that never comes back)
                self.block(entry, label, old, new, into, same, exit_live, old_known.at.get(label, {}),
                           new_known.at.get(label, {}))
        return self.before.unsettled(entry, into[new.entry] & needs.SHARED)

    def fault(self, entry, label, what, *more):
        self.faults.append((entry, label, what, *more))

    @staticmethod
    def local_masks(code, live):
        """{key: mask} of a function's own stack slots and temporaries in a set of bits."""
        return {key: live >> at & FULL for key, at in code.space.locals.items() if live >> at & FULL}

    def wanted(self, code, live):
        return {**Space.describe(live), **self.local_masks(code, live)}

    def block(self, entry, label, old, new, into, every, exit_live, old_known, new_known):
        self.counts["blocks"] += 1
        same = every[label]
        seed = mix(entry, number(str(label)))
        constants, numbers = [0, 1, 0x7F, 0x80, 0xFF, 0x7FFF, 0x8000, 0xFFFF], []
        for statement in old.blocks[label].statements + [old.blocks[label].end]:
            for expression in ir.statement_expressions(statement):
                constants += [node.value for node in ir.walk(expression)
                              if isinstance(node, ir.Const) and node.value <= 0xFFFF]
                numbers += [(node.value, 2 if node.value <= 0xFFFF else 4) for node in ir.walk(expression)
                            if isinstance(node, ir.Const) and node.value > 0xFF]
        pool = len(constants)

        def values(key, which):
            """The values of a key, and others for the bits that are not the same in both."""
            name = mix(seed, number(str(key)), which)
            found = []
            for lane in EVERY:
                value = mix(name, lane)
                kind = lane % 6
                if kind == 1:
                    value = constants[value % pool]
                elif kind == 2:
                    value = constants[value % pool] + (value >> 20 & 3) - 1 & FULL
                elif kind == 3:
                    value = constants[value % pool] | constants[(value >> 12) % pool] << 16
                elif kind == 4:
                    value = constants[value % pool] & 0xFF | (constants[(value >> 8) % pool] & 0xFF) << 8 \
                        | value & 0xFFFF0000
                found.append(value & FULL if key[0] != "f" else value >> 3 & 1)
            return found

        starts = {}

        def both(key):
            if key not in starts:
                mask = same.get(key, 0)
                zero, one = old_known.get(key, (0, 0))
                new_zero, new_one = new_known.get(key, (0, 0))
                first, second = [], []
                for shared, other in zip(values(key, 0), values(key, 1)):
                    value = shared & ~zero | one
                    value = value & ~(new_zero & mask) | new_one & mask
                    if key[0] == "f":
                        value &= 1
                    first.append(value)
                    other = other & ~new_zero | new_one
                    second.append(value & mask | other & ~mask)
                starts[key] = first, second
            return starts[key]

        a = State(lambda key: both(key)[0], seed, numbers)
        b = State(lambda key: both(key)[1], seed, numbers)
        old_steps, new_steps = old.blocks[label].statements, new.blocks[label].statements
        # what is live after each call of the cleaned block
        live = self.before.end_back(new, new.blocks[label], into, exit_live, self.before.need)
        after = {}
        for statement in reversed(new_steps):
            if isinstance(statement, (ir.Call, ir.Effect)):
                after[id(statement)] = live
            live = self.before.back(new, statement, live, self.before.need)
        x = y = calls = 0
        while True:
            writes = [], []
            for state, steps, found in ((a, old_steps, writes[0]), (b, new_steps, writes[1])):
                at = x if state is a else y
                while at < len(steps) and not isinstance(steps[at], (ir.Call, ir.Effect)):
                    statement = steps[at]
                    if isinstance(statement, ASSIGNED):
                        state.assign(statement)
                    else:
                        address, value = state.of(statement.address), state.of(statement.value)
                        address = [each & needs.ADDRESS for each in address]
                        value = [each & width(statement.bits) for each in value]
                        state.memory.write(address, value, statement.bits // 8)
                        found.append((statement.bits, address, value))
                    at += 1
                if state is a:
                    x = at
                else:
                    y = at
            if b.too_wide is not None:
                return self.fault(entry, label, "a value said to fit in its bits does not", b.too_wide.bits)
            self.counts["memory writes"] += len(writes[0])
            if [bits for bits, _, _ in writes[0]] != [bits for bits, _, _ in writes[1]]:
                return self.fault(entry, label, "its memory writes are others")
            for (_, address, value), (_, other_address, other_value) in zip(*writes):
                if address != other_address or value != other_value:
                    return self.fault(entry, label, "a memory write",
                                      "address" if address != other_address else "value")
            ended = x == len(old_steps), y == len(new_steps)
            if all(ended):
                break
            if any(ended):
                return self.fault(entry, label, "its calls are others")
            first, second = old_steps[x], new_steps[y]
            x, y, calls = x + 1, y + 1, calls + 1
            if not self.call(entry, label, first, second, a, b, after[id(second)], mix(seed, 31, calls)):
                return None
        return self.end(entry, label, old.blocks[label].end, new.blocks[label].end, a, b, every, exit_live)

    def different(self, a, b, wanted):
        """The keys whose wanted bits are not the same in both: [(key, the bits that differ)]."""
        found = []
        for key, mask in wanted.items():
            bits = 0
            for value, other in zip(a.get(key), b.get(key)):
                bits |= (value ^ other) & mask
            if bits:
                found.append((key, bits))
        return found

    def call(self, entry, label, first, second, a, b, live, seed):
        if type(first) is not type(second):
            self.fault(entry, label, "its calls are others")
            return False
        if isinstance(first, ir.Effect):
            if first.name != second.name or len(first.args) != len(second.args):
                self.fault(entry, label, "its effects are others")
                return False
            self.counts["effects"] += 1
            if [a.of(arg) for arg in first.args] != [b.of(arg) for arg in second.args]:
                self.fault(entry, label, "an effect's arguments", first.name)
                return False
        else:
            if (first.target, first.choices, first.slot) != (second.target, second.choices, second.slot):
                self.fault(entry, label, "its calls are others")
                return False
            self.counts["calls"] += 1
            if first.address is not None:
                if [value & 0xFFFFFF for value in a.of(first.address)] \
                        != [value & 0xFFFFFF for value in b.of(second.address)]:
                    self.fault(entry, label, "the address it calls")
                    return False
        need = self.before.call_need(first, live)
        found = self.different(a, b, Space.describe(need))
        for key, bits in found:
            self.fault(entry, label, "given", first, key, bits)
        if self.before.stops(first):
            self.counts["calls that never come back (nothing is compared after them)"] += 1
            return False
        # what it leaves: new values, the same in both
        may = self.before.call_may(first)
        always = self.before.call_always(first) if isinstance(first, ir.Call) else 0
        certain = Space.describe(may & always)
        for key, mask in Space.describe(may).items():
            name = mix(seed, number(str(key)))
            sure = certain.get(key, 0)
            old, new = a.get(key), b.get(key)
            first_new, second_new = [], []
            for lane in EVERY:
                written = mask if lane & 1 else sure
                value = mix(name, lane) & written
                first_new.append(old[lane] & ~written | value)
                second_new.append(new[lane] & ~written | value)
            a.values[key], b.values[key] = first_new, second_new
        a.other_memory(seed)
        b.other_memory(seed)
        return True

    def same_comparison(self, a, first, b, second):
        """Whether two conditions that are one comparison compare the same: the same two values, or values as far
        apart (x - 3 with 0, x with 3). Two that differ for a few values only have the same result in almost any
        lane. A condition that is no comparison goes by its result alone, and is counted."""
        if not (isinstance(first, ir.Op) and isinstance(second, ir.Op)) or first.name not in COMPARISONS:
            self.counts["branches by their result alone"] += 1
            return True
        x, y = ([state.of(arg) for arg in node.args] for state, node in ((a, first), (b, second)))
        if first.name == second.name and x == y:
            self.counts["branches by what they compare"] += 1
            return True
        bits = first.args[0].bits
        if first.name in ("eq", "ne") and second.name in ("eq", "ne"):
            apart = [[one - other & width(bits) for one, other in zip(*values)] for values in (x, y)]
            opposite = [other - one & width(bits) for one, other in zip(*y)]
            if second.args[0].bits == bits and apart[0] in (apart[1], opposite):
                self.counts["branches by what they compare"] += 1
                return True
        return False

    def end(self, entry, label, first, second, a, b, every, exit_live):
        if type(first) is not type(second):
            return self.fault(entry, label, "its end is another one")
        self.counts["ends"] += 1
        ways = {}    # the block it goes on to -> the lanes that do
        if isinstance(first, ir.Goto):
            if first.target != second.target:
                return self.fault(entry, label, "where it goes on")
            ways[first.target] = list(EVERY)
        elif isinstance(first, ir.Branch):
            if (first.target, first.otherwise) != (second.target, second.otherwise):
                return self.fault(entry, label, "where it goes on")
            if [bool(value) for value in a.of(first.condition)] != [bool(value) for value in b.of(second.condition)] \
                    or not self.same_comparison(a, first.condition, b, second.condition):
                return self.fault(entry, label, "its branch")
            # (both ways from every lane, whichever it takes: the one for a rare value is compared as well)
            ways = {first.target: list(EVERY), first.otherwise: list(EVERY)}
        elif isinstance(first, ir.Switch):
            if first.cases != second.cases:
                self.counts["switches (not compared: the value is another one)"] += 1
            elif a.of(first.address) != b.of(second.address):
                return self.fault(entry, label, "its switch")
            for target in set(first.cases.values()):
                ways[target] = list(EVERY)
        elif isinstance(first, ir.TailCall):
            if (first.target, first.entry) != (second.target, second.entry):
                return self.fault(entry, label, "where it goes on")
            self.counts["tail calls"] += 1
            for key, bits in self.different(a, b, Space.describe(self.before.call_need(first, exit_live))):
                self.fault(entry, label, "given", first, key, bits)
            left = exit_live & ~self.before.call_always(first)
            for key, bits in self.different(a, b, Space.describe(left)):
                self.fault(entry, label, "left where it ends", key, bits)
        elif isinstance(first, (ir.Return, ir.InterruptReturn)):
            for key, bits in self.different(a, b, Space.describe(exit_live)):
                self.fault(entry, label, "left where it ends", key, bits)
        else:
            raise RuntimeError(f"sameblocks.py: {first!r}")
        for target, lanes in ways.items():
            for key, mask in every[target].items():
                first_values, second_values = a.get(key), b.get(key)
                bits = 0
                for lane in lanes:
                    bits |= (first_values[lane] ^ second_values[lane]) & mask
                if bits:
                    self.fault(entry, label, "left for", target, key, bits)
        if b.too_wide is not None:
            self.fault(entry, label, "a value said to fit in its bits does not", b.too_wide.bits)
        return None
