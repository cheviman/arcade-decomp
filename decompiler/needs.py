"""
Name:        needs.py
Description: which bits of each register and flag a function needs when it starts, worked out bit by bit from its
             code and, through its calls, from the code they run
Version:     0.1.0
Created:     30-11-2026
Modified:    30-11-2026
Author:      Sebastian Toyos

This is for the checks (handed_in.py), so it uses nothing of what they check: neither dataflow.py's summaries and
rules, nor the signatures, nor the cleaning. Of the analysis it takes only where each computed call can go
(call_targets), the functions that something else runs (boundaries, with the parts of the scratch context registers
the code that runs next may read; the interrupts' handlers), and the registers each function saves and puts back
('preserved'). What saves those is out of the code by then, so they are checked where it is taken out
(verify_saved, which preserved.VERIFY has to be).

A function that runs one of several by what it is given (a system call, by its number) does not need, at a call that
gives it a constant, what the others need: there, its needs are those of the one way through it (find_ways).

A set of bits is one number: 32 bits for each register, stack slot and temporary, and 1 for each flag (Space). A
function's needs are its live bits where it starts:
  - with nothing live where it ends (Needs.need(entry)): what its memory writes, its branches, its effects and the
    addresses it calls or jumps to depend on;
  - for each part of a register or flag it may write (need(entry, part)): those, and what that part depends on.
Both go through the calls: a call needs what its functions need, and for each part that is live after it, what they
need for that part. They are worked out together from nothing until none grows, only for the parts that some call is
asked for. A part is bits 0-7, 8-15 or 16-31 where a function ends; everything else is bit by bit.

What a function may write and always writes (written) are worked out here too, and then what is live where each one
ends (ends): what its callers need after its calls and, through them, where they end.
A value that is loaded or worked out and never used needs nothing. Of a sum, a bit depends on the ones below it; of
a comparison, a helper or an address, on all of them. So the needs are never fewer than the real ones, and can be more.
"""
import copy
import heapq
from collections import Counter, defaultdict

from v60 import ir

FULL = 0xFFFFFFFF
PARTS = (0x000000FF, 0x0000FF00, 0xFFFF0000)
FLAGS_AT = 32 * 64          # the registers are 0 to 63
LOCALS_AT = FLAGS_AT + 32   # each function's stack slots and temporaries, from here on
SHARED = (1 << LOCALS_AT) - 1
# the bits of its address a memory access reads: the profile's, where the CPU's addresses are narrower than its
# registers (24 bits on the TLCS-900/H). A computed call's or jump's address is read whole: the C switches on it
ADDRESS = FULL


def below(mask):
    return (1 << mask.bit_length()) - 1


def width(bits):
    return (1 << bits) - 1


class Space:
    """Where each register, flag, stack slot and temporary of one function is in a set of bits."""
    flags = {}    # (the same in every function)

    def __init__(self):
        self.locals = {}

    @classmethod
    def flag(cls, name):
        if name not in cls.flags:
            cls.flags[name] = FLAGS_AT + len(cls.flags)
            if cls.flags[name] >= LOCALS_AT:
                raise RuntimeError("needs.py: more than 32 flags")
        return cls.flags[name]

    def local(self, key):
        if key not in self.locals:
            self.locals[key] = LOCALS_AT + 32 * len(self.locals)
        return self.locals[key]

    @staticmethod
    def describe(bits):
        """{("r", register) or ("f", name): the mask} of a set's registers and flags."""
        found = {}
        for register in range(64):
            mask = bits >> 32 * register & FULL
            if mask:
                found["r", register] = mask
        for name, at in Space.flags.items():
            if bits >> at & 1:
                found["f", name] = 1
        return found


def register_bits(register, mask=FULL):
    return mask << 32 * register


def granules(bits):
    """The parts (each a set of bits) that the registers and flags of 'bits' are in."""
    found = []
    shared = bits & ((1 << FLAGS_AT) - 1)
    while shared:
        register = ((shared & -shared).bit_length() - 1) // 32
        mask = shared >> 32 * register & FULL
        found += [register_bits(register, part) for part in PARTS if mask & part]
        shared &= ~register_bits(register)
    for at in Space.flags.values():
        if bits >> at & 1:
            found.append(1 << at)
    return found


def kept_bits(statement):
    """The bits of its register an assignment leaves as they were ("R = (R & keep) | rest")."""
    value = statement.value
    if isinstance(value, ir.Op) and value.name == "or":
        for kept in value.args:
            if isinstance(kept, ir.Op) and kept.name == "and" and isinstance(kept.args[1], ir.Const) \
                    and isinstance(kept.args[0], ir.Reg) and kept.args[0].index == statement.index:
                rest = value.args[1] if kept is value.args[0] else value.args[0]
                return kept.args[1].value & ~possible(rest)
    if isinstance(value, ir.Op) and value.name == "and" and isinstance(value.args[0], ir.Reg) \
            and value.args[0].index == statement.index and isinstance(value.args[1], ir.Const):
        return value.args[1].value
    return 0


def possible(node):
    """The bits of an expression that can be set."""
    if isinstance(node, ir.Const):
        return node.value
    if isinstance(node, ir.Op):
        if node.name in ("zext", "fits", "trunc"):
            return possible(node.args[0]) & width(node.bits)
        if node.name == "and":
            return possible(node.args[0]) & possible(node.args[1])
        if node.name in ("or", "xor"):
            return possible(node.args[0]) | possible(node.args[1])
        if node.name == "shl" and isinstance(node.args[1], ir.Const):
            return possible(node.args[0]) << node.args[1].value & width(node.bits)
        if node.name == "shr" and isinstance(node.args[1], ir.Const):
            return possible(node.args[0]) >> node.args[1].value
    return width(node.bits)


class Reader:
    """What expressions of one function need: demand(expression, the bits of it that are needed) is a set of bits."""

    def __init__(self, space):
        self.space = space
        self.known = {}

    def demand(self, node, mask):
        mask &= width(node.bits)
        if not mask or isinstance(node, (ir.Const, ir.EntryPoint)):
            return 0
        if isinstance(node, ir.Reg):
            return mask << 32 * node.index
        if isinstance(node, ir.Temp):
            return (mask if node.bits <= 32 else FULL) << self.space.local(("t", node.name))
        if isinstance(node, ir.Flag):
            return 1 << Space.flag(node.name)
        if isinstance(node, ir.Stack):
            return mask << self.space.local(("s", node.offset))
        key = id(node), mask
        found = self.known.get(key)
        if found is None:
            # (the node is kept with it, so that its id is never another's)
            found = self.known[key] = (self.worked_out(node, mask), node)
        return found[0]

    def worked_out(self, node, mask):
        if isinstance(node, ir.Load):
            return self.demand(node.address, ADDRESS)
        if not isinstance(node, ir.Op):
            raise RuntimeError(f"needs.py: {node!r}")
        name, args = node.name, node.args
        if name in ("and", "or"):
            first, second = args
            if isinstance(first, ir.Const):
                first, second = second, first
            if isinstance(second, ir.Const):
                return self.demand(first, mask & (second.value if name == "and" else ~second.value))
            return self.demand(first, mask) | self.demand(second, mask)
        if name in ("xor", "not"):
            return self.every(args, mask)
        if name in ("add", "sub", "mul", "neg"):
            return self.every(args, below(mask))
        if name in ("shl", "shr", "sar"):
            count = args[1]
            if not isinstance(count, ir.Const):
                return self.every(args, (1 << 64) - 1)
            count = count.value & (63 if node.bits > 32 else 31)
            bits = args[0].bits
            if name == "shl":
                return self.demand(args[0], mask >> count)
            moved = mask << count
            if name == "sar" and moved >> bits:
                moved |= 1 << bits - 1
            return self.demand(args[0], moved & width(bits))
        if name in ("zext", "trunc", "fits"):
            return self.demand(args[0], mask)
        if name == "sext":
            bits = args[1].value
            return self.demand(args[0], mask & width(bits) | (1 << bits - 1 if mask >> bits - 1 else 0))
        if name == "select":
            return self.demand(args[0], 1) | self.demand(args[1], mask) | self.demand(args[2], mask)
        return self.every(args, (1 << 64) - 1)    # (a comparison, a flag of a sum, a helper)

    def every(self, args, mask):
        found = 0
        for arg in args:
            found |= self.demand(arg, mask)
        return found


# ---- the registers a function saves and puts back ----

def verify_saved(function, register, call_writes):
    """Stops where a function does not save 'register' and put it back on every way out, by its own code. It is for
    preserved.VERIFY: called before the analysis takes out what saves it and puts it back, which is not there any
    more when Needs sees the function. 'call_writes' gives what a call may write, as the analysis has it then."""
    def may(statement):
        if isinstance(statement, ir.Effect):
            return False    # (the handlers that may run there save what they use: they are checked like the rest)
        return ("r", register) in call_writes(statement)

    for label in not_put_back(function, register, may):
        raise RuntimeError(f"{function.name}: nothing shows that it puts register {register} back on its way out at "
                           f"{label}")


def not_put_back(function, register, may):
    """The ways out of a function where a part (bits 0-7, 8-15, 16-31) of a register does not hold what it held at
    the start: it follows the parts copied whole, through every way; a call or an effect changes the register
    where 'may' says so."""
    into = {function.entry: {("r", register, part): part for part in PARTS}}
    pending = [function.entry]
    while pending:
        label = pending.pop()
        state = copies(function.blocks[label], into[label], register, may)
        for successor in function.blocks[label].successors():
            old = into.get(successor)
            new = state if old is None else {place: held for place, held in old.items() if state.get(place) == held}
            if new != old:
                into[successor] = new
                pending.append(successor)
    found = []
    for label, state in into.items():
        block = function.blocks[label]
        if block.successors():
            continue
        state = copies(block, state, register, may)
        ends_in = ir.Call(target=block.end.target) if isinstance(block.end, ir.TailCall) else None
        if any(state.get(("r", register, part)) != part for part in PARTS) or ends_in is not None and may(ends_in):
            found.append(label)
    return found


def copies(block, state, register, may):
    """What a block leaves of 'state', {(a place, its part): the part of the register at the start that it holds}."""
    state = dict(state)
    for statement in block.statements:
        if isinstance(statement, (ir.Call, ir.Effect)):
            if may(statement):
                state = {place: held for place, held in state.items() if place[:2] != ("r", register)}
            # (another register may be written as well: what it held is not followed through a call)
            state = {place: held for place, held in state.items() if place[0] != "r" or place[1] == register}
            continue
        if isinstance(statement, ir.SetReg):
            place, parts = ("r", statement.index), PARTS
        elif isinstance(statement, ir.SetTemp):
            place, parts = ("t", statement.temp.name), PARTS
        elif isinstance(statement, ir.SetStack):
            place, parts = ("s", statement.offset), [part for part in PARTS if part & width(statement.bits)]
        else:
            continue
        found = {part: copied(statement.value, part, state) for part in parts}
        for part, held in found.items():
            state.pop((*place, part), None)
            if held is not None:
                state[(*place, part)] = held
    return state


def copied(node, part, state):
    """The part of the register at the start that one part of an expression is, or None."""
    if part & ~width(node.bits):
        return None
    if isinstance(node, ir.Reg):
        return state.get(("r", node.index, part))
    if isinstance(node, ir.Temp):
        return state.get(("t", node.name, part))
    if isinstance(node, ir.Stack):
        return state.get(("s", node.offset, part))
    if isinstance(node, ir.Op):
        if node.name in ("zext", "trunc", "fits"):
            return copied(node.args[0], part, state)
        if node.name == "and" and isinstance(node.args[1], ir.Const) and node.args[1].value & part == part:
            return copied(node.args[0], part, state)
        if node.name == "or":
            for first, second in (node.args, node.args[::-1]):
                if not possible(first) & part:
                    return copied(second, part, state)
    return None


class Code:
    """One function, ready to be gone through backwards."""

    def __init__(self, function):
        self.entry = function.entry
        self.blocks = function.blocks
        self.space = Space()
        self.reader = Reader(self.space)
        self.preserved = 0
        for register in getattr(function, "preserved", ()):
            self.preserved |= register_bits(register)
        self.before = defaultdict(set)
        for label, block in self.blocks.items():
            for successor in block.successors():
                self.before[successor].add(label)
        # the last blocks first
        order, seen = [], set()
        pending = [(function.entry, iter(self.blocks[function.entry].successors()))]
        seen.add(function.entry)
        while pending:
            label, successors = pending[-1]
            following = next((successor for successor in successors if successor not in seen), None)
            if following is None:
                order.append(label)
                pending.pop()
            else:
                seen.add(following)
                pending.append((following, iter(self.blocks[following].successors())))
        self.order = order
        self.place = {label: position for position, label in enumerate(order)}


# ---- the bits that are always zero, or one ----

class Known:
    """{label: {key: (the bits that are zero, the bits that are one)}} where each block starts, on every way there. A
    key is ("r", register), ("f", name), ("s", slot) or ("t", temporary)."""

    def __init__(self, needs, code, start):
        self.needs = needs
        self.code = code
        self.at = {code.entry: dict(start)}
        pending = [code.entry]
        while pending:
            label = pending.pop()
            state = dict(self.at[label])
            block = code.blocks[label]
            stops = False
            for statement in block.statements:
                self.step(statement, state)
                stops = stops or needs.stops(statement)
            for successor in () if stops else block.successors():
                old = self.at.get(successor)
                if old is None:
                    self.at[successor] = dict(state)
                    pending.append(successor)
                    continue
                new = {}
                for key, (zero, one) in old.items():
                    other = state.get(key)
                    if other is not None and (zero & other[0] or one & other[1]):
                        new[key] = zero & other[0], one & other[1]
                if new != old:
                    self.at[successor] = new
                    pending.append(successor)

    def step(self, statement, state):
        if isinstance(statement, ir.SetReg):
            key = "r", statement.index
        elif isinstance(statement, ir.SetFlag):
            key = "f", statement.name
        elif isinstance(statement, ir.SetStack):
            key = "s", statement.offset
        elif isinstance(statement, ir.SetTemp):
            key = "t", statement.temp.name
        else:
            if isinstance(statement, (ir.Call, ir.Effect)):
                may = self.needs.call_may(statement)
                for key, mask in (Space.describe(may) if may else {}).items():
                    if key in state:
                        zero, one = state[key]
                        state[key] = zero & ~mask, one & ~mask
            return
        zero, one = self.of(statement.value, state)
        bits = statement.value.bits
        if bits < 32:
            zero |= FULL & ~width(bits)    # (what is put in a wider place)
        if zero or one:
            state[key] = zero, one
        else:
            state.pop(key, None)

    def of(self, node, state):
        """(the bits known to be zero, the bits known to be one) of an expression, inside its width."""
        whole = width(node.bits)
        if isinstance(node, ir.Const):
            return whole & ~node.value, node.value
        key = {ir.Reg: lambda: ("r", node.index), ir.Flag: lambda: ("f", node.name), ir.Temp: lambda: ("t", node.name),
               ir.Stack: lambda: ("s", node.offset)}.get(type(node))
        if key is not None:
            zero, one = state.get(key(), (0, 0))
            return zero & whole, one & whole
        if isinstance(node, ir.Load) and self.needs.read is not None:
            zero, one = self.of(node.address, state)
            if zero | one == width(node.address.bits):
                value = self.needs.read(one, node.bits // 8)    # (what the program cannot change)
                if value is not None:
                    return whole & ~value, value
        if not isinstance(node, ir.Op):
            return 0, 0
        name, args = node.name, node.args
        if name in ("and", "or", "xor", "add"):
            (zero, one), (other_zero, other_one) = (self.of(arg, state) for arg in args)
            if name == "and":
                return (zero | other_zero) & whole, one & other_one & whole
            if name == "or":
                return zero & other_zero & whole, (one | other_one) & whole
            if name == "xor":
                return (zero & other_zero | one & other_one) & whole, (zero & other_one | one & other_zero) & whole
            first, second = whole & ~zero, whole & ~other_zero
            if not first & second:
                return zero & other_zero, (one | other_one) & whole
            if first == one and second == other_one:
                total = one + other_one & whole
                return whole & ~total, total
            top = whole & ~((1 << max(first.bit_length(), second.bit_length()) + 1) - 1)
            low = ((first | second) & -(first | second)) - 1
            return top | low & whole, 0
        if name == "mul":
            first, second = (width(arg.bits) & ~self.of(arg, state)[0] for arg in args)
            if not first or not second:
                return whole, 0
            top = whole & ~((1 << min(first.bit_length() + second.bit_length(), 64)) - 1)
            return top | ((first & -first) * (second & -second) - 1) & whole, 0
        if name in ("zext", "trunc", "fits"):
            zero, one = self.of(args[0], state)
            return (zero | ~width(args[0].bits)) & whole, one & whole
        if name in ("shl", "shr") and isinstance(args[1], ir.Const):
            count = args[1].value & (63 if node.bits > 32 else 31)
            zero, one = self.of(args[0], state)
            if name == "shl":
                return (zero << count | width(count)) & whole, one << count & whole
            return (zero | ~width(args[0].bits)) >> count & whole, one >> count & whole
        if name == "not":
            zero, one = self.of(args[0], state)
            return one & whole, zero & whole
        if name == "sext":
            bits = args[1].value
            zero, one = (known & width(bits) for known in self.of(args[0], state))
            above, sign = whole & ~width(bits), 1 << bits - 1
            return zero | (above if zero & sign else 0), one | (above if one & sign else 0)
        return 0, 0


class Needs:
    """The needs of a program's functions. 'flow' gives call_targets, boundaries, scratch, context (the registers every
    function shares, as their parts) and interrupt_handlers; 'interrupts' the effects an interrupt can come at;
    'read(address, bytes)', what is at an address that nothing writes (the program's), or None.
    'settled' are the needs that the program's own settings show, by hand, not to matter: {(entry, register): the
    bits}, with the reason beside them there. They are taken out of that function's needs, and so of everything
    that calls it. One that the function does not have, or has fewer bits of, is out of date: unused() says so."""

    def __init__(self, functions, flow, interrupts, read=None, settled=None):
        self.flow = flow
        self.read = read
        self.settled = dict(settled or {})
        self.settled_bits = {}    # entry -> those bits
        for (entry, register), mask in self.settled.items():
            self.settled_bits[entry] = self.settled_bits.get(entry, 0) | register_bits(register, mask)
        self.settled_found = Counter()
        self.interrupts = frozenset(interrupts)
        self.context = 0
        for variable in flow.context:
            self.context |= register_bits(variable[1])
        # what a call through a slot and an interrupt need: every context register's bits, unless the caller
        # sets them (context_masks.py) before anything is asked
        self.slot_need = self.interrupt_need = self.context
        self.handlers = [entry for entry in flow.interrupt_handlers if entry in functions]
        self.boundary_ends = self.scratch = 0
        for register, mask in flow.scratch.items():
            self.boundary_ends |= register_bits(register, mask)
            self.scratch |= register_bits(register)
        self.functions = functions
        self.kept = []
        self.code = {entry: Code(function) for entry, function in functions.items()}
        self.targets = {}        # id(call) -> its functions (the calls are the functions', which stay)
        self.ways = {}           # a call's return address -> the one way through its function that it takes
        self.real = {}           # ... and that way -> the function
        self.find_callers()
        self.written()
        if read is not None and self.find_ways():
            self.find_callers()
            self.written()
        self.found = {}          # (entry, part or 0) -> its needs
        self.asked = defaultdict(set)    # (entry, part) -> those that use it
        self.evaluated = 0
        self.rank = self.ranks()
        self.pending, self.waiting = [], set()

    def find_callers(self):
        self.callers = defaultdict(set)
        for entry, code in self.code.items():
            for block in code.blocks.values():
                for statement in block.statements + [block.end]:
                    for target in self.targets_of(statement):
                        self.callers[target].add(entry)

    def targets_of(self, statement):
        """The functions (or the ways through one: 'real' says whose) that a call or a tail call runs."""
        if isinstance(statement, ir.TailCall):
            found = (statement.target,)
        elif isinstance(statement, ir.Call) and statement.return_address in self.ways:
            found = (self.ways[statement.return_address],)
        elif isinstance(statement, ir.Call) and statement.slot is None:
            key = id(statement)
            found = self.targets.get(key)
            if found is None:
                found = self.targets[key] = tuple(sorted(self.flow.call_targets(statement)))
        else:
            return ()
        return tuple(target for target in found if target in self.code)

    def ranks(self):
        """Each function's place, its callees before it as far as the recursion lets them be."""
        rank, seen = {}, set()
        for start in self.code:
            if start in seen:
                continue
            seen.add(start)
            pending = [(start, iter(self.callees(start)))]
            while pending:
                entry, callees = pending[-1]
                following = next((callee for callee in callees if callee not in seen), None)
                if following is None:
                    rank[entry] = len(rank)
                    pending.pop()
                else:
                    seen.add(following)
                    pending.append((following, iter(self.callees(following))))
        return rank

    def callees(self, entry):
        found = set()
        for block in self.code[entry].blocks.values():
            for statement in block.statements + [block.end]:
                found |= set(self.targets_of(statement))
        return sorted(found)

    # ---- the calls whose constants choose one way through their function ----

    def find_ways(self):
        """Gives each call of a function that calls one of several by its inputs (a system call, by its number) the
        way through it that the constants the caller gives it choose, where they choose one everywhere that call is
        (the same instruction can be in several functions). Such a way is a function of its own here, with a number
        below 0. Returns how many calls have one."""
        choosers = {}
        for entry, code in self.code.items():
            calls = [statement for block in code.blocks.values() for statement in block.statements
                     if isinstance(statement, ir.Call) and statement.address is not None
                     and len(self.targets_of(statement)) > 1]
            if calls:
                choosers[entry] = calls
        found = defaultdict(set)    # a call's return address -> {(its function, the constants)}, None for none
        for entry in sorted({caller for chooser in choosers for caller in self.callers[chooser]}):
            code = self.code[entry]
            known = Known(self, code, {})
            for label, state in known.at.items():
                state = dict(state)
                for statement in code.blocks[label].statements:
                    if isinstance(statement, ir.Call) and statement.target is not None and statement.return_address:
                        target = statement.target & 0xFFFFFF
                        if target in choosers:
                            given = tuple(sorted((key, bits) for key, bits in state.items() if key[0] == "r"))
                            found[statement.return_address].add((target, given))
                    known.step(statement, state)
        chosen = {}    # (a function, the functions its calls run) -> its way
        for address, calls in sorted(found.items()):
            ways = {(target, self.chosen(target, choosers[target], dict(given))) for target, given in calls}
            if len(ways) != 1:
                continue
            target, calls_run = next(iter(ways))
            if calls_run is None:
                continue
            if (target, calls_run) not in chosen:
                way = chosen[target, calls_run] = -1 - len(chosen)
                self.real[way] = target
                self.code[way] = self.one_way(way, target, dict(calls_run))
            self.ways[address] = chosen[target, calls_run]
        return len(self.ways)

    def chosen(self, entry, calls, given):
        """((the place of a call, the function it runs), ...) for a function's calls of one of several, where what it is
        given chooses one for each of them, or None."""
        code = self.code[entry]
        known = Known(self, code, given)
        found = []
        for label, block in code.blocks.items():
            state = dict(known.at.get(label, {}))
            for position, statement in enumerate(block.statements):
                if any(statement is call for call in calls) and label in known.at:
                    zero, one = known.of(statement.address, state)
                    if zero | one != width(statement.address.bits) or one & 0xFFFFFF not in self.targets_of(statement):
                        return None
                    found.append(((label, position), one & 0xFFFFFF))
                known.step(statement, state)
        return tuple(sorted(found, key=str)) or None

    def one_way(self, way, entry, runs):
        function = copy.copy(self.functions[entry])
        function.blocks = {}
        for label, block in self.functions[entry].blocks.items():
            other = function.blocks[label] = copy.copy(block)
            other.statements = list(block.statements)
            for position, statement in enumerate(block.statements):
                if (label, position) in runs:
                    call = other.statements[position] = copy.copy(statement)
                    self.targets[id(call)] = (runs[label, position],)
                    self.kept.append(call)    # (so that its id is never another's)
        code = Code(function)
        code.way = way
        return code

    # ---- what each function may write, and what it always writes ----

    def written(self):
        self.may = dict.fromkeys(self.code, 0)
        self.always = dict.fromkeys(self.code, SHARED)
        own = {}    # entry -> the bits its assignments write, and what a call through a slot may
        interrupted = set()
        for entry, code in self.code.items():
            found = 0
            for block in code.blocks.values():
                for statement in block.statements:
                    found |= self.assigned(statement)
                    if isinstance(statement, ir.Effect) and statement.name in self.interrupts:
                        interrupted.add(entry)
                    if isinstance(statement, ir.Call) and statement.slot is not None:
                        found |= self.context
            own[entry] = found
        pending = set(self.code)
        while pending:
            entry = pending.pop()
            found = own[entry]
            for callee in self.callees(entry):
                found |= self.may[callee]
            if entry in interrupted:
                found |= self.context & self.union(self.may, self.handlers)
            found &= ~self.code[entry].preserved
            if found != self.may[entry]:
                self.may[entry] = found
                pending |= self.callers[entry]
                if entry in self.handlers:
                    pending |= interrupted
        self.never = self.never_return()
        pending = set(self.code)
        while pending:
            entry = pending.pop()
            found = self.always_of(entry) & ~self.code[entry].preserved
            if found != self.always[entry]:
                self.always[entry] = found
                pending |= self.callers[entry]

    @staticmethod
    def assigned(statement):
        if isinstance(statement, ir.SetReg):
            return register_bits(statement.index, FULL & ~kept_bits(statement))
        if isinstance(statement, ir.SetFlag):
            return 1 << Space.flag(statement.name)
        return 0

    def never_return(self):
        """The functions that never come back: no way through one ends it, but for calls of others like it."""
        back = set()
        pending = set(self.code)
        while pending:
            entry = pending.pop()
            if entry in back:
                continue
            code = self.code[entry]
            seen, ways = {code.entry}, [code.entry]
            while ways:
                block = code.blocks[ways.pop()]
                if not all(self.comes_back(statement, back) for statement in block.statements + [block.end]):
                    continue
                if not block.successors():
                    back.add(entry)
                    pending |= self.callers[entry]
                    break
                for successor in block.successors():
                    if successor not in seen:
                        seen.add(successor)
                        ways.append(successor)
        return set(self.code) - back

    def comes_back(self, statement, back):
        targets = self.targets_of(statement)
        return not targets or any(target in back for target in targets)

    def stops(self, statement):
        """Whether nothing runs after a call: every function it may call never comes back."""
        targets = self.targets_of(statement)
        return bool(targets) and all(target in self.never for target in targets)

    def always_of(self, entry):
        code = self.code[entry]
        into = {code.entry: 0}
        pending = [code.entry]
        ends = None
        while pending:
            label = pending.pop()
            block = code.blocks[label]
            state = into[label]
            for statement in block.statements:
                if isinstance(statement, ir.Call):
                    state |= self.call_always(statement)
                else:
                    state |= self.assigned(statement)
            for successor in block.successors():
                old = into.get(successor)
                new = state if old is None else old & state
                if new != old:
                    into[successor] = new
                    pending.append(successor)
        for label in into:
            block = code.blocks[label]
            if block.successors():
                continue
            state = into[label]
            for statement in block.statements + [block.end]:
                state |= self.call_always(statement) if isinstance(statement, (ir.Call, ir.TailCall)) \
                    else self.assigned(statement)
            ends = state if ends is None else ends & state
        return SHARED if ends is None else ends

    def call_always(self, statement):
        targets = self.targets_of(statement)
        if not targets:
            return 0
        found = SHARED
        for target in targets:
            found &= self.always[target]
        return found

    def call_may(self, statement):
        """What a call or an effect may write."""
        if isinstance(statement, ir.Effect):
            if statement.name in self.interrupts:
                return self.context & self.union(self.may, self.handlers)
            return 0
        if isinstance(statement, ir.Call) and statement.slot is not None:
            return self.context
        return self.union(self.may, self.targets_of(statement))

    @staticmethod
    def union(sets, keys):
        found = 0
        for key in keys:
            found |= sets[key]
        return found

    # ---- the needs ----

    def need(self, entry, part=0):
        """The bits function 'entry' needs where it starts for what it does, and for 'part' of what it hands back."""
        key = entry, part
        if key not in self.found:
            self.ask(key)
            self.settle()
        return self.found[key]

    def ask(self, key):
        if key not in self.found:
            self.found[key] = 0
            self.queue(key)

    def queue(self, key):
        if key not in self.waiting:
            self.waiting.add(key)
            heapq.heappush(self.pending, (self.rank[key[0]], key))

    def settle(self):
        while self.pending:
            _, key = heapq.heappop(self.pending)
            self.waiting.discard(key)
            self.evaluated += 1
            entry, part = key

            def look(target, wanted, key=key):
                other = target, wanted
                self.ask(other)
                self.asked[other].add(key)
                return self.found[other]

            new = self.unsettled(entry, self.live(entry, part, look)[self.code[entry].entry] & SHARED)
            old = self.found[key]
            if new != old:
                if old & ~new:
                    raise RuntimeError(f"needs.py: {entry:06X}: what it needs went down")
                self.found[key] = new
                for other in self.asked[key]:
                    self.queue(other)

    def unsettled(self, entry, needed):
        real = self.real.get(entry, entry)
        bits = self.settled_bits.get(real, 0)
        if bits:
            self.settled_found[real] |= needed & bits
        return needed & ~bits

    def unused(self):
        """[(entry, register, the bits)] of 'settled' that no function's needs have (after every need is worked out)."""
        found = []
        for (entry, register), mask in sorted(self.settled.items()):
            left = mask & ~(self.settled_found[entry] >> 32 * register)
            if entry not in self.code or left:
                found.append((entry, register, left))
        return found

    def targets_need(self, targets, after, look):
        found = 0
        for target in targets:
            found |= look(target, 0)
            for part in granules(after & self.may[target]):
                found |= look(target, part)
        return found

    def call_need(self, statement, after, look=None):
        """What a call, a tail call or an effect needs, given what is live after it: its functions' needs (not the
        address it goes to, nor an effect's arguments)."""
        if isinstance(statement, ir.Effect):
            return self.interrupt_need if statement.name in self.interrupts else 0
        if isinstance(statement, ir.Call) and statement.slot is not None:
            return self.slot_need
        return self.targets_need(self.targets_of(statement), after & SHARED, look or self.need)

    def back(self, code, statement, live, look):
        """What is live before a statement, from what is live after it."""
        reader = code.reader
        if isinstance(statement, ir.SetReg):
            at = 32 * statement.index
            wanted = live >> at & FULL
            if not wanted:
                return live
            return live & ~(FULL << at) | reader.demand(statement.value, wanted)
        if isinstance(statement, ir.SetTemp):
            at = code.space.local(("t", statement.temp.name))
            wanted = live >> at & FULL
            if not wanted:
                return live
            if statement.temp.bits > 32:
                wanted = width(statement.temp.bits)
            return live & ~(FULL << at) | reader.demand(statement.value, wanted)
        if isinstance(statement, ir.SetFlag):
            at = Space.flag(statement.name)
            return live & ~(1 << at) | reader.demand(statement.value, 1) if live >> at & 1 else live
        if isinstance(statement, ir.SetStack):
            at = code.space.local(("s", statement.offset))
            written = width(statement.bits)
            wanted = live >> at & written
            return live & ~(written << at) | reader.demand(statement.value, wanted) if wanted else live
        if isinstance(statement, ir.Store):
            return live | reader.demand(statement.address, ADDRESS) | reader.demand(statement.value, width(statement.bits))
        if isinstance(statement, ir.Call):
            need = self.call_need(statement, live, look)
            live = live & ~self.call_always(statement) | need
            return live if statement.address is None else live | reader.demand(statement.address, FULL)
        if isinstance(statement, ir.Effect):
            return live | self.call_need(statement, live, look) | reader.every(statement.args, (1 << 64) - 1)
        raise RuntimeError(f"needs.py: {statement!r}")

    def end_back(self, code, block, into, exit_live, look):
        """What is live before a block's end."""
        end, live = block.end, 0
        for successor in block.successors():
            live |= into.get(successor, 0)
        if isinstance(end, ir.TailCall):
            return exit_live & ~self.call_always(end) | self.call_need(end, exit_live, look)
        if isinstance(end, (ir.Return, ir.InterruptReturn)):
            live |= exit_live
        for expression in ir.statement_expressions(end):
            live |= code.reader.demand(expression, (1 << 64) - 1)
        return live

    def live(self, entry, exit_live, look=None, code=None):
        """{label: what is live where the block starts}, with 'exit_live' where the function ends ('code': another
        version of the function, the cleaned one)."""
        code = code or self.code[entry]
        look = look or self.need
        exit_live &= ~code.preserved
        into = {}
        pending = [(position, label) for position, label in enumerate(code.order)]
        waiting = set(code.order)
        while pending:
            _, label = heapq.heappop(pending)
            waiting.discard(label)
            block = code.blocks[label]
            live = self.end_back(code, block, into, exit_live, look)
            for statement in reversed(block.statements):
                live = self.back(code, statement, live, look)
            if into.get(label) != live:
                into[label] = live
                for other in code.before[label]:
                    if other not in waiting and other in code.place:
                        waiting.add(other)
                        heapq.heappush(pending, (code.place[other], other))
        return into

    # ---- what is live where each function ends ----

    def ends(self):
        """{entry: what is live where it ends}: what its callers need after it, on every way on, and for the
        functions that something else runs, what that may read."""
        found = dict.fromkeys(self.code, 0)
        for entry in self.flow.boundaries:
            if entry in found:
                found[entry] = self.boundary_ends
        for entry in self.handlers:
            # (the scratch ones are kept for the code it interrupts by what runs the handler)
            found[entry] |= self.context & ~self.scratch
        pending = [(-self.rank[entry], entry) for entry in self.code]
        heapq.heapify(pending)
        waiting = set(self.code)
        while pending:
            _, entry = heapq.heappop(pending)
            waiting.discard(entry)
            code = self.code[entry]
            into = self.live(entry, found[entry])
            for block in code.blocks.values():
                live = self.end_back(code, block, into, found[entry] & ~code.preserved, self.need)
                reached = [(block.end, found[entry] & ~code.preserved)] if isinstance(block.end, ir.TailCall) else []
                for statement in reversed(block.statements):
                    if isinstance(statement, ir.Call):
                        reached.append((statement, live))
                    live = self.back(code, statement, live, self.need)
                for statement, after in reached:
                    for way in self.targets_of(statement):
                        for target in {way, self.real.get(way, way)}:
                            new = after & SHARED & ~found[target]
                            if new:
                                found[target] |= new
                                if target not in waiting:
                                    waiting.add(target)
                                    heapq.heappush(pending, (-self.rank[target], target))
        return found
