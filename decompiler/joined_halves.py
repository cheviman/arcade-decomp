# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        joined_halves.py
Description: the two bytes of a 16-bit value that a function keeps in two variables, one variable again
Version:     0.1.0
Created:     29-12-2026
Modified:    29-12-2026
Author:      Sebastian Toyos

z80/pairs.py makes the bytes of a register pair variables of their own in a function that uses them apart, everywhere
in it: a place it loads, tests and stores whole is then two variables that go together, "a = (uint8_t)(speed >> 8); b =
(uint8_t)speed; ... ((uint32_t)a << 8) | b". The same goes for the two bytes of a stack slot, where the frame is kept
a byte at a time (saved_object_high, saved_object_low).

Here, once the cleanup has left what the function really does, the writes of the two bytes that some read of the value
connects are looked at together (a web of the pair): where each write of one byte has the other's beside it (or only
clears, sets or turns constant bits of it), they are one write of the pair and the reads are of the pair, or of one of
its bytes. The rest of the function keeps its two variables. A web of two bytes symbols.txt names as two things (a
state and its wait) stays as it is, unless the function only ever takes them out of a word and puts them back in one.

Where only the high byte got a variable of its own and the whole value is still in its register, the two put together are
that register (Copy).
"""
import copy
import re

from decompiler import dataflow
from v60 import ir
from z80 import pairs

HIGH, LOW = 1, 0
ENTRY = "entry"
OWN_SLOTS = -0x40000    # (where the slots of a value's own are, away from the frame's and from pairs.BYTE_SLOTS)
BITWISE = {"and", "or", "xor"}


def place_of(node):
    """The byte variable a node reads: ("r", register) or ("s", offset), or None"""
    if isinstance(node, ir.Reg):
        return ("r", node.index)
    if isinstance(node, ir.Stack) and node.bits == 8:
        return ("s", node.offset)
    return None


def written_place(statement):
    if isinstance(statement, ir.SetReg):
        return ("r", statement.index)
    if isinstance(statement, ir.SetStack):
        return ("s", statement.offset)
    return None


class Pair:
    """The two byte variables of a value, and the variable that holds it whole"""

    def __init__(self, high, low, whole):
        self.places = {high: HIGH, low: LOW}
        self.whole = whole    # ("r", register) or ("s", offset)

    def key(self):
        return self.whole, tuple(self.places)

    def value(self):
        return ir.Reg(self.whole[1], 16) if self.whole[0] == "r" else ir.Stack(self.whole[1], 16)

    def write(self, value, origin):
        found = ir.SetReg(self.whole[1], value) if self.whole[0] == "r" else ir.SetStack(self.whole[1], value, 16)
        found.origin = origin
        return found

    def together(self, node):
        """The bits of the pair that are kept where 'node' is its two bytes put together ("(high << 8) | low": all of
        them; "((high & 0x7F) << 8) | low": 0x7FFF), or None"""
        if not (isinstance(node, ir.Op) and node.name == "or" and node.bits == 16):
            return None
        for shifted, low in (node.args, tuple(reversed(node.args))):
            if isinstance(shifted, ir.Op) and shifted.name == "shl" and isinstance(shifted.args[1], ir.Const) \
                    and shifted.args[1].value == 8:
                high_kept, low_kept = self.kept(shifted.args[0], HIGH), self.kept(low, LOW)
                if high_kept is not None and low_kept is not None:
                    return high_kept << 8 | low_kept
        return None

    def kept(self, node, part):
        """The bits kept of one of the bytes, widened, where 'node' is that, or None"""
        bits = 0xFF
        while isinstance(node, ir.Op):
            if node.name == "and" and isinstance(node.args[1], ir.Const):
                bits &= node.args[1].value
            elif node.name != "zext":
                return None
            node = node.args[0]
        return bits if self.places.get(place_of(node)) == part else None


def pairs_of(function, registers):
    """The pairs of byte variables the function puts together: of registers ({whole: (high, low)}), and of stack slots one
    after the other"""
    found = {}
    for block in function.blocks.values():
        for statement in block.statements + [block.end]:
            for expression in ir.statement_expressions(statement):
                for node in ir.walk(expression):
                    halves = pairs.halves(node)
                    if halves is None:
                        continue
                    high, low = (place_of(byte) for byte in halves)
                    if high is None or low is None:
                        continue
                    for whole, (one, other) in registers.items():
                        if (high, low) == (("r", one), ("r", other)):
                            found[high, low] = Pair(high, low, ("r", whole))
                    if high[0] == low[0] == "s" and (low[1] == high[1] + 1 or
                                                     low[1] == high[1] - 1 and low[1] < pairs.BYTE_SLOTS // 2):
                        # (pairs.split_slots keeps the low byte first)
                        found[high, low] = Pair(high, low, ("s", min(high[1], low[1])))
    return list(found.values())


def own_bits(statement, pair):
    """The write of the pair that a write of one byte is when it only clears, sets or turns constant bits of it, or None"""
    place = written_place(statement)
    value = statement.value
    if isinstance(value, ir.Op) and value.name in BITWISE and place_of(value.args[0]) == place \
            and isinstance(value.args[1], ir.Const):
        bits = value.args[1].value & 0xFF
        if pair.places[place] == HIGH:
            bits <<= 8
        if value.name == "and":
            bits |= 0xFF if pair.places[place] == HIGH else 0xFF00
        return ir.op(value.name, (pair.value(), ir.const(bits, 16)), 16)
    return None


def word_of(high, low):
    """(the 16-bit value of the two bytes, True if they were taken out of one)"""
    word = pairs.word_of_byte(high, HIGH)
    if word is not None:
        if word == pairs.word_of_byte(low, LOW):
            return word, True
        if isinstance(word, ir.Op) and word.name == "trunc" and low == ir.trunc(word.args[0], 8):
            return word, True    # (the 16 bits of a wider value: a place without its fraction)
    if isinstance(high, ir.Const) and isinstance(low, ir.Const):
        return ir.const((high.value & 0xFF) << 8 | low.value & 0xFF, 16), False
    return ir.op("or", (ir.op("shl", (ir.zext(high, 16), ir.const(8, 16)), 16), ir.zext(low, 16)), 16), False


def place_in(block, statement):
    return next(index for index, item in enumerate(block.statements) if item is statement)


def fixed(value):
    """True for a value nothing that runs in between can change"""
    return isinstance(value, ir.Const)


def touches(statement, pair, flow):
    """True if the statement reads or writes either byte of the pair"""
    if written_place(statement) in pair.places:
        return True
    if any(place_of(node) in pair.places for expression in ir.statement_expressions(statement)
           for node in ir.walk(expression)):
        return True
    return any(variable[:2] in pair.places for variable in others_reads(statement, flow))


def others_reads(statement, flow):
    """What a statement reads that its expressions do not say: what it calls takes it"""
    if isinstance(statement, ir.Call):
        return flow.call_effect(statement)[0]
    if isinstance(statement, ir.Effect):
        return flow.effect(statement)[0]
    if isinstance(statement, ir.TailCall):
        return flow.combine([statement.target])[0]
    return ()


class Web:
    def __init__(self):
        self.writes, self.together, self.alone, self.broken = set(), 0, 0, False


class Joiner:
    def __init__(self, flow, function, results, pair):
        self.flow, self.function, self.results, self.pair = flow, function, results, pair
        self.parent = {}
        self.statements = {}    # id -> the write
        self.at = {}            # id(statement) -> {place: the writes that reach it}

    def find(self, key):
        while self.parent.setdefault(key, key) != key:
            key = self.parent[key]
        return key

    def reach(self):
        """The writes of the two bytes that reach each statement"""
        start = {self.function.entry: {place: frozenset([ENTRY]) for place in self.pair.places}}
        waiting = [self.function.entry]
        while waiting:
            label = waiting.pop()
            state, block = dict(start[label]), self.function.blocks[label]
            for statement in block.statements:
                self.at[id(statement)] = dict(state)
                place = written_place(statement)
                if place in state:
                    self.statements[id(statement)] = statement
                    state[place] = frozenset([id(statement)])
                elif isinstance(statement, (ir.Call, ir.Effect)):
                    effect = self.flow.call_effect if isinstance(statement, ir.Call) else self.flow.effect
                    for variable in effect(statement)[1]:
                        if variable[:2] in state:
                            state[variable[:2]] = frozenset([ENTRY])    # (not one of ours)
            self.at[id(block.end)] = state
            for successor in block.successors():
                old = start.get(successor)
                new = state if old is None else {place: old[place] | state[place] for place in state}
                if new != old:
                    start[successor] = dict(new)
                    waiting.append(successor)
        return start

    def reads(self, statement):
        """(times the pair is read whole, {place: times it is read alone}) in a statement's expressions"""
        whole, alone = 0, {}
        stack = list(ir.statement_expressions(statement))
        while stack:
            node = stack.pop()
            if self.pair.together(node) is not None:
                whole += 1
                continue
            place = place_of(node)
            if place in self.pair.places:
                alone[place] = alone.get(place, 0) + 1
            stack.extend(ir.children(node))
        return whole, alone

    def webs(self):
        """The webs of the two bytes: {key: Web}, and what each statement reads of which web"""
        reached = self.reach()
        read = []
        for label in reached:
            block = self.function.blocks[label]
            for statement in block.statements + [block.end]:
                at = self.at[id(statement)]
                whole, alone = self.reads(statement)
                own = id(statement) in self.statements and own_bits(statement, self.pair) is not None
                if whole:
                    read.append((frozenset().union(*at.values()), whole, 0, False))
                for place, times in alone.items():
                    # (a write that only changes bits of its byte goes with the other byte's writes too)
                    writes = at[place] | {id(statement)} if own else at[place]
                    read.append((frozenset().union(writes, *at.values()) if own else writes, 0, 0 if own else times,
                                 False))
                taken = {variable[:2] for variable in others_reads(statement, self.flow)}
                if isinstance(statement, (ir.Return, ir.InterruptReturn, ir.TailCall)):
                    taken |= set(self.results)
                for place in taken & set(self.pair.places):
                    read.append((at[place], 0, 0, True))
        for writes, _, _, _ in read:
            first = min(writes, key=str)
            for write in writes:
                self.parent[self.find(write)] = self.find(first)
        webs = {}
        for key in list(self.statements) + ([ENTRY] if ENTRY in self.parent else []):
            web = webs.setdefault(self.find(key), Web())
            web.writes.add(key)
            web.broken |= key == ENTRY
        for writes, whole, alone, broken in read:
            web = webs[self.find(next(iter(writes)))]
            web.together += whole
            web.alone += alone
            web.broken |= broken
        return webs

    def partners(self, web):
        """[(block, first, second)] of the web's writes two by two, or None where one has no other beside it"""
        found = []
        for block in self.function.blocks.values():
            open_one = None
            for statement in block.statements:
                if id(statement) not in web.writes:
                    if open_one is not None and (touches(statement, self.pair, self.flow)):
                        return None
                    continue
                if own_bits(statement, self.pair) is not None:
                    if open_one is not None:
                        return None
                    continue
                if open_one is None:
                    open_one = statement
                    continue
                if written_place(statement) == written_place(open_one):
                    return None
                if any(place_of(node) in self.pair.places for value in (open_one.value, statement.value)
                       for node in ir.walk(value)):
                    return None
                near = place_in(block, statement) - place_in(block, open_one) == 1
                if not near and not fixed(open_one.value) and not fixed(statement.value):
                    return None
                found.append((block, open_one, statement))
                open_one = None
            if open_one is not None:
                return None
        return found


def left_alone(statement, part):
    """True where a write of a register only clears, sets or turns constant bits of it, none of them in the part"""
    value = statement.value
    if not (isinstance(value, ir.Op) and value.name in BITWISE and isinstance(value.args[0], ir.Reg)
            and value.args[0].index == statement.index and isinstance(value.args[1], ir.Const)):
        return False
    return value.args[1].value >> 8 * part & 0xFF == (0xFF if value.name == "and" else 0)


def whole_reads(flow, function, results, register):
    """{(id of a statement, part): the writes of the whole register's part that reach it}, for the statements that read it"""
    parts = (LOW, HIGH)
    start = {function.entry: {part: frozenset([ENTRY]) for part in parts}}
    waiting, found = [function.entry], {}
    while waiting:
        label = waiting.pop()
        state, block = dict(start[label]), function.blocks[label]
        for statement in block.statements + [block.end]:
            named = any(isinstance(node, ir.Reg) and node.index == register
                        for expression in ir.statement_expressions(statement) for node in ir.walk(expression))
            taken = {variable[2] for variable in others_reads(statement, flow) if variable[:2] == ("r", register)}
            if isinstance(statement, (ir.Return, ir.InterruptReturn, ir.TailCall)) and ("r", register) in results:
                taken |= set(parts)
            for part in parts:
                if named or part in taken:
                    found[id(statement), part] = state[part]
            if isinstance(statement, ir.SetReg) and statement.index == register:
                if isinstance(statement.value, ir.Reg) and statement.value.index == register:
                    continue
                for part in parts:
                    if part in dataflow.partial_write(statement)[0] and not left_alone(statement, part):
                        state[part] = frozenset([id(statement)])
            elif isinstance(statement, (ir.Call, ir.Effect)):
                _, written, always = (flow.call_effect if isinstance(statement, ir.Call) else flow.effect)(statement)
                for part in parts:
                    if ("r", register, part) in always:
                        state[part] = frozenset([id(statement)])
                    elif ("r", register, part) in written:
                        state[part] |= {id(statement)}
        for successor in block.successors():
            old = start.get(successor)
            new = state if old is None else {part: old[part] | state[part] for part in parts}
            if new != old:
                start[successor] = dict(new)
                waiting.append(successor)
    return found


STEM = re.compile(r"^(\w+?)_high(_\d+)?$")


def stem(high, low):
    """The name of the value two names say are the halves of (speed_high, speed_low), or None"""
    found = STEM.match(high or "")
    if found and low == f"{found[1]}_low{found[2] or ''}":
        return found[1] + (found[2] or "")
    return None


def wanted(web, partners, names):
    """Whether a web reads better as one variable, by what its writes are and the names its bytes have"""
    if not web.together or not partners:
        return False
    from_words = sum(word_of(*in_order(first, second, names.pair))[1] for _, first, second in partners)
    named = [names(first, second) for _, first, second in partners]
    if any(high or low for high, low in named) and not any(stem(high, low) for high, low in named):
        return not web.alone and from_words == len(partners)
    return web.alone <= web.together + 1


def in_order(first, second, pair):
    return (first.value, second.value) if pair.places[written_place(first)] == HIGH else (second.value, first.value)


class Names:
    """What symbols.txt calls the two bytes at their writes"""

    def __init__(self, given, pair):
        self.given, self.pair = given, pair

    def key(self, statement):
        kind, index = written_place(statement)
        return getattr(statement, "origin", None), f"r{index}" if kind == "r" else f"s{-index:X}"

    def __call__(self, first, second):
        one, other = (self.given.get(self.key(statement)) for statement in (first, second))
        return (one, other) if self.pair.places[written_place(first)] == HIGH else (other, one)


def join(flow, function, results, registers, given):
    """The webs of the function that read better whole, made one variable, in place. 'registers': {a pair's register: (its
    high byte's, its low byte's)}; 'given': {(address, "rN" or "sN"): the name symbols.txt gives what it writes}. Returns
    [(address, "rN" or "sN", the name of the whole value or None, True if a call left it whole)] of the writes that are
    now of both bytes"""
    passed_over, done, own_slots = set(), [], 0
    for whole, (high, _) in registers.items():
        done += Copy(flow, function, whole, high, given).put_back()
    while True:
        # (joining one pair may leave no use of it: the ones that stay keep their order)
        pair = next((item for item in pairs_of(function, registers) if item.key() not in passed_over), None)
        if pair is None:
            return done
        joiner = Joiner(flow, function, results, pair)
        names = Names(given, pair)
        chosen = choose(function, joiner, names, passed_over)
        if not chosen:
            passed_over.add(pair.key())
            continue
        if pair.whole[0] == "s" and set(joiner.statements) != chosen[0][0].writes:
            # the bytes hold something else at other times: each whole value gets a slot of its own
            del chosen[1:]
            own_slots += 1
            pair.whole = ("s", OWN_SLOTS * own_slots + pair.whole[1])
        before = copy.deepcopy(function.blocks)
        found, clash = replace(flow, function, results, pair, joiner, chosen, names)
        if clash is None:
            done += found
            if pair.whole[0] == "r":
                passed_over.add(pair.key())
            else:
                # (the registers a slot was kept from may be read together now)
                passed_over -= {key for key in passed_over if key[0] in {("r", whole) for whole in registers}}
        else:
            # the whole variable holds something else where this web would be in it: again, without it
            function.blocks = before
            passed_over.add(clash)


def standing(new_of, at, pair, part):
    """The writes of the whole variable that stand, for a part of it, for the writes of its byte that reach a statement"""
    place = next(place for place, item in pair.places.items() if item == part)
    return frozenset().union(*(new_of[key][part] for key in at[place] if key in new_of))


def web_key(web, joiner):
    """What a web is told by from one try to the next, whose statements are others"""
    return tuple(sorted((str(getattr(joiner.statements[key], "origin", None)), str(written_place(joiner.statements[key])))
                        for key in web.writes))


class Copy:
    """A register that holds the high byte of another one, which still holds the whole value (D and A, where the function
    looks at A alone): where every way to a place leaves them so, "(a << 8) | (d & 0xFF)" is d"""

    def __init__(self, flow, function, whole, high, given):
        self.flow, self.function, self.whole, self.high, self.given = flow, function, whole, high, given
        self.writes = {}    # (the ids of the two writes) -> them

    def pair_of(self, byte, word):
        self.writes[id(byte), id(word)] = byte, word
        return frozenset([(id(byte), id(word))])

    def step(self, statement, state):
        """(the writes that made the byte the whole's, or None; the values the two hold) after a statement"""
        same, word, byte = state
        if isinstance(statement, ir.SetTemp):
            used = [value is not None and statement.temp in ir.walk(value[0]) for value in (word, byte)]
            return same, None if used[0] else word, None if used[1] else byte
        if isinstance(statement, ir.SetReg) and statement.index == self.whole:
            if dataflow.partial_write(statement)[0] == {LOW} or left_alone(statement, HIGH):
                return same, None, byte
            word = (statement.value, statement) if plain(statement.value) else None
            same = self.pair_of(byte[1], statement) if word and byte and byte[0] == word[0] else None
            return same, word, byte
        if isinstance(statement, ir.SetReg) and statement.index == self.high:
            value = pairs.word_of_byte(statement.value, HIGH)
            byte = (value, statement) if value is not None and plain(value) else None
            same = None
            if byte and word and byte[0] == word[0]:
                same = self.pair_of(statement, word[1])
            return same, word, byte
        if isinstance(statement, (ir.Call, ir.Effect)):
            written = (self.flow.call_effect if isinstance(statement, ir.Call) else self.flow.effect)(statement)[1]
            if any(variable[:2] == ("r", self.high) or variable == ("r", self.whole, HIGH) for variable in written):
                return None, None, None
        return state

    def bits(self, node):
        """The bits kept of the value where 'node' puts the byte and the rest of the whole register together, or None"""
        if not (isinstance(node, ir.Op) and node.name == "or" and node.bits == 16):
            return None
        for shifted, low in (node.args, tuple(reversed(node.args))):
            if not (isinstance(shifted, ir.Op) and shifted.name == "shl" and isinstance(shifted.args[1], ir.Const)
                    and shifted.args[1].value == 8 and isinstance(shifted.args[0], ir.Op)
                    and shifted.args[0].name == "zext" and place_of(shifted.args[0].args[0]) == ("r", self.high)):
                continue
            kept = 0xFFFF
            while isinstance(low, ir.Op) and (low.name in ("zext", "trunc") or
                                              low.name == "and" and isinstance(low.args[1], ir.Const)):
                kept &= low.args[1].value if low.name == "and" else ir.MASKS[min(low.bits, low.args[0].bits)]
                low = low.args[0]
            if low == ir.Reg(self.whole, 16) and not kept & 0xFF00:
                return 0xFF00 | kept
        return None

    def name(self, byte, word):
        """(True if the two writes are of one value by what symbols.txt calls them, its name or None)"""
        high = self.given.get((getattr(byte, "origin", None), f"r{self.high}"))
        low = self.given.get((getattr(word, "origin", None), f"r{self.whole}"))
        if high is None:
            return True, None
        found = stem(high, low) or STEM.match(high) and (low is None or not low.endswith("_low")) and (
            low or STEM.match(high)[1])
        return bool(found), found or None

    def put_back(self):
        start, waiting = {self.function.entry: (None, None, None)}, [self.function.entry]
        while waiting:
            label = waiting.pop()
            state, block = start[label], self.function.blocks[label]
            for statement in block.statements:
                state = self.step(statement, state)
            for successor in block.successors():
                old = start.get(successor)
                # (the values only count inside a block: what a temporary holds is its own)
                same = state[0] if old is None else None if old[0] is None or state[0] is None else old[0] | state[0]
                if old is None or same != old[0]:
                    start[successor] = (same, None, None)
                    waiting.append(successor)
        done = {}
        for label, state in start.items():
            block = self.function.blocks[label]
            for statement in block.statements + [block.end]:
                if state[0]:
                    named = [(word, self.name(byte, word)) for byte, word in (self.writes[key] for key in sorted(state[0]))]
                    if all(fits for _, (fits, _) in named) and self.change(statement):
                        for word, (_, name) in named:
                            done[id(word)] = (getattr(word, "origin", None), f"r{self.whole}", name, False)
                state = self.step(statement, state)
        return sorted(done.values(), key=str)

    def change(self, statement):
        changed = []

        def whole(node):
            bits = self.bits(node)
            if bits is None:
                return None
            changed.append(node)
            value = ir.Reg(self.whole, 16)
            return value if bits == 0xFFFF else ir.op("and", (value, ir.const(bits, 16)), 16)
        ir.map_statement(statement, whole)
        return bool(changed)


def plain(value):
    """True for a value that is the same wherever it is worked out in a block: of temporaries and constants alone"""
    return all(isinstance(node, (ir.Temp, ir.Const, ir.Op)) for node in ir.walk(value))


def least(webs, joiner):
    """The key of the web to leave out, of those that clash: the one put together least"""
    return min((web.together, web_key(web, joiner)) for web in webs)[1]


def choose(function, joiner, names, passed_over):
    """[(web, its writes two by two)] of the pair's webs to join"""
    pair, chosen = joiner.pair, []
    for web in joiner.webs().values():
        if web.broken or web_key(web, joiner) in passed_over:
            continue
        partners = joiner.partners(web)
        if partners is not None and wanted(web, partners, names):
            chosen.append((web, partners))
    if pair.whole[0] == "s" and chosen and any(
            isinstance(node, ir.Stack) and node.bits != 8 and abs(node.offset - pair.whole[1]) <= 1
            for block in function.blocks.values() for statement in block.statements + [block.end]
            for expression in ir.statement_expressions(statement) for node in ir.walk(expression)):
        return []    # (some read of the slot is not of its bytes)
    return chosen


def replace(flow, function, results, pair, joiner, chosen, names):
    """The webs made of the whole variable, in place: ([(address, value, name)], None), or (None, the key of a web) where
    the whole variable holds something else then"""
    register = pair.whole[1] if pair.whole[0] == "r" else None
    before = whole_reads(flow, function, results, register) if register is not None else {}
    # (what stands for each write: {part of the pair: the ids of the writes of the whole variable})
    new_of, done, web_of = {}, [], {}
    ours = set().union(*(web.writes for web, _ in chosen))
    changed, gone, turned = {}, set(), []
    for web, partners in chosen:
        for block, first, second in partners:
            value, _ = word_of(*in_order(first, second, pair))
            near = place_in(block, second) - place_in(block, first) == 1
            stands, other = (second, first) if near or fixed(first.value) else (first, second)
            new = pair.write(value, getattr(stands, "origin", None))
            gone.add(id(other))
            if value == pair.value():
                # taken out of the whole variable itself, what a call left there: it is there already
                gone.add(id(stands))
                stand = {part: before[id(stands), part] if (id(stands), part) in before else before[id(other), part]
                         for part in (LOW, HIGH)}
                if ENTRY in stand[LOW] | stand[HIGH]:
                    return None, web_key(web, joiner)
                for write in stand[LOW] | stand[HIGH]:
                    web_of[write] = web
            else:
                changed[id(stands)] = new
                stand = {part: frozenset([id(new)]) for part in (LOW, HIGH)}
                web_of[id(new)] = web
            new_of[id(first)] = new_of[id(second)] = stand
            high, low = names(first, second)
            kind = f"r{register}" if register is not None else f"s{-pair.whole[1]:X}"
            done.append((new.origin, kind, stem(high, low), value == pair.value()))
        for key in web.writes - set(new_of):
            statement = joiner.statements[key]
            new = pair.write(own_bits(statement, pair), getattr(statement, "origin", None))
            changed[key] = new
            turned.append((key, new))
            other = LOW if pair.places[written_place(statement)] == HIGH else HIGH
            new_of[key] = {1 - other: frozenset([id(new)]), other: frozenset()}
            web_of[id(new)] = web

    def whole(node):
        bits = pair.together(node)
        if bits is None:
            return None
        return pair.value() if bits == 0xFFFF else ir.op("and", (pair.value(), ir.const(bits, 16)), 16)

    def byte(node):
        place = place_of(node)
        if place not in here:
            return None
        return pairs.part_of(pair.value(), pair.places[place])

    copies = {}
    # (what each statement that reads the whole variable now has to find in it)
    read_now = {id(new): {part: standing(new_of, joiner.at[key], pair, part) for part in (LOW, HIGH)}
                for key, new in turned}
    for block in function.blocks.values():
        statements = []
        for statement in block.statements + [block.end]:
            at = joiner.at.get(id(statement))
            if id(statement) in gone:
                continue
            if id(statement) in changed:
                statements.append(changed[id(statement)])
                continue
            if at is None:
                statements.append(statement)
                continue
            here = {place for place in pair.places if at[place] & ours}
            uses, alone = joiner.reads(statement)
            if (uses or set(alone) & here) and here:
                if uses:
                    ir.map_statement(statement, whole)
                if set(alone) & here:
                    ir.map_statement(statement, byte)
                read_now[id(statement)] = {part: standing(new_of, at, pair, part) for part in (LOW, HIGH)}
                if register is not None and isinstance(statement, ir.SetReg) and statement.index == register \
                        and statement.value == pair.value():
                    # the pair put back where its register is read: it is there already
                    copies[id(statement)] = read_now[id(statement)]
                    continue
            statements.append(statement)
        if statements and statements[-1] is block.end:
            statements.pop()
        block.statements = statements
    if register is not None:
        after = whole_reads(flow, function, results, register)
        for (key, part), writes in after.items():
            expected = set()
            if key in read_now:
                if writes != read_now[key][part]:
                    return None, least([web_of[write] for write in writes | read_now[key][part] if write in web_of], joiner)
                if (key, part) not in before:
                    continue
            for write in before.get((key, part), ()):
                expected |= copies[write][part] if write in copies else {write}
            if (key, part) in before and writes != frozenset(expected):
                return None, least([web_of[write] for write in writes | expected if write in web_of], joiner)
    return done, None
