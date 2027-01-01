# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        pairs.py
Description: splits the bytes the Z80's register pairs hold apart into variables of their own
Version:     0.1.0
Created:     13-10-2026
Modified:    23-10-2026
Author:      Sebastian Toyos

The IR keeps BC, DE and HL whole (tools/z80/lift.py): a byte of one is a part of it, which is how the
data flow and the signatures see them. Code that keeps two things in a pair, a loop count in B and a
register number in C, then reads as one variable changed half at a time:
"count = (count & 0xFFu) | 0x1400u". In a function that writes a byte of a pair on its own (and uses the
pair a byte at a time more than whole), that byte becomes a register of its own (B C D E H L: BYTES), so
that it is a variable:
  - a read of that byte reads its register; a read of the whole pair puts the pair together from it,
    (b << 8) | c, or (b << 8) | (bc & 0xFF) when the other byte stays in the pair;
  - a write of that byte writes its register; a write of the whole pair writes the pair and the byte;
  - where the pair crosses the function's edges, as its callees, its callers and the data flow see it, the
    byte goes back into the pair or out of it: before a call that reads that byte, and a return or tail
    call that hands the pair back, after a call that writes it, and at the start when the function takes
    the pair.
A byte the function never writes on its own stays in the pair: reading it is reading the pair (a register
number that comes in C and goes on to the callee in C). The C does the same; what the cleanup finds
dead of all that goes. tidy_bytes then takes the bytes of a pair put together back to the bytes.
"""
import copy
import re

from decompiler import dataflow
from decompiler import structure
from v60 import ir

PAIRS = {0: (11, 12), 1: (13, 14), 2: (15, 16)}    # BC, DE, HL -> (high byte, low byte) registers
BYTES = {11: "b", 12: "c", 13: "d", 14: "e", 15: "h", 16: "l"}
SHIFT = ir.const(8, 8)
MASKS = {0: 0x00FF, 1: 0xFF00}    # the bits of each part (0 the low byte, 1 the high one)


def is_pair(node, pair):
    return isinstance(node, ir.Reg) and node.index == pair


def is_const(node, value):
    return isinstance(node, ir.Const) and node.value == value


def byte_reg(pair, part):
    return ir.Reg(PAIRS[pair][0 if part == 1 else 1], 8)


def in_pair(pair, part, byte):
    """A byte as the part of a pair it is: zero-extended, shifted into the high byte for part 1."""
    value = ir.zext(byte, 16)
    return ir.op("shl", (value, SHIFT), 16) if part == 1 else value


def put_together(pair, split, parts=(0, 1)):
    """The pair as it is now, the 'split' bytes from their registers and the rest from the pair itself;
    only the 'parts' asked for (the rest 0)."""
    pieces = []
    for part in sorted(set(parts) & {0, 1}, reverse=True):
        if part in split:
            pieces.append(in_pair(pair, part, byte_reg(pair, part)))
        else:
            pieces.append(ir.op("and", (ir.Reg(pair, 16), ir.const(MASKS[part], 16)), 16))
    if not pieces:
        return ir.const(0, 16)
    value = pieces[0]
    for piece in pieces[1:]:
        value = ir.op("or", (value, piece), 16)
    return value


def count_reads(expression, pair):
    """(reads of one byte of the pair, reads of the whole pair) in an expression."""
    halves = wholes = 0
    stack = [(expression, None)]
    while stack:
        node, parent = stack.pop()
        if is_pair(node, pair):
            byte = isinstance(parent, ir.Op) and (
                (parent.name == "trunc" and parent.bits == 8)
                or (parent.name == "shr" and is_const(parent.args[1], 8))
                or (parent.name == "and" and is_const(parent.args[1], 0xFF)))
            if byte:
                halves += 1
            else:
                wholes += 1
        if isinstance(node, ir.Op):
            stack += [(arg, node) for arg in node.args]
        elif isinstance(node, ir.Load):
            stack.append((node.address, node))
    return halves, wholes


def byte_reader(pair, split):
    """A rebuild() change that reads a split byte of the pair from its register (bottom-up: the shift and
    the mask first, then the cut that takes a byte of what they gave)."""
    def change(node):
        if not isinstance(node, ir.Op):
            return None
        name, args = node.name, node.args
        if name == "shr" and is_pair(args[0], pair) and is_const(args[1], 8) and 1 in split:
            return ir.zext(byte_reg(pair, 1), node.bits)
        if name == "and" and is_pair(args[0], pair) and is_const(args[1], 0xFF) and 0 in split:
            return ir.zext(byte_reg(pair, 0), node.bits)
        if name == "trunc" and node.bits == 8:
            inner = args[0]
            if is_pair(inner, pair) and 0 in split:
                return byte_reg(pair, 0)
            if isinstance(inner, ir.Op) and inner.name == "zext" and inner.args[0].bits == 8:
                return inner.args[0]
        return None
    return change


def whole_reader(pair, split):
    """The rest of the pair's reads: the pair put together (once: what it puts in is not looked at again)."""
    def change(node):
        return put_together(pair, split) if is_pair(node, pair) else None
    return change


def rewrite_reads(statement, pair, split):
    ir.map_statement(statement, byte_reader(pair, split))
    ir.map_statement(statement, whole_reader(pair, split))


def rewrite(expression, pair, split):
    expression = ir.rebuild(expression, byte_reader(pair, split))
    return ir.rebuild(expression, whole_reader(pair, split))


def high_byte_of(value):
    """The byte that a value written to a pair's high half (value << 8) puts there."""
    if isinstance(value, ir.Const):
        return ir.const((value.value >> 8) & 0xFF, 8)
    if isinstance(value, ir.Op) and value.name == "shl" and is_const(value.args[1], 8):
        inner = value.args[0]
        if isinstance(inner, ir.Op) and inner.name == "zext":
            inner = inner.args[0]
        return ir.trunc(inner, 8)
    return ir.trunc(ir.op("shr", (value, SHIFT), 16), 8)


def part_of(value, part):
    """Part 0 or 1 of a 16-bit value, as a byte."""
    if part == 0:
        return ir.trunc(value, 8)
    return ir.trunc(ir.op("shr", (value, SHIFT), 16), 8)


SAME_ACROSS_BLOCKS = False    # the split bytes that hold the pair's on every way into a block (Splitter.same_at)
SAME_USED = []    # the functions where that leaves out a putting back (SAME_ACROSS_BLOCKS has to do something)

# whether a pair loaded from a word in memory a byte at a time, or stored to one so, counts as used whole when the
# splitter weighs splitting it into its bytes (the profile's SOUND_WORDS_IN_MEMORY: decompile_sound.py sets it): the
# record's pitch read, moved and stored back in HL stays a word; off, every byte written or read counts on its own
WORDS_IN_MEMORY = False


def loaded_byte(statement, pair, part):
    """The address of the byte memory gives part 'part' of the pair in a partial write of it, or None."""
    if not (isinstance(statement, ir.SetReg) and statement.index == pair):
        return None
    parts, rest, _ = dataflow.partial_write(statement)
    if parts & {0, 1} != {part}:
        return None
    loads = [node for node in ir.walk(rest) if isinstance(node, ir.Load)]
    return loads[0].address if len(loads) == 1 and loads[0].bits == 8 else None


def stored_byte(statement, pair, part):
    """The address a store of part 'part' of the pair writes, or None."""
    if not (isinstance(statement, ir.Store) and statement.bits == 8):
        return None
    value = statement.value
    if part == 1:
        if not (isinstance(value, ir.Op) and value.name in ("trunc", "fits") and isinstance(value.args[0], ir.Op)
                and value.args[0].name == "shr" and is_const(value.args[0].args[1], 8)):
            return None
        value = value.args[0].args[0]
    elif isinstance(value, ir.Op) and value.name in ("trunc", "fits"):
        value = value.args[0]
    else:
        return None
    return statement.address if is_pair(value, pair) else None


def memory_words(statements, pair):
    """How many times the statements load the pair's two bytes from a word in memory, low byte then high, one
    statement after the other, or store them to one so (WORDS_IN_MEMORY)."""
    found = 0
    for first, second in zip(statements, statements[1:]):
        low, high = loaded_byte(first, pair, 0), loaded_byte(second, pair, 1)
        if low is None or high is None:
            low, high = stored_byte(first, pair, 0), stored_byte(second, pair, 1)
        if low is not None and high is not None and next_address(low, high):
            found += 1
    return found


class Splitter:
    def __init__(self, function, flow, signature):
        self.function = function
        self.flow = flow
        self.signature = signature
        self.counts = {}

    def same_after(self, statement, pair, split, same):
        """The split bytes that hold what the pair holds after 'statement', from 'same' before it: as split()
        leaves them (a call has the bytes it reads put back and those it writes taken out, a write of the pair
        takes its bytes out or changes one)."""
        if isinstance(statement, ir.Call):
            reads, writes, always = self.flow.call_effect(statement)
            wanted = self.parts_of(reads, pair) | (self.parts_of(writes, pair) - self.parts_of(always, pair))
            return same | (wanted & split) | (self.parts_of(writes, pair) & split)
        if isinstance(statement, ir.SetReg) and statement.index == pair:
            parts = dataflow.partial_write(statement)[0] & {0, 1}
            if len(parts) == 1:
                return same - parts
            return set() if split == {0, 1} else set(split)
        return same

    def same_at(self, pair, split):
        """{label: the split bytes that hold what the pair holds on every way into the block} (SAME_ACROSS_BLOCKS;
        none where the function starts, but its parameter's bytes, taken from it there)."""
        function = self.function
        params = {value[1] for value in self.signature.params if value[0] == "r"}
        start = {function.entry: set(split) if pair in params else set()}
        reached = {}
        pending = [function.entry]
        while pending:
            label = pending.pop()
            same = set(start[label])
            for statement in function.blocks[label].statements:
                same = self.same_after(statement, pair, split, same)
            for successor in function.blocks[label].successors():
                if successor == function.entry and pair not in params:
                    continue    # (the start brings none in)
                old = reached.get(successor)
                new = set(same) if old is None else old & same
                if new != old:
                    reached[successor] = new
                    if successor != function.entry:
                        start[successor] = new
                    pending.append(successor)
        return start

    def temp(self, value, origin):
        """A temporary for the pair's value an instruction writes: pADDR_N_pair, the Nth at that instruction
        (sound_symbols.txt's "local" lines name it pN, as the instruction's own temporaries are tN)."""
        self.counts[origin] = self.counts.get(origin, 0) + 1
        where = "" if origin is None else f"{origin:04X}"
        return ir.Temp(f"p{where}_{self.counts[origin]}_pair", value.bits)

    def bytes_to_split(self, pair):
        """The parts of the pair the function writes on their own, if it uses the pair more often a byte at
        a time (writing or reading one byte) than whole (reading it as an address or a 16-bit value,
        writing it from one); an empty set otherwise."""
        written = set()
        halves_used = whole_used = 0
        if WORDS_IN_MEMORY:
            # (a pair read from a word in memory a byte at a time, or stored there so, "ld l,(ix+n); ld h,(ix+n+1)",
            # is a use of it whole: the two halves count as one whole use)
            for block in self.function.blocks.values():
                found = memory_words(block.statements, pair)
                halves_used -= 2 * found
                whole_used += found
        for block in self.function.blocks.values():
            for statement in block.statements + [block.end]:
                if isinstance(statement, ir.SetStack) and is_pair(statement.value, pair):
                    continue    # PUSH: saved and put back whole, or a byte at a time (split_slots)
                if isinstance(statement, ir.SetReg) and statement.index == pair:
                    parts, rest, _ = dataflow.partial_write(statement)
                    parts &= {0, 1}
                    if len(parts) == 1:
                        written |= parts
                        halves_used += 1
                        expressions = [rest]
                    else:
                        # (a constant or a POP writes both bytes as well as either)
                        whole_used += not isinstance(statement.value, (ir.Const, ir.Stack))
                        expressions = [statement.value]
                else:
                    expressions = list(ir.statement_expressions(statement))
                for expression in expressions:
                    halves, wholes = count_reads(expression, pair)
                    halves_used += halves
                    whole_used += wholes
        return written if halves_used > whole_used else set()

    def unpack(self, pair, parts, origin):
        """The statements that take the given parts of the pair into their bytes' registers."""
        found = [ir.SetReg(byte_reg(pair, part).index, part_of(ir.Reg(pair, 16), part))
                 for part in sorted(parts, reverse=True)]
        for statement in found:
            statement.origin = origin
        return found

    def pack(self, pair, split, origin, parts=(0, 1)):
        """The pair with the split bytes of 'parts' put back, before what reads them; None when it reads
        none of them."""
        wanted = set(parts) & split
        if not wanted:
            return None
        if wanted == {0, 1}:
            value = put_together(pair, split, parts)
        else:
            # one byte back into the pair, the other one kept
            part = next(iter(wanted))
            value = ir.op("or", (ir.op("and", (ir.Reg(pair, 16), ir.const(MASKS[1 - part], 16)), 16),
                                 in_pair(pair, part, byte_reg(pair, part))), 16)
        statement = ir.SetReg(pair, value)
        statement.origin = origin
        return statement

    @staticmethod
    def parts_of(variables, pair):
        return {variable[2] for variable in variables if variable[0] == "r" and variable[1] == pair} & {0, 1}

    def write(self, statement, pair, split):
        """The statements that stand for a write of the pair."""
        origin = getattr(statement, "origin", None)
        parts, rest, keep = dataflow.partial_write(statement)
        parts &= {0, 1}
        if len(parts) == 1:
            part = next(iter(parts))
            if part in split:
                byte = ir.trunc(rest, 8) if part == 0 else high_byte_of(rest)
                new = [ir.SetReg(byte_reg(pair, part).index, rewrite(byte, pair, split))]
            else:
                # a byte that stays in the pair: the pair, its other byte as it was there (the split
                # register holds that byte's value)
                new = [ir.SetReg(pair, ir.op("or", (ir.op("and", (ir.Reg(pair, 16), ir.const(keep, 16)), 16),
                                                    rewrite(rest, pair, split)), 16))]
        else:
            value = rewrite(statement.value, pair, split)
            if split == {0, 1}:
                temp = self.temp(value, origin)
                new = [ir.SetTemp(temp, value)] + [ir.SetReg(byte_reg(pair, part).index, part_of(temp, part))
                                                   for part in (1, 0)]
            else:
                temp = self.temp(value, origin)
                new = [ir.SetTemp(temp, value), ir.SetReg(pair, temp)] + \
                    [ir.SetReg(byte_reg(pair, part).index, part_of(temp, part)) for part in sorted(split)]
        for item in new:
            item.origin = origin
        return new

    def split(self, pair, split):
        function = self.function
        results = {value[1] for value in self.signature.results if value[0] == "r"}
        params = {value[1] for value in self.signature.params if value[0] == "r"}
        across = self.same_at(pair, split) if SAME_ACROSS_BLOCKS else {}
        for label, block in function.blocks.items():
            statements = []
            # the split bytes that still hold what the pair holds there (taken from it, and neither
            # changed since): putting them back would change nothing (on every way into the block too, with
            # SAME_ACROSS_BLOCKS)
            same = set(across.get(label, ()))
            # (and as they are from the block's start alone, to see what the ways into it leave out)
            local, previous = set(), None
            if label == function.entry and pair in params:
                # (where the function starts: "local" lines name its bytes by it)
                statements += self.unpack(pair, split, function.entry)
                same = set(split)
            if label == function.entry and pair in params:
                local = set(split)
            for statement in block.statements:
                if previous is not None:
                    local = self.same_after(previous, pair, split, local)
                previous = statement
                origin = getattr(statement, "origin", None)
                if isinstance(statement, ir.Call):
                    reads, writes, always = self.flow.call_effect(statement)
                    # what the callee reads, and what it may write but may leave as it was: the byte taken
                    # back from the pair afterwards has to be in the pair
                    wanted = self.parts_of(reads, pair) | (self.parts_of(writes, pair)
                                                           - self.parts_of(always, pair))
                    packed = self.pack(pair, split, origin, wanted - same)
                    if SAME_ACROSS_BLOCKS and (wanted - same) & split != (wanted - local) & split:
                        SAME_USED.append(function.name)    # (a byte left out for the ways into the block)
                    if packed is not None:
                        statements.append(packed)
                        same |= wanted & split
                    rewrite_reads(statement, pair, split)
                    statements.append(statement)
                    written = self.parts_of(writes, pair) & split
                    statements += self.unpack(pair, written, origin)
                    same |= written
                    continue
                if isinstance(statement, ir.SetReg) and statement.index == pair:
                    parts = dataflow.partial_write(statement)[0] & {0, 1}
                    statements += self.write(statement, pair, split)
                    if len(parts) == 1:
                        same -= parts    # the byte's register changed, or the pair's byte did
                    elif split == {0, 1}:
                        same = set()    # both bytes written, the pair left as it was
                    else:
                        same = set(split)    # the pair and its split byte written from one value
                    continue
                rewrite_reads(statement, pair, split)
                statements.append(statement)
            end = block.end
            origin = getattr(end, "origin", None)
            packed = None
            if isinstance(end, ir.TailCall):
                reads, _, _ = self.flow.combine([end.target])
                parts = self.parts_of(reads, pair) | ({0, 1} if pair in results else set())
                packed = self.pack(pair, split, origin, parts - same)
            elif isinstance(end, (ir.Return, ir.InterruptReturn)) and pair in results:
                packed = self.pack(pair, split, origin, {0, 1} - same)
            if packed is not None:
                statements.append(packed)
            rewrite_reads(end, pair, split)
            block.statements = statements

# ---- stack slots that save a pair a byte at a time ----

# where the slots of the bytes are numbered: apart from the slot's own number, which other pushes may still
# use whole (the data flow and the C take each number for a variable of its own)
BYTE_SLOTS = -0x10000

def byte_halves(value):
    """(high byte, low byte) of a 16-bit value put together from two bytes: (b << 8) | c, or a byte of it
    still in its pair ((b << 8) | (bc & 0xFF), (bc & 0xFF00) | c); None for any other value."""
    if not (isinstance(value, ir.Op) and value.name == "or" and value.bits == 16):
        return None
    for high, low in (value.args, tuple(reversed(value.args))):
        if isinstance(high, ir.Op) and high.name == "shl" and is_const(high.args[1], 8) \
                and isinstance(high.args[0], ir.Op) and high.args[0].name == "zext" and high.args[0].args[0].bits == 8:
            high_byte = high.args[0].args[0]
        elif isinstance(high, ir.Op) and high.name == "and" and is_const(high.args[1], 0xFF00) and high.args[0].bits == 16:
            high_byte = part_of(high.args[0], 1)
        else:
            continue
        if isinstance(low, ir.Op) and low.name == "zext" and low.args[0].bits == 8:
            return high_byte, low.args[0]
        if isinstance(low, ir.Op) and low.name == "and" and is_const(low.args[1], 0xFF) and low.args[0].bits == 16:
            return high_byte, part_of(low.args[0], 0)
    return None


def stack_reads(expressions):
    """{offset: bits} of the stack slots some of 'expressions' read."""
    found = {}
    for expression in expressions:
        for node in ir.walk(expression):
            if isinstance(node, ir.Stack):
                found[node.offset] = max(found.get(node.offset, 0), node.bits)
    return found


def split_slots(function):
    """A PUSH of a pair whose bytes are variables of their own stores the two bytes (the high one at the
    higher address, as the Z80 does), and the POPs it reaches read them back a byte at a time, so that
    each byte goes back to its variable. Done by web: the pushes and pops connected through one stack
    slot, when every push of the web saves bytes put together (a slot that saves HL whole at another
    time stays whole there)."""
    blocks = function.blocks
    halves_of = {}
    for block in blocks.values():
        for statement in block.statements:
            if isinstance(statement, ir.SetStack) and statement.bits == 16:
                found = byte_halves(statement.value)
                if found is not None:
                    halves_of[id(statement)] = found
    if not halves_of:
        return
    offsets = {statement.offset for block in blocks.values() for statement in block.statements
               if id(statement) in halves_of}

    def walk(label, state, record=None):
        """The writes reaching each slot after 'label' (and, with 'record', the reads on the way)."""
        state = dict(state)
        for statement in blocks[label].statements:
            expressions = [statement.value] if isinstance(statement, ir.SetStack) else ir.statement_expressions(statement)
            if record is not None:
                for offset, bits in stack_reads(expressions).items():
                    if offset in offsets:
                        record.append((statement, offset, bits, state[offset]))
            if isinstance(statement, ir.SetStack) and statement.offset in offsets:
                state[statement.offset] = frozenset([id(statement)])
        if record is not None:
            end = blocks[label].end
            for offset, bits in stack_reads(ir.statement_expressions(end)).items():
                if offset in offsets:
                    record.append((end, offset, bits, state[offset]))
        return state

    # the writes reaching each block, forwards ("entry": what the slot held when the function started)
    start = {function.entry: {offset: frozenset(["entry"]) for offset in offsets}}
    pending = [function.entry]
    while pending:
        label = pending.pop()
        state = walk(label, start[label])
        for successor in blocks[label].successors():
            old = start.get(successor)
            new = state if old is None else {offset: old[offset] | state[offset] for offset in offsets}
            if new != old:
                start[successor] = new
                pending.append(successor)
    reads = []
    for label in start:
        walk(label, start[label], reads)

    # webs: the writes and reads one slot connects
    parent = {}

    def find(key):
        while parent.setdefault(key, key) != key:
            parent[key] = parent[parent[key]]
            key = parent[key]
        return key
    for statement, offset, bits, writes in reads:
        for write in writes:
            parent[find(("read", id(statement), offset))] = find(("write", write))
    bad = set()
    for statement, offset, bits, writes in reads:
        if bits != 16 or any(write == "entry" or write not in halves_of for write in writes):
            bad.add(find(("read", id(statement), offset)))
    split = {key for key in parent if key[0] == "write" and find(key) not in bad and key[1] in halves_of}
    readers = {(id(statement), offset) for statement, offset, bits, writes in reads
               if find(("read", id(statement), offset)) not in bad}
    if not split:
        return

    def reader(offsets_here):
        def change(node):
            if isinstance(node, ir.Op) and node.name == "trunc" and node.bits == 8:
                inner = node.args[0]
                if isinstance(inner, ir.Stack) and inner.offset in offsets_here:
                    return ir.Stack(BYTE_SLOTS + inner.offset, 8)
                if isinstance(inner, ir.Op) and inner.name == "shr" and is_const(inner.args[1], 8) \
                        and isinstance(inner.args[0], ir.Stack) and inner.args[0].offset in offsets_here:
                    return ir.Stack(BYTE_SLOTS + inner.args[0].offset + 1, 8)
            if isinstance(node, ir.Stack) and node.offset in offsets_here and node.bits == 16:
                high = ir.zext(ir.Stack(BYTE_SLOTS + node.offset + 1, 8), 16)
                return ir.op("or", (ir.op("shl", (high, SHIFT), 16), ir.zext(ir.Stack(BYTE_SLOTS + node.offset, 8), 16)), 16)
            return None
        return change
    for block in blocks.values():
        statements = []
        for statement in block.statements:
            if ("write", id(statement)) in split:
                high, low = halves_of[id(statement)]
                origin = getattr(statement, "origin", None)
                for item in (ir.SetStack(BYTE_SLOTS + statement.offset + 1, high, 8),
                             ir.SetStack(BYTE_SLOTS + statement.offset, low, 8)):
                    item.origin = origin
                    statements.append(item)
                continue
            here = {offset for key, offset in readers if key == id(statement)}
            if here:
                ir.map_statement(statement, reader(here))
            statements.append(statement)
        here = {offset for key, offset in readers if key == id(block.end)}
        if here:
            ir.map_statement(block.end, reader(here))
        block.statements = statements


WEB_SLOTS = -0x20000    # a web of a slot after its first one: WEB_SLOTS * n + the slot's offset (split_slot_webs)
SLOT_WEBS = frozenset()    # the functions split_slot_webs splits the slots of (game_profile.SOUND_SLOT_WEBS)


def split_slot_webs(function):
    """A 16-bit stack slot of the function's own that it uses for things apart (webs: the pushes and the pops they
    reach, through the blocks; none reached by what the slot held when the function started), each web of it after
    the first one a slot of its own: its stores and its reads at WEB_SLOTS * n + the offset (n = 1, 2, ... in the
    order of the webs' first stores, in the blocks' order). Only a slot every store and read of which is of
    16 bits, with nothing at the byte above or below it. Returns how many webs it moved."""
    blocks = function.blocks
    labels = list(blocks)
    widths, order = {}, {}
    for label in labels:
        block = blocks[label]
        for statement in block.statements + ([block.end] if block.end is not None else []):
            expressions = [statement.value] if isinstance(statement, ir.SetStack) \
                else ir.statement_expressions(statement)
            for node in (node for expression in expressions for node in ir.walk(expression)):
                if isinstance(node, ir.Stack):
                    widths.setdefault(node.offset, set()).add(node.bits)
            if isinstance(statement, ir.SetStack):
                widths.setdefault(statement.offset, set()).add(statement.bits)
                order.setdefault(id(statement), len(order))
    offsets = {offset for offset, bits in widths.items()
               if BYTE_SLOTS < offset < 0 and bits == {16} and offset - 1 not in widths and offset + 1 not in widths}
    if not offsets:
        return 0

    def walk(label, state, record=None):
        """The stores reaching each slot after 'label' (and, with 'record', the reads on the way)."""
        state = dict(state)
        block = blocks[label]
        for statement in block.statements + ([block.end] if block.end is not None else []):
            expressions = [statement.value] if isinstance(statement, ir.SetStack) \
                else ir.statement_expressions(statement)
            if record is not None:
                for offset in stack_reads(expressions):
                    if offset in offsets:
                        record.append((statement, offset, state[offset]))
            if isinstance(statement, ir.SetStack) and statement.offset in offsets:
                state[statement.offset] = frozenset([id(statement)])
        return state

    start = {function.entry: {offset: frozenset(["entry"]) for offset in offsets}}
    pending = [function.entry]
    while pending:
        label = pending.pop()
        state = walk(label, start[label])
        for successor in blocks[label].successors():
            old = start.get(successor)
            new = state if old is None else {offset: old[offset] | state[offset] for offset in offsets}
            if new != old:
                start[successor] = new
                pending.append(successor)
    reads = []
    for label in labels:
        if label in start:
            walk(label, start[label], reads)

    parent = {}

    def find(key):
        while parent.setdefault(key, key) != key:
            parent[key] = parent[parent[key]]
            key = parent[key]
        return key
    # (the stores of the blocks the start reaches: one elsewhere stays where it is, as its reads do)
    stores = {id(statement): statement.offset for label in labels if label in start
              for statement in blocks[label].statements
              if isinstance(statement, ir.SetStack) and statement.offset in offsets}
    for key, offset in stores.items():
        find(("write", key))
    for statement, offset, writes in reads:
        for write in writes:
            parent[find(("read", id(statement), offset))] = find(("write", write) if write != "entry"
                                                                 else ("entry", offset))
    # each slot's webs, in the order of their first stores; a web the function's start reaches stays where it is
    webs = {}
    for key, offset in stores.items():
        root = find(("write", key))
        first = webs.setdefault(offset, {}).get(root)
        webs[offset][root] = order[key] if first is None else min(first, order[key])
    moved_to = {}
    for offset, roots in webs.items():
        entry = find(("entry", offset)) if ("entry", offset) in parent else None
        others = sorted((first, root) for root, first in roots.items() if root != entry)
        for number, (_first, root) in enumerate(others[0 if entry in roots else 1:], 1):
            moved_to[root] = WEB_SLOTS * number + offset
    if not moved_to:
        return 0
    readers = {}
    for statement, offset, writes in reads:
        root = find(("read", id(statement), offset))
        if root in moved_to:
            readers.setdefault(id(statement), {})[offset] = moved_to[root]

    def reader(places):
        def change(node):
            if isinstance(node, ir.Stack) and node.offset in places:
                return ir.Stack(places[node.offset], node.bits)
            return None
        return change
    for label in labels:
        block = blocks[label]
        for statement in block.statements:
            if isinstance(statement, ir.SetStack) and id(statement) in stores \
                    and find(("write", id(statement))) in moved_to:
                here = readers.get(id(statement))
                if here:
                    ir.map_statement(statement, reader(here))
                statement.offset = moved_to[find(("write", id(statement)))]
                continue
            here = readers.get(id(statement))
            if here:
                ir.map_statement(statement, reader(here))
        here = readers.get(id(block.end)) if block.end is not None else None
        if here:
            ir.map_statement(block.end, reader(here))
    return len(moved_to)


def separate_slots(function):
    """A place of the stack that holds a pair pushed whole at one time and AF, a byte at a time, at another (The
    Simpsons' music_play_note, "push bc ... pop bc" and then "push af") is two variables: the pair is saved as its two
    bytes in the slots of those (BYTE_SLOTS), of which the C keeps the ones read back. Only where each pop reads what a
    push of its own size left there."""
    blocks = function.blocks
    widths = {}
    for block in blocks.values():
        for statement in block.statements + [block.end]:
            if isinstance(statement, ir.SetStack):
                widths.setdefault(statement.offset, set()).add(statement.bits)
    mixed = {offset for offset, bits in widths.items() if bits == {8, 16}}
    if not mixed:
        return
    start = {function.entry: {offset: frozenset(["entry"]) for offset in mixed}}
    pending = [function.entry]
    while pending:    # (the sizes of the writes that reach each block, forwards)
        label = pending.pop()
        state = dict(start[label])
        for statement in blocks[label].statements + [blocks[label].end]:
            for offset, bits in stack_reads(ir.statement_expressions(statement)).items():
                if offset in mixed and state[offset] != {bits}:
                    mixed.discard(offset)
            if isinstance(statement, ir.SetStack):
                for offset in (statement.offset, statement.offset - 1):    # (a byte over the pair's high one too)
                    if offset in state and (offset == statement.offset or statement.bits == 8):
                        state[offset] = frozenset([statement.bits])
        for successor in blocks[label].successors():
            old = start.get(successor)
            new = state if old is None else {offset: old[offset] | state[offset] for offset in state}
            if new != old:
                start[successor] = new
                pending.append(successor)

    def moved(node):
        if isinstance(node, ir.Stack) and node.bits == 16 and node.offset in mixed:
            high, low = (ir.zext(ir.Stack(BYTE_SLOTS + node.offset + part, 8), 16) for part in (1, 0))
            return ir.op("or", (ir.op("shl", (high, SHIFT), 16), low), 16)
        return None
    for block in blocks.values():
        statements = []
        for statement in block.statements:
            ir.map_statement(statement, moved)
            if isinstance(statement, ir.SetStack) and statement.bits == 16 and statement.offset in mixed:
                for part in (1, 0):
                    byte = ir.SetStack(BYTE_SLOTS + statement.offset + part, part_of(statement.value, part), 8)
                    byte.origin = getattr(statement, "origin", None)
                    statements.append(byte)
            else:
                statements.append(statement)
        ir.map_statement(block.end, moved)
        block.statements = statements


# ---- reading the bytes of pairs put together as the bytes ----

def byte_of(node):
    """The byte a zero-extended byte or a constant below 100h is, or None."""
    if isinstance(node, ir.Op) and node.name == "zext" and node.args[0].bits == 8:
        return node.args[0]
    if isinstance(node, ir.Const) and node.value < 0x100:
        return ir.const(node.value, 8)
    return None


def halves(node):
    """(high, low) bytes of "(high << 8) | low" (bytes zero-extended to 16 bits, or constants), or None."""
    if not (isinstance(node, ir.Op) and node.name == "or" and node.bits == 16):
        return None
    for shifted, low in (node.args, tuple(reversed(node.args))):
        if isinstance(shifted, ir.Op) and shifted.name == "shl" and is_const(shifted.args[1], 8) \
                and byte_of(shifted.args[0]) is not None and byte_of(low) is not None:
            return byte_of(shifted.args[0]), byte_of(low)
        if isinstance(shifted, ir.Const) and not shifted.value & 0xFF and byte_of(low) is not None:
            return ir.const(shifted.value >> 8, 8), byte_of(low)
    return None


def word_part(node):
    """(word, part) when 'node' is a byte of a 16-bit word in its place: (word & 0xFF), the low byte cut
    and widened, or (word >> 8) << 8, the high byte cut, widened and shifted back; else None."""
    if not isinstance(node, ir.Op) or node.bits != 16:
        return None
    name, args = node.name, node.args
    if name == "and" and isinstance(args[1], ir.Const) and args[0].bits == 16:
        if args[1].value == 0xFF:
            return args[0], 0
        if args[1].value == 0xFF00:
            return args[0], 1
    if name == "zext" and isinstance(args[0], ir.Op) and args[0].name in ("trunc", "fits") and args[0].bits == 8 \
            and args[0].args[0].bits == 16:
        return args[0].args[0], 0
    if name == "shl" and is_const(args[1], 8):
        inner = args[0]
        if isinstance(inner, ir.Op) and inner.name == "zext" and isinstance(inner.args[0], ir.Op) \
                and inner.args[0].name in ("trunc", "fits"):
            inner = inner.args[0].args[0]
        if isinstance(inner, ir.Op) and inner.name == "shr" and is_const(inner.args[1], 8) and inner.args[0].bits == 16:
            return inner.args[0], 1
    return None


def next_address(first, second):
    """True if 'second' is the address after 'first'."""
    if isinstance(first, ir.Const) and isinstance(second, ir.Const):
        return second.value == (first.value + 1) & 0xFFFF
    if isinstance(second, ir.Op) and second.name == "add" and second.args[0] == first and is_const(second.args[1], 1):
        return True
    # (ix+n) and (ix+n+1)
    if isinstance(first, ir.Op) and first.name == "add" and isinstance(second, ir.Op) and second.name == "add" \
            and first.args[0] == second.args[0] and isinstance(first.args[1], ir.Const) \
            and isinstance(second.args[1], ir.Const) and second.args[1].value == (first.args[1].value + 1) & 0xFFFF:
        return True
    if SUMS:
        # a table's address plus an index, and one more (expressions.table_registers): the same terms, whatever
        # their order, and constants one apart
        first_constant, first_terms = sum_terms(first)
        second_constant, second_terms = sum_terms(second)
        return first_terms == second_terms and bool(first_terms) \
            and second_constant == (first_constant + 1) & 0xFFFF
    return False


# whether the pairs' words lie in memory high byte first (konami_cpu/decompile.py sets it for the Konami CPU's D: a
# word read or written a byte at a time is one access only in that order); off, low byte first, as the Z80's
BIG_ENDIAN = False

# whether two addresses made of the same terms, whatever their order, with constants one apart are a byte and the next
# (the profile's SOUND_TABLE_REGISTERS: decompile_sound.py sets it); off, only (x) and (x + 1), (ix+n) and (ix+n+1)
SUMS = False

# where two stores in a row of constant bytes at an address and the next are one word stored: None (only the two
# bytes of one value), or a function of (the function, the first store's address) that says whether a word starts
# there (the profile's SOUND_JOIN_CONSTANT_STORES: decompile_sound.py gives one that knows the records' fields):
# "ld hl,$0600; ld (ix+$02),l; ld (ix+$03),h" once HL is known, the record's pitch set to 0600
JOIN_CONSTANTS = None


def sum_terms(node):
    """(the sum of the constants, the other terms sorted) of a 16-bit sum."""
    constant, terms, pending = 0, [], [node]
    while pending:
        item = pending.pop()
        if isinstance(item, ir.Op) and item.name == "add" and item.bits == node.bits:
            pending.extend(item.args)
        elif isinstance(item, ir.Const):
            constant += item.value
        else:
            terms.append(repr(item))
    return constant & 0xFFFF, tuple(sorted(terms))


def kept_low_byte(node):
    """The pair of "(high << 8) | (pair & 0xFF)", a split high byte put back over the low byte its pair
    kept (an RR B before LD A,C), or None: its low byte is the pair's."""
    if not (isinstance(node, ir.Op) and node.name == "or" and node.bits == 16):
        return None
    for high, low in (node.args, tuple(reversed(node.args))):
        if isinstance(high, ir.Op) and high.name == "shl" and is_const(high.args[1], 8) \
                and isinstance(low, ir.Op) and low.name == "and" and is_const(low.args[1], 0xFF) \
                and low.args[0].bits == 16:
            return low.args[0]
    return None


def tidy_change(node):
    """A byte of a pair put together is the byte it was put together from (the low byte of a split high
    byte put back over its pair: the pair's low byte, kept_low_byte); a word put together from the
    two bytes after one another in memory (LD E,(HL); INC HL; LD D,(HL)) is the word read there; what SBC A,A
    leaves (A - A - carry) is 0 - carry."""
    if not isinstance(node, ir.Op):
        return None
    name, args = node.name, node.args
    found = halves(node)
    if found is not None and all(isinstance(byte, ir.Load) for byte in found):
        # (a word read as it lies in memory: its low byte first, or its high byte first on a big-endian CPU)
        if not BIG_ENDIAN and next_address(found[1].address, found[0].address):
            return ir.Load(found[1].address, 16)
        if BIG_ENDIAN and next_address(found[0].address, found[1].address):
            return ir.Load(found[0].address, 16)
    if name == "or" and node.bits == 16:
        # the high byte and the low byte of one word put together again: the word
        sources = [word_part(arg) for arg in args]
        if None not in sources and {part for _, part in sources} == {0, 1} and sources[0][0] == sources[1][0]:
            return sources[0][0]
    if name == "sub" and isinstance(args[0], ir.Op) and args[0].name == "sub" \
            and args[0].args[0] == args[0].args[1] and not any(isinstance(item, ir.Load) for item in ir.walk(args[0])):
        return ir.op("sub", (ir.const(0, node.bits), args[1]), node.bits)
    if name == "trunc" and node.bits == 8:
        inner = args[0]
        found = halves(inner)
        if found is not None:
            return found[1]
        low = kept_low_byte(inner)
        if low is not None:
            return ir.trunc(low, 8)
        if isinstance(inner, ir.Op) and inner.name == "shr" and is_const(inner.args[1], 8):
            found = halves(inner.args[0])
            if found is not None:
                return found[0]
        if isinstance(inner, ir.Op) and inner.name == "zext" and inner.args[0].bits == 8:
            return inner.args[0]
    if name == "shr" and is_const(args[1], 8):
        found = halves(args[0])
        if found is not None:
            return ir.zext(found[0], node.bits)
    if name == "and" and is_const(args[1], 0xFF):
        found = halves(args[0])
        if found is not None:
            return ir.zext(found[1], node.bits)
    return None


def tidy_bytes(function, after=None):
    """tidy_change over the function, again: the passes that put expressions into one another bring
    bytes of pairs put together back (a POP BC, then DJNZ). A pair put together of which only one byte is
    live afterwards ('after': cleanup.py's liveness) is that byte."""
    for block in function.blocks.values():
        for statement in block.statements + [block.end]:
            if after is not None and isinstance(statement, ir.SetReg) and statement.index in PAIRS:
                found = halves(statement.value)
                if found is not None:
                    live = {variable[2] for variable in after.get(id(statement), ())
                            if variable[0] == "r" and variable[1] == statement.index}
                    if live == {0}:
                        statement.value = ir.zext(found[1], 16)
                    elif live == {1}:
                        statement.value = in_pair(statement.index, 1, found[0])
            ir.map_statement(statement, tidy_change)
        block.statements, seconds = joined_stores(block.statements, function)
        if after is not None:
            # a store that stands for two: what is live after it is what was live after the second
            for joined, (first, second) in seconds.items():
                after[joined] = after.get(id(second), set())
                # (the two stores are gone: their ids may come back for other nodes)
                after.pop(id(first), None)
                after.pop(id(second), None)


def word_of_byte(value, part):
    """The 16-bit value whose low (part 0) or high (part 1) byte 'value' is, or None."""
    if not (isinstance(value, ir.Op) and value.name in ("trunc", "fits") and value.bits == 8):
        return None
    inner = value.args[0]
    if part == 0:
        return inner if inner.bits == 16 else None
    if isinstance(inner, ir.Op) and inner.name == "shr" and is_const(inner.args[1], 8) and inner.args[0].bits == 16:
        return inner.args[0]
    return None


def joined_stores(statements, function=None):
    """Two stores in a row of the low and the high byte of one word at an address and the next ("ld (ix+n),l;
    ld (ix+n+1),h") as the word stored: z80_write16 writes the two bytes in that order too. With JOIN_CONSTANTS,
    where it says a word starts at the first address (a field of a record), also two constant bytes (the word they
    make), the two bytes of a word read a byte at a time ("ld a,(ix+$3e); ld (ix+$32),a; ld a,(ix+$3f); ld
    (ix+$33),a": the word read, when the second byte is not the one the first store writes), and two bytes that
    read no memory (the word they make). Returns the statements and {id of a joined store: the second store it
    stands for}."""
    found = []
    seconds = {}
    for statement in statements:
        previous = found[-1] if found else None
        if not (isinstance(statement, ir.Store) and statement.bits == 8 and isinstance(previous, ir.Store)
                and previous.bits == 8 and next_address(previous.address, statement.address)):
            found.append(statement)
            continue
        word = None
        # (through a pointer only: two variables in a row, or two registers of the RF5C68, stay two)
        if not isinstance(previous.address, ir.Const):
            word = word_of_byte(previous.value, 1 if BIG_ENDIAN else 0)
            if word is not None and word != word_of_byte(statement.value, 0 if BIG_ENDIAN else 1):
                word = None
        if word is None and JOIN_CONSTANTS is not None and JOIN_CONSTANTS(function, previous.address):
            low, high = (statement.value, previous.value) if BIG_ENDIAN else (previous.value, statement.value)
            if isinstance(low, ir.Const) and isinstance(high, ir.Const):
                word = ir.const(((high.value & 0xFF) << 8) | (low.value & 0xFF), 16)
            elif isinstance(low, ir.Load) and isinstance(high, ir.Load) and low.bits == high.bits == 8 \
                    and next_address(*((high.address, low.address) if BIG_ENDIAN else (low.address, high.address))) \
                    and statement.value.address != previous.address and pure(statement.value.address):
                word = ir.Load(high.address if BIG_ENDIAN else low.address, 16)
            elif pure(low) and pure(high):
                shifted = ir.const((high.value & 0xFF) << 8, 16) if isinstance(high, ir.Const) \
                    else ir.op("shl", (ir.zext(high, 16), ir.const(8, 16)), 16)
                word = ir.zext(low, 16) if isinstance(high, ir.Const) and not high.value & 0xFF \
                    else ir.op("or", (shifted, ir.zext(low, 16)), 16)
        if word is None:
            found.append(statement)
            continue
        joined = ir.Store(previous.address, word, 16)
        if hasattr(previous, "origin"):
            joined.origin = previous.origin
        found[-1] = joined
        seconds[id(joined)] = (previous, statement)
    return found, seconds


def pure(node):
    """True for an expression of registers, stack slots, temporaries and constants only."""
    return not any(isinstance(item, ir.Load) for item in ir.walk(node))


def leaves(value):
    """The registers, stack slots and flags an expression reads."""
    found = set()
    for node in ir.walk(value):
        if isinstance(node, ir.Reg):
            found.add(("r", node.index))
        elif isinstance(node, ir.Stack):
            found.add(("s", node.offset))
        elif isinstance(node, ir.Flag):
            found.add(("f", node.name))
    return found


def written_by(statement):
    """The registers, stack slots and flags a statement writes; None for a call (anything but the stack)."""
    if isinstance(statement, ir.SetReg):
        return {("r", statement.index)}
    if isinstance(statement, ir.SetStack):
        return {("s", statement.offset)}
    if isinstance(statement, ir.SetFlag):
        return {("f", statement.name)}
    if isinstance(statement, ir.Call):
        return None
    return set()


def is_pair_temp(name):
    """True for a temporary of the pairs' own (Splitter.temp)."""
    return re.fullmatch(r"p[0-9A-F]*_\d+_pair", name) is not None


def inlined_temp(statement):
    """True for a temporary tidy() puts into what reads it: the pairs' own, and what a POP reads from the
    slots of bytes a PUSH saved (split_slots), when they read no memory."""
    if not isinstance(statement, ir.SetTemp) or not pure(statement.value):
        return False
    return is_pair_temp(statement.temp.name) or any(
        isinstance(node, ir.Stack) and node.offset <= BYTE_SLOTS // 2 for node in ir.walk(statement.value))


def tidy(function):
    """The pairs' own temporaries go into what reads them, where they only put bytes together, and the
    bytes read from a pair put together become the bytes themselves. A temporary whose inputs change
    before a later read stays, and is read as itself from the start (not its value in some reads and the
    temporary in others: "t = bc - 1; b = (bc - 1) >> 8; c = t")."""
    for block in function.blocks.values():
        kept = set()
        while True:
            trial = copy.deepcopy(block)
            needed = tidy_block(trial, kept) - kept
            if not needed:
                break
            kept |= needed
        tidy_block(block, kept)
        for statement in block.statements + [block.end]:
            ir.map_statement(statement, tidy_change)


def tidy_block(block, kept):
    """tidy for one block, but for the temporaries in 'kept'; hands back those that had to stay for a read
    after their inputs changed."""
    values = {}
    originals = {}
    restored = {}
    statements = []

    def inline(node):
        if isinstance(node, ir.Temp) and node.name in values:
            return values[node.name]
        return None
    for statement in block.statements:
        ir.map_statement(statement, inline)
        written = written_by(statement)
        for name in list(values):
            inputs = leaves(values[name])
            if written is None and any(kind != "s" for kind, _ in inputs) or written and inputs & written:
                statements.append(originals.pop(name))
                restored[name] = len(statements)
                del values[name]
        if inlined_temp(statement) and statement.temp.name not in kept:
            values[statement.temp.name] = statement.value
            originals[statement.temp.name] = statement
            continue
        statements.append(statement)
    ir.map_statement(block.end, inline)
    block.statements = statements
    return {name for name, start in restored.items()
            if any(isinstance(node, ir.Temp) and node.name == name
                   for statement in statements[start:] + [block.end]
                   for expression in ir.statement_expressions(statement) for node in ir.walk(expression))}


def name_kept_bytes(function, flow, wanted):
    """A word stored at an address 'wanted' says yes to (the board's registers) that is a pair with one byte changed,
    "ld c,a; ld ($FC02),bc", is written from two bytes: the byte the pair keeps, in a register of its own (BYTES), and
    the new one. That byte is taken out of the pair once, where every way to those stores goes through and none writes
    the pair after it; a pair with no such place, or whose byte is a variable of its own already, stays. Returns how
    many stores it wrote so."""
    blocks = function.blocks
    stores = {}
    for label, block in blocks.items():
        for position, statement in enumerate(block.statements):
            if not (isinstance(statement, ir.Store) and statement.bits == 16 and isinstance(statement.address, ir.Const)
                    and wanted(statement.address.value)):
                continue
            found = kept_byte(statement.value)
            if found is None:
                continue
            pair, part, byte = found
            if isinstance(pair, ir.Temp):    # (the pair set aside before its register is used for something else)
                position = next((index for index in range(position) if isinstance(block.statements[index], ir.SetTemp)
                                 and block.statements[index].temp == pair), None)
                pair = block.statements[position].value if position is not None else None
            if isinstance(pair, ir.Reg) and pair.index in PAIRS:
                stores.setdefault((pair.index, part), []).append((label, position, statement, byte))

    def writes(statement, pair):
        if isinstance(statement, ir.SetReg):
            return statement.index == pair
        return any(variable[0] == "r" and variable[1] == pair for variable in flow.statement_writes(statement))
    count = 0
    for (pair, part), found in stores.items():
        own = byte_reg(pair, part)
        if any(isinstance(statement, ir.SetReg) and statement.index == own.index
               for block in blocks.values() for statement in block.statements):
            continue
        place = common_block(function, [label for label, _, _, _ in found])
        if place is None or any(label == place for label, _, _, _ in found):
            continue
        between = blocks_between(blocks, place, {label for label, _, _, _ in found})
        first = {label: position for label, position, _, _ in found}
        if any(writes(statement, pair) for label in between
               for statement in blocks[label].statements[:first.get(label)]):
            continue
        taken = ir.SetReg(own.index, part_of(ir.Reg(pair, 16), part))
        taken.origin = getattr(blocks[place].end, "origin", None)
        blocks[place].statements.append(taken)
        for _, _, statement, byte in found:
            high, low = (own, byte) if part == 1 else (byte, own)
            statement.value = ir.op("or", (ir.op("shl", (ir.zext(high, 16), SHIFT), 16), ir.zext(low, 16)), 16)
            count += 1
    return count


def common_block(function, labels):
    """The nearest block every way to the 'labels' goes through, or None where one is not reached"""
    predecessors = {label: [] for label in function.blocks}
    order = structure.reverse_postorder(function.blocks, function.entry)
    for label in order:
        for successor in function.blocks[label].successors():
            predecessors[successor].append(label)
    if not set(labels) <= set(order):
        return None
    above = structure.dominators(order, predecessors, function.entry)

    def chain(label):
        found = [label]
        while label != function.entry:
            label = above[label]
            found.append(label)
        return found
    shared = set.intersection(*(set(chain(label)) for label in labels))
    return next(label for label in chain(labels[0]) if label in shared)


def blocks_between(blocks, place, labels):
    """The blocks on some way from the end of 'place' to one of the 'labels' (those with them) that does not go through
    'place' again"""
    after, work = set(), list(blocks[place].successors())
    while work:
        label = work.pop()
        if label != place and label not in after:
            after.add(label)
            work += blocks[label].successors()
    reach = set(labels)
    while True:
        more = {label for label in after - reach if reach & set(blocks[label].successors())}
        if not more:
            return reach
        reach |= more


def kept_byte(value):
    """(the pair, or the temporary it was set aside in; the part it keeps; the byte put in its other part) for a word
    that is a register pair with one byte changed, or None"""
    if not (isinstance(value, ir.Op) and value.name == "or" and value.bits == 16):
        return None
    for keep, put in (value.args, value.args[::-1]):
        if not (isinstance(keep, ir.Op) and keep.name == "and" and isinstance(keep.args[0], (ir.Reg, ir.Temp))
                and isinstance(keep.args[1], ir.Const) and keep.args[1].value in MASKS.values()):
            continue
        part = 0 if keep.args[1].value == MASKS[0] else 1
        byte = put_byte(put, 1 - part)
        if byte is not None:
            return keep.args[0], part, byte
    return None


def put_byte(value, part):
    """The byte (8 bits) 'value' puts in that part of a word and nothing else, or None"""
    if isinstance(value, ir.Const):
        return ir.const(value.value >> (8 * part) & 0xFF, 8) if not value.value & ~(0xFF << (8 * part)) else None
    if part == 1:
        if not (isinstance(value, ir.Op) and value.name == "shl" and is_const(value.args[1], 8)):
            return None
        value = value.args[0]
    if isinstance(value, ir.Op) and value.name == "zext" and value.args[0].bits == 8:
        return value.args[0]
    if part == 0 and isinstance(value, ir.Op) and value.name == "shr" and value.bits == 16 and is_const(value.args[1], 8):
        return ir.op("trunc", (value,), 8)    # (a word's high byte)
    return ir.op("trunc", (value,), 8) if part == 0 and isinstance(value, ir.Op) and value.name == "and" \
        and is_const(value.args[1], 0xFF) else None


def split(function, flow, signature, whole=()):
    """Splits, in place, the bytes of pairs 'function' writes on their own, but those of 'whole'; returns the pairs
    it split."""
    splitter = Splitter(function, flow, signature)
    done = []
    for pair in PAIRS:
        if pair in whole:
            continue
        parts = splitter.bytes_to_split(pair)
        if parts:
            splitter.split(pair, parts)
            done.append(pair)
    if done:
        tidy(function)
        split_slots(function)
        tidy(function)
    return done
