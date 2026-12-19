"""
Name:        field_values.py
Description: the values a member of the state's can hold, as the bits they may have: checked at every store into it
             and at every move that reaches it; a partial write no carry can cross, in the functions listed, folded
             into the plain operation (memory.FIELD_VALUES, FIELD_VALUE_SOURCES, FIELD_VALUE_FOLDS)
Version:     0.1.0
Created:     17-12-2026
Modified:    17-12-2026
Author:      Sebastian Toyos

"add.b R1, R0" adds a byte to R0's low byte and keeps the rest of R0: in C, x = (x & ~0xFFu) | (uint8_t)(x + y). That
is x + y wherever the byte's sum cannot carry: where the largest low byte x can have plus the largest y stays a byte.
Inside the function nothing says so when y is a member of the state's: OutRunners' race_background_update adds the
car's branch (car.branch) to the stage times two, which is a byte with its low bit clear, and the sum carries only if
the branch is more than 1. What the program ever writes into the member says it: a fact.

memory.FIELD_VALUES = {"struct.member": bits}: the bits the member's values may have (each element's, for an array).
After the typing (pointers.Program: the structure and offset of every access), the census goes through every function
of the program with knownbits.py's analysis, in which a load of a member with a fact has those bits: every store into
the member must store a value whose possible bits are within the fact's (a constant, a load of a member with a fact of
its own, a shifted bit...), of the member's width; every move of bytes (move_string) whose destination may reach the
member must come from the program's data with values within the bits, or from the same member of a record of the same
structure; a store the typing does not place is judged by the C the emitter writes for it (emit.py's printed): if it
names the member, the census cannot tell which record it writes, and stops. Anything else stops the decompile.

memory.FIELD_VALUE_SOURCES = {"struct.member": {function}}: the functions that take the member back from outside the
state, where the program put it from the same member: a device another cabinet's program wrote it into (the link's
race records: link_copy_records_in takes race_state.pass_branch from the link board, link_send_records sends the
cabinet's own), or a memory of the board's this program wrote it into before (the bookkeeping's course records:
network_check_result takes the race state back with race_state_from_halfwords, link_take_master_settings keeps it with
race_state_to_halfwords). Such a store (a device's byte) or move (from outside the state's records) is taken as the
member's own value where the program has a store of the member's load into a device or a move of the member out of
the state's records; the fact then holds if every cabinet runs this program and the board's memory keeps what it was
given.

memory.FIELD_VALUE_FOLDS = {function}: where (x & ~M) | zext(trunc(x) + y) becomes x + zext(y), the census's bits
saying that the largest x & M plus the largest y stays within M. Each listed function must fold something.
"""
import re
import threading

from v60 import ir

from . import knownbits
from . import memory
from . import pointers
from . import value_ranges    # (step 9, r9h)
from .knownbits import FULL, possible, width_mask

MOVES = ("move_string", "move_bits_down", "move_bits_up")
FOLDED = []       # (function, the statement folded, as text)
WATCHED = {}      # (function, str(store)) -> the facts' members it may name: stores the typing does not place
SEEN = {}         # (function, str(store)) -> the C lines the emitter wrote for it
SEEN_LOCK = threading.Lock()    # (the emitter writes the functions on threads)
WATCHED_MOVES = {}    # (function, str(move)) -> where: moves the census cannot place, judged by their C
TAKEN = set()     # (key, function) of FIELD_VALUE_SOURCES that took the member from outside the state
SENT = set()      # keys whose member the program puts outside the state (a device, a memory of the board's)
TABLES = {}       # (step 9, r9h) name -> (start, extent, element size) of symbols.txt's tables (table_places)
DATA_READ = set()    # (step 9, r9h) FIELD_VALUE_DATA's tables a read was taken of


class Fact:
    def __init__(self, key, struct, offset, bits, count, mask):
        self.key, self.struct, self.offset, self.bits, self.count, self.mask = key, struct, offset, bits, count, mask
        self.member = key.partition(".")[2]

    def size(self):
        return self.bits // 8 * self.count

    def element(self, offset, bits):
        """True if an access of 'bits' at 'offset' (of the fact's structure) is one element of the member."""
        return bits == self.bits and self.offset <= offset < self.offset + self.size() \
            and not (offset - self.offset) % (self.bits // 8)

    def overlaps(self, start, end):
        return start < self.offset + self.size() and self.offset < end


def facts_of(layouts):
    """{(struct, offset): Fact} of memory.FIELD_VALUES; a name that is no member of a width stops the decompile."""
    found = {}
    for key, mask in sorted(memory.FIELD_VALUES.items()):
        struct, _, member = key.partition(".")
        offsets = [offset for offset, name in layouts.names.get(struct, {}).items() if name == member]
        if len(offsets) != 1 or struct in pointers.ROM_STRUCTS or struct in pointers.BOARD_STRUCTS:
            raise SystemExit(f"FIELD_VALUES: {key} is no member of a structure of the state's")
        offset = offsets[0]
        bits = layouts.fields[struct][offset]
        if not isinstance(mask, int) or mask < 0 or mask & ~width_mask(bits):
            raise SystemExit(f"FIELD_VALUES: {key}'s bits {mask!r} are not within its {bits} bits")
        count = layouts.array_count(struct, offset)
        if count == 0:
            raise SystemExit(f"FIELD_VALUES: {key} is an array that runs to its record's end")
        found[(struct, offset)] = Fact(key, struct, offset, bits, count or 1, mask)
    for key in sorted(memory.FIELD_VALUE_SOURCES):
        if key not in memory.FIELD_VALUES:
            raise SystemExit(f"FIELD_VALUE_SOURCES: {key} has no fact in FIELD_VALUES")
    return found


def spans(layouts, struct, facts, start=0, depth=0):
    """[(start, end, Fact)] of the facts' members inside 'struct', at their offsets in it (structures nested in it
    included)."""
    found = [(start + fact.offset, start + fact.offset + fact.size(), fact)
             for (owner, _), fact in facts.items() if owner == struct]
    if depth > 8:
        return found
    for inner_start, (_name, inner, count) in layouts.nested.get(struct, {}).items():
        size = pointers.STRUCTS.get(inner, 0)
        if not size:
            continue
        for element in range(count or 1):
            found += spans(layouts, inner, facts, start + inner_start + element * size, depth + 1)
    return found


def constant_place(layouts, address):
    """(struct, offset) of the outermost record of the state's at a fixed address that holds 'address', or None."""
    for start, (struct, extent) in pointers.INSTANCES.items():
        if start <= address < start + extent:
            return struct, address - start
    for start, _member, struct, count in memory.STATE_BLOCKS:
        size = pointers.STRUCTS.get(struct, 0) if struct is not None else 0
        if size and count and start <= address < start + size * count:
            return struct, (address - start) % size
    for struct, (start, number) in pointers.ARRAYS.items():
        size = pointers.STRUCTS.get(struct, 0)
        if size and start <= address < start + size * number:
            return struct, (address - start) % size
    return None


def hit_place(layouts, hit):
    """(struct, offset) the typing's access 'hit' reaches, in its outermost structure; None for anything else."""
    if hit is None:
        return None
    if hit[0] == "global":
        return constant_place(layouts, hit[1].value) if isinstance(hit[1], ir.Const) else None
    if isinstance(hit[0], str) and hit[0] in pointers.STRUCTS and isinstance(hit[1], int):
        return hit[0], hit[1]
    return None


def fact_at(layouts, facts, place, bits):
    """[(Fact, True if the access of 'bits' at 'place' is one whole element of it)] of the facts the access reaches."""
    if place is None:
        return []
    struct, offset = place
    found = []
    for start, end, fact in spans(layouts, struct, facts):
        if offset < end and start < offset + bits // 8:
            whole = bits == fact.bits and start <= offset and offset + bits // 8 <= end \
                and not (offset - start) % (fact.bits // 8)
            found.append((fact, whole))
    return found


def peeled(node):
    """'node' with the casts that keep its low bits taken off (trunc, zext, fits)."""
    while isinstance(node, ir.Op) and node.name in ("trunc", "zext", "fits") and len(node.args) == 1:
        node = node.args[0]
    return node


class FactBits(knownbits.KnownBits):
    """KnownBits in which a load of a member with a fact has the fact's bits; it notes what each store stores, and,
    with 'fold', folds the partial writes the bits make plain."""

    def __init__(self, function, results, context, call_results, passed, handed, hits, layouts, facts, fold,
                 data=None, ranges=None):
        super().__init__(function, results, context, call_results, passed, handed)
        self.hits, self.layouts, self.facts, self.fold = hits, layouts, facts, fold
        self.data = data or {}      # (step 9, r9h) id(load) -> the bits of FIELD_VALUE_DATA's elements it reads
        self.ranges = ranges        # (step 9, r9h) value_ranges.RangeFlow of a VALUE_RANGE_FOLDS function
        self.statement = None
        self.range_folded = 0
        self.stores = {}    # id(store) -> (store, the bits its value may have)
        self.lengths = {}   # id(move) -> the largest values of its two lengths
        self.folded = 0

    def fact_of(self, node):
        """The Fact whose element the load 'node' reads, or None."""
        for fact, element in fact_at(self.layouts, self.facts, hit_place(self.layouts, self.hits.get(id(node))),
                                     node.bits):
            if element:
                return fact
        return None

    def zero(self, node, state, temps):
        if isinstance(node, ir.Load):
            if id(node) in self.data:
                return ~self.data[id(node)] & width_mask(node.bits)
            fact = self.fact_of(node)
            return ~fact.mask & width_mask(node.bits) if fact is not None else 0
        if isinstance(node, ir.Op) and node.name == "mul" and len(node.args) == 2:
            # (a product by a power of two: a shift, its low bits zero)
            for first, second in (node.args, node.args[::-1]):
                if isinstance(second, ir.Const) and second.value > 0 and not second.value & (second.value - 1):
                    count = second.value.bit_length() - 1
                    return super().zero(node, state, temps) \
                        | ((self.zero(first, state, temps) << count) | ((1 << count) - 1)) & width_mask(node.bits)
        return super().zero(node, state, temps)

    def folder(self, state, temps):
        def change(node):
            if not isinstance(node, ir.Op) or node.name != "or" or len(node.args) != 2:
                return None
            kept, written = node.args
            if not (isinstance(kept, ir.Op) and kept.name == "and" and isinstance(kept.args[1], ir.Const)
                    and isinstance(written, ir.Op) and written.name == "zext" and isinstance(written.args[0], ir.Op)
                    and written.args[0].name == "add" and len(written.args[0].args) == 2):
                return None
            whole, add = kept.args[0], written.args[0]
            width = add.bits
            if width not in (8, 16) or width >= node.bits \
                    or kept.args[1].value != width_mask(node.bits) & ~width_mask(width):
                return None
            low, other = add.args
            if not (isinstance(low, ir.Op) and low.name == "trunc" and low.args[0] == whole):
                low, other = other, low
                if not (isinstance(low, ir.Op) and low.name == "trunc" and low.args[0] == whole):
                    return None
            largest = possible(self.zero(whole, state, temps), whole.bits) & width_mask(width)
            added = possible(self.zero(other, state, temps), width)
            if largest + added > width_mask(width) and self.ranges is not None:
                # (step 9, r9h: the largest the added part is, by its range on the branches' edges)
                most = self.ranges.largest(self.statement, other, width)
                if most is not None and largest + most <= width_mask(width):
                    self.range_folded += 1
                    added = most
            if largest + added > width_mask(width):
                return None
            self.folded += 1
            return ir.Op("add", (whole, ir.Op("zext", (other,), node.bits)), node.bits)
        return change

    def changer(self, state, temps):
        self.statement = None    # (r9h: a block's end, after its last statement: no ranges of its own)
        return self.folder(state, temps) if self.fold else (lambda current: None)

    def step(self, statement, state, temps, rewrite):
        if rewrite:
            if self.fold:
                self.statement = statement
                before = str(statement)
                ir.map_statement(statement, self.folder(state, temps))
                if str(statement) != before:
                    FOLDED.append((self.function.name, before))
            if isinstance(statement, ir.Store):
                self.stores[id(statement)] = (statement, possible(self.zero(statement.value, state, temps),
                                                                  statement.bits))
            if isinstance(statement, ir.Effect) and statement.name in MOVES and len(statement.args) > 3:
                # (the largest count each length can be, by its bits)
                self.lengths[id(statement)] = tuple(possible(self.zero(statement.args[index], state, temps),
                                                             statement.args[index].bits) for index in (1, 3))
        return super().step(statement, state, temps, False)


def outside(hit):
    """True if the typing's access 'hit' is of a device or a memory of the board's (pointers.REGIONS, BOARD_STRUCTS)."""
    return hit is not None and isinstance(hit[0], str) and (hit[0] in pointers.REGIONS
                                                             or hit[0] in pointers.BOARD_STRUCTS)


def device_load(hits, node):
    """True if 'node', its casts taken off, is a load of a device or of a memory of the board's."""
    node = peeled(node)
    return isinstance(node, ir.Load) and outside(hits.get(id(node)))


def where(function, statement):
    """The function and the block (its address) a statement is in, for the messages."""
    for label, block in function.blocks.items():
        if any(each is statement for each in block.statements):
            return f"{function.name} ({label:06X})" if isinstance(label, int) else f"{function.name} ({label})"
    return function.name


def run(built, found, context, results_of_calls, passed, handed, hits, layouts, rom):
    """The census of every function (see the notes above) and the folds of FIELD_VALUE_FOLDS; 'hits' is the typing's
    {entry: Hits}, 'rom' reads a byte of the program's data (None where it has none)."""
    if not memory.FIELD_VALUES and (memory.FIELD_VALUE_SOURCES or memory.FIELD_VALUE_FOLDS):
        raise SystemExit("FIELD_VALUE_SOURCES, FIELD_VALUE_FOLDS: no member has a fact in FIELD_VALUES")
    if not memory.FIELD_VALUES:
        raise SystemExit("FIELD_VALUE_DATA, VALUE_RANGE_FOLDS: no member has a fact in FIELD_VALUES")    # (r9h)
    facts = facts_of(layouts)
    names = {getattr(function, "name", None) for function in built.values()}
    check_data_options(names)    # (step 9, r9h)
    for function_name in sorted(set(memory.FIELD_VALUE_FOLDS) - names):
        raise SystemExit(f"FIELD_VALUE_FOLDS: {function_name} is no function of the program")
    for key, functions in sorted(memory.FIELD_VALUE_SOURCES.items()):
        for function_name in sorted(set(functions) - names):
            raise SystemExit(f"FIELD_VALUE_SOURCES: {function_name} ({key}) is no function of the program")
    for census in (TAKEN, SENT, FOLDED, WATCHED, WATCHED_MOVES, SEEN, DATA_READ):
        census.clear()
    # (the board's tests are the runtime's, not the C's: memory.BOARD_TESTS; the original's MEMORY TEST copies the
    # work RAM out and back)
    tests = set(memory.BOARD_TESTS) | {helper for helpers in memory.BOARD_TESTS.values() for helper in helpers}
    for entry, function in sorted(built.items()):
        if function.name in tests:
            continue
        signature = found[entry]
        ranged = function.name in memory.VALUE_RANGE_FOLDS    # (step 9, r9h)
        fold = function.name in memory.FIELD_VALUE_FOLDS or ranged
        data = data_reads(function, rom) if memory.FIELD_VALUE_DATA else None
        ranges = value_ranges.RangeFlow(function, results_of_calls[entry], context).run() if ranged else None
        analysis = FactBits(function, signature.results, context, results_of_calls[entry], passed.get(entry), handed,
                            hits[entry], layouts, facts, fold, data, ranges)
        analysis.params = {value[1] for value in signature.params if value[0] == "r"}
        analysis.run(rewrite=True)
        if fold and not ranged and not analysis.folded:
            raise SystemExit(f"FIELD_VALUE_FOLDS: {function.name} has no partial write the facts make plain")
        if ranged and not analysis.range_folded:
            raise SystemExit(f"VALUE_RANGE_FOLDS: {function.name} has no partial write the values' ranges make plain")
        for statement, may in analysis.stores.values():
            hit = hits[entry].get(id(statement))
            place = hit_place(layouts, hit)
            value = peeled(statement.value)
            if isinstance(value, ir.Load) and outside(hit):
                for fact, element in fact_at(layouts, facts, hit_place(layouts, hits[entry].get(id(value))),
                                             value.bits):
                    if element:
                        SENT.add(fact.key)
            if place is None:
                # (a store the typing does not place in the state: unless it is a device's or the board's, or at a
                # fixed address outside the state's records, its C is judged after the emitter)
                if not outside(hit) and not isinstance(statement.address, ir.Const):
                    WATCHED[(function.name, str(statement))] = {fact.member for fact in facts.values()}
                continue
            for fact, element in fact_at(layouts, facts, place, statement.bits):
                if not element:
                    raise SystemExit(f"FIELD_VALUES: {fact.key} is written in part, by a store of {statement.bits} "
                                     f"bits, in {where(function, statement)}")
                if may & ~fact.mask:
                    if function.name in memory.FIELD_VALUE_SOURCES.get(fact.key, ()) \
                            and device_load(hits[entry], statement.value):
                        TAKEN.add((fact.key, function.name))
                        continue
                    raise SystemExit(f"FIELD_VALUES: {fact.key} is written in {where(function, statement)} with a "
                                     f"value that may have the bits {may & ~fact.mask:X} (its fact: {fact.mask:X})")
        for block in function.blocks.values():
            for statement in block.statements:
                if isinstance(statement, ir.Effect) and statement.name in MOVES:
                    check_move(function, statement, hits[entry], layouts, facts, rom,
                               analysis.lengths.get(id(statement)))
    for name in sorted(set(memory.FIELD_VALUE_DATA) - DATA_READ):
        raise SystemExit(f"FIELD_VALUE_DATA: no read of {name} is taken (a constant start plus an index)")
    for key, functions in sorted(memory.FIELD_VALUE_SOURCES.items()):
        for function_name in sorted(functions):
            if (key, function_name) not in TAKEN:
                raise SystemExit(f"FIELD_VALUE_SOURCES: {function_name} takes {key} from nothing outside the state")
        if key not in SENT:
            raise SystemExit(f"FIELD_VALUE_SOURCES: nothing of the program puts {key} outside the state")
    return facts


def records_at(address, count):
    """[(struct, offset, bytes)] of the records of the state's at fixed addresses (pointers.INSTANCES, ARRAYS,
    memory.STATE_BLOCKS) that the bytes from 'address' on reach: each record's part, from its offset."""
    found = []
    records = [(start, struct, extent, 1) for start, (struct, extent) in pointers.INSTANCES.items()]
    records += [(start, struct, pointers.STRUCTS.get(struct, 0), number)
                for struct, (start, number) in pointers.ARRAYS.items()]
    records += [(start, struct, pointers.STRUCTS.get(struct, 0), count_)
                for start, _member, struct, count_ in memory.STATE_BLOCKS if struct is not None and count_]
    for start, struct, size, number in records:
        if not size:
            continue
        for element in range(number):
            first = start + element * size
            low, high = max(address, first), min(address + count, first + size)
            if low < high:
                found.append((struct, low - first, high - low, low - address))
    return found


def move_places(statement, address, kinds, count):
    """[(struct, offset, bytes, how far into the move)] of the records the move's 'count' bytes at 'address' reach;
    None where the census cannot tell."""
    if isinstance(address, ir.Const):
        return records_at(address.value, count) if count is not None else None
    base, displacement = address, 0
    if isinstance(address, ir.Op) and address.name == "add" and isinstance(address.args[1], ir.Const):
        base, displacement = address.args[0], address.args[1].value
    if isinstance(base, ir.Reg):
        kind = kinds.get(base.index)
        if kind is not None and kind[0] in pointers.STRUCTS and isinstance(kind[1], int):
            offset = (kind[1] + displacement) & FULL
            if count is None:
                count = max(pointers.STRUCTS[kind[0]] - offset, 0)
            return [(kind[0], offset, count, 0)]
    return None


def check_move(function, statement, hits, layouts, facts, rom, lengths=None):
    """A move of bytes (move_string) that may reach a member with a fact: from the program's data with values within
    the fact's bits, or from the same member of a record of the same structure; else the decompile stops."""
    kinds = hits.moves.get(id(statement), ({}, None))[0]
    if statement.name != "move_string":
        raise SystemExit(f"FIELD_VALUES: {statement.name} in {where(function, statement)} moves bits the census does "
                         "not follow")
    source, length, destination, dest_length, size, fill, downward = statement.args[:7]
    plain = all(isinstance(each, ir.Const) for each in (length, dest_length, size, fill, downward)) \
        and length.value == dest_length.value and not fill.value and not downward.value
    count = length.value * size.value if plain else None
    # (the bytes the move writes: its destination's count, both ways from its address when it goes down)
    reach = dest_length.value * size.value if isinstance(dest_length, ir.Const) and isinstance(size, ir.Const) \
        else None
    places = None
    if reach is None and isinstance(downward, ir.Const) and not downward.value:
        # (a count the census does not know into a record a pointer the typing knows points into: to its end, which
        # the C's pointer does not go past)
        places = move_places(statement, destination, kinds, None)
    elif reach is not None:
        if isinstance(downward, ir.Const) and not downward.value:
            places = move_places(statement, destination, kinds, reach)
        else:
            places = records_at((destination.value - reach) & FULL, 2 * reach) \
                if isinstance(destination, ir.Const) else None
    if places is None:
        # (the most the move can write, by its lengths' bits, when it writes no more than it reads)
        largest = max(lengths) * size.value if lengths is not None and isinstance(size, ir.Const) \
            and isinstance(fill, ir.Const) and not fill.value and isinstance(downward, ir.Const) \
            and not downward.value and lengths[1] <= lengths[0] else count
        zeros = largest is not None and largest <= 0x10000 and isinstance(source, ir.Const) and rom is not None \
            and all(rom(source.value + offset) == 0 for offset in range(largest))
        if zeros:
            return    # (zeros: within any fact's bits)
        # (judged by its C: check_printed)
        WATCHED_MOVES[(function.name, str(statement))] = where(function, statement)
        return
    from_places = move_places(statement, source, kinds, count) if count is not None else None
    if not places and from_places:
        for struct, offset, part, into in from_places:
            for start, end, fact in spans(layouts, struct, facts):
                if offset <= start and end <= offset + part:
                    SENT.add(fact.key)    # (the member, whole, out of the state's records)
    for struct, offset, part, into in places:
        for start, end, fact in spans(layouts, struct, facts):
            if not (offset < end and start < offset + part):
                continue
            if count is None:
                raise SystemExit(f"FIELD_VALUES: {fact.key} is reached by a move in {where(function, statement)} that "
                                 "fills, goes down or has a count the census does not know")
            if from_places == [] and function.name in memory.FIELD_VALUE_SOURCES.get(fact.key, ()):
                TAKEN.add((fact.key, function.name))
                continue    # (from outside the state's records, where the program put it: FIELD_VALUE_SOURCES)
            if same_source(from_places, struct, offset, part, into):
                continue    # (the same members of another record of the same structure)
            if isinstance(source, ir.Const) and rom is not None and read_within(fact, start, offset, part,
                                                                               source.value + into, rom):
                continue
            raise SystemExit(f"FIELD_VALUES: {fact.key} is reached by a move in {where(function, statement)} from what "
                             "the census cannot read or with values outside its bits")


def same_source(from_places, struct, offset, part, into):
    """True if the move takes the 'part' bytes it puts at 'offset' of a 'struct' record from the same offsets of a
    record of the same structure."""
    for other, other_offset, other_part, other_into in from_places or ():
        if other == struct and other_into <= into and into + part <= other_into + other_part \
                and other_offset + into - other_into == offset:
            return True
    return False


def read_within(fact, start, offset, part, source, rom):
    """True if the program's data at 'source' (moved to 'offset' of a record, 'part' bytes) puts only values within
    the fact's bits into the elements of its member (at 'start') it reaches, each whole."""
    step = fact.bits // 8
    for element in range(fact.count):
        at = start + element * step
        if at + step <= offset or offset + part <= at:
            continue
        if at < offset or offset + part < at + step:
            return False    # (an element moved in part)
        value = 0
        for byte in range(step):    # (the V70's order: the lowest byte first)
            read = rom(source + at - offset + byte)
            if read is None:
                return False
            value |= read << 8 * byte
        if value & ~fact.mask:
            return False
    return True


def printed(writer, statement, lines):
    """emit.py's printed(): the C of a store the census watches (memory.FIELD_VALUES)."""
    if WATCHED and isinstance(statement, ir.Store) or WATCHED_MOVES and isinstance(statement, ir.Effect):
        key = (writer.function.name, str(statement))
        if key in WATCHED or key in WATCHED_MOVES:
            with SEEN_LOCK:
                SEEN.setdefault(key, []).extend(lines)


def check_printed():
    """After the emitter: a store the typing does not place whose C names a member with a fact stops the decompile."""
    if not memory.FIELD_VALUES:
        return
    for key, place in sorted(WATCHED_MOVES.items()):
        lines = SEEN.get(key)
        if not lines:
            raise SystemExit(f"FIELD_VALUES: a move in {place} that the census cannot place is in no line of the C")
        for line in lines:
            # (a C library copy, a loop, or a store to memory: an assignment whose target is not a plain variable)
            assigned = re.match(r"\s*([^=]*?)\s*[-+*/%&|^]?=[^=]", line)
            if re.search(r"\bmem(cpy|move|set)\(|\b(for|while|do)\b", line) \
                    or assigned is not None and not re.fullmatch(r"\w+", assigned.group(1)):
                raise SystemExit(f"FIELD_VALUES: a move in {place} goes where the census cannot tell ({line.strip()})")
    for (function_name, _), lines in sorted(SEEN.items()):
        if (function_name, _) not in WATCHED:
            continue
        members = WATCHED[(function_name, _)]
        for line in lines:
            target = line.split("=")[0] if "=" in line else line
            for member in sorted(members):
                if re.search(rf"(->|\.)\s*{re.escape(member)}\b", target):
                    raise SystemExit(f"FIELD_VALUES: {function_name} writes {member} through a store the typing does "
                                     f"not place ({line.strip()})")
    if not FOLDED and memory.FIELD_VALUE_FOLDS:
        raise SystemExit("FIELD_VALUE_FOLDS: nothing folded")


# ---- step 9, r9h: the reads of the program's tables (memory.FIELD_VALUE_DATA) ----

def table_places(known, names, data_names):
    """{name: (start, extent, the size of an element)} of symbols.txt's tables: each from its start up to the next
    place symbols.txt names (a table, a function, data), where the assets' pieces end at the latest; the extent None
    where nothing follows."""
    places = sorted(set(known.record_tables) | set(known.tables) | set(names) | set(data_names))
    found = {}
    for address, (name, kind) in sorted(list(known.tables.items()) + list(known.record_tables.items())):
        if address in known.record_tables:
            size = known.structs.get(kind, 0)
        else:
            size = int(kind[1:]) // 8 if kind[1:].isdigit() else 0
        end = next((place for place in places if place > address), None)
        found[name] = (address, end - address if end is not None else None, size)
    return found


def check_data_options(names):
    """memory.FIELD_VALUE_DATA's names are tables with an end, memory.VALUE_RANGE_FOLDS' functions of the program."""
    for function_name in sorted(set(memory.VALUE_RANGE_FOLDS) - names):
        raise SystemExit(f"VALUE_RANGE_FOLDS: {function_name} is no function of the program")
    for name in sorted(memory.FIELD_VALUE_DATA):
        if name not in TABLES:
            raise SystemExit(f"FIELD_VALUE_DATA: {name} is no table of symbols.txt's")
        start, extent, size = TABLES[name]
        if not extent or not size or extent % size:
            raise SystemExit(f"FIELD_VALUE_DATA: {name} ({start:06X}) holds no whole elements up to the place after "
                             f"it ({extent} bytes, elements of {size})")


def data_reads(function, rom):
    """{id(load): the bits of every value it may read} of the loads of FIELD_VALUE_DATA's tables in 'function': an
    address that is a table's start plus an index (and a constant), or a register the same block set so before."""
    starts = {start: name for name, (start, _extent, _size) in TABLES.items() if name in memory.FIELD_VALUE_DATA}
    found = {}
    for block in function.blocks.values():
        defined = {}
        for statement in block.statements:
            for expression in ir.statement_expressions(statement):
                for node in ir.walk(expression):
                    if isinstance(node, ir.Load):
                        bits = table_read(node, defined, starts, rom)
                        if bits is not None:
                            found[id(node)] = bits
            if isinstance(statement, ir.SetReg):
                defined[statement.index] = statement.value
            elif isinstance(statement, (ir.Call, ir.Effect)):
                defined.clear()
    return found


def table_read(load, defined, starts, rom):
    """The OR of every value of load.bits the read may take from its table (see data_reads), or None."""
    address, offset = load.address, 0
    if isinstance(address, ir.Op) and address.name == "add" and len(address.args) == 2 \
            and isinstance(address.args[1], ir.Const) and not isinstance(address.args[0], ir.Const):
        address, offset = address.args[0], address.args[1].value
    address, kept = peeled_bits(address)
    if isinstance(address, ir.Reg):
        address, more = peeled_bits(defined.get(address.index))
        kept = min(kept, more)
    stride = None
    if isinstance(address, ir.Const):
        base = address.value
    elif isinstance(address, ir.Op) and address.name == "add" and len(address.args) == 2 \
            and any(isinstance(arg, ir.Const) for arg in address.args):
        base, index = (address.args[0].value, address.args[1]) if isinstance(address.args[0], ir.Const) \
            else (address.args[1].value, address.args[0])
        stride = value_ranges.stride_of(index)
    else:
        return None
    if base not in starts:
        return None
    name = starts[base]
    _start, extent, _size = TABLES[name]
    if base + extent > 1 << kept:
        return None     # (a truncation of the address that would cut the table's own addresses)
    width = load.bits // 8
    positions = [offset] if stride is None else range(offset % stride, extent - width + 1, stride)
    bits = 0
    for position in positions:
        if not 0 <= position <= extent - width:
            return None
        for byte in range(width):
            value = rom(base + position + byte)
            if value is None:
                return None
            bits |= value << (8 * byte)
    DATA_READ.add(name)
    return bits


def peeled_bits(node):
    """'node' with its casts taken off (as peeled) and the fewest bits a cast it took off kept (32 if none)."""
    kept = 32
    while isinstance(node, ir.Op) and node.name in ("trunc", "zext", "fits") and len(node.args) == 1:
        if node.name != "zext":
            kept = min(kept, node.bits)
        node = node.args[0]
    return node, kept
