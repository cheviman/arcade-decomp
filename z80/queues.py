# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        queues.py
Description: a register pair that holds a ring of the state's and the place in it, as the ring and the index apart
Version:     0.1.0
Created:     05-12-2026
Modified:    05-12-2026
Author:      Sebastian Toyos

OutRunners' sound program writes the MIDI messages of a screen into that screen's queue, a 256-byte page of the RAM
it shares (struct midi_queue), through DE: D the queue's page, E the index of the next byte (ld (de),a; inc e: the
index wraps within the page). sequence_tick sets DE from the screen page's midi_write and hands it down a chain of
calls (fade_player_volume, fade_music_volume, step_player) that each hand it back with E moved on; playlist_command
reads D to tell the screens apart. In C that is a pointer to the queue and an index into it:
queue->bytes[write_index] = byte, write_index = step_player(queue, write_index, ...).

split() does that on the IR, between the data flow's first solve and the one the signatures are taken from
(decompile_sound.py), for the functions of memory.STATE_QUEUE_PAIRS ((function, pair): the pair holds a queue when
the function starts) and for the functions that call them:
  - the queue is the register QUEUE (the page's start, pair & FF00, which the IR has nowhere else) and the index the
    pair's low byte register (z80/pairs.py's numbers: E for DE); both come in and go out as themselves, so that the
    data flow finds them as the parameters and the result;
  - where the pair holds the queue, a read of it is a read of those: the index for its low byte, QUEUE for its page,
    QUEUE + index for the whole pair (the byte the queue's next place holds); a write of its low byte moves the index;
  - a write of its page, or of the whole pair, makes the pair hold something else (the player start_sound takes in
    DE, playlist_command's block copy): the pair as it is; a function that preserves the pair (preserved.py) only
    ever uses it so, and a PUSH of the pair while it holds the queue, with its POP, keeps the queue where it is
    (both go): the pair holds the queue again after the POP;
  - a callee that reads the pair while it holds the queue gets it put together first (QUEUE's page, the index), and
    one that writes it leaves something else in it; a call of a function of STATE_QUEUE_PAIRS takes the queue as it
    is, or the caller takes it out of the pair first (QUEUE = pair & FF00, index = the low byte), and afterwards
    the pair holds the queue the callee hands back.
The Z80's time is the IR's Effects, which this leaves as they are. What it cannot take stops the decompile with
the reason: a function of STATE_QUEUE_PAIRS that is not there or does not take the pair, ways into a block that
disagree on what the pair holds, a function that hands the queue back from where it holds something else, a call of
one of them while the pair holds something else (from one of them) or while the queue is pushed, a POP of the queue
from a slot something else writes.
After the cleanup, tidy() turns a comparison of QUEUE's page into one of QUEUE (playlist_command's which screen) and a
read at a queue's page or'ed with an index into one at the page's start plus the index (read_midi_byte_screen_1);
when the C is written, place() names that read as the queue's byte, outside() keeps it out of the memory map's
census (no variable at the queue's start), type_params() makes a queue a function only compares a pointer where every
caller hands one, and compared() writes that comparison as one of pointers (queue == &sound->midi_queues[1]).
"""
import copy

from decompiler import dataflow
from v60 import ir
from z80 import pairs

QUEUE = 17          # the register the queue is in: the page's start (lift.py's registers end at 10, pairs.py's at 16)
NAME = "q"          # its name in sound_symbols.txt's param and local lines
VARIABLE = "queue"  # the base name of its variables in the C
PAGE = 0xFF00

PAIR = None           # the pair they hold the queue in (split)
PAGES = set()          # the queues' pages the callers take out of the pair (constants): tidy()'s
TRANSFORMED = set()    # the names of the functions split() changed (their pair is not split by pairs.py after it)
USED = []              # (function, what): what split() did, for the guard (decompile_sound.py) and the report


def profile(z80):
    """The Z80's profile (decompiler/cpu.py) with QUEUE among its registers."""
    return copy.replace(z80, registers=z80.registers + (QUEUE,),
                        register_bits={**z80.register_bits, QUEUE: 16},
                        register_names={**z80.register_names, QUEUE: NAME},
                        variable_names={**z80.variable_names, QUEUE: VARIABLE})


def refuse(function, reason):
    raise SystemExit(f"STATE_QUEUE_PAIRS: {function.name}: {reason}")


def queue_reg():
    return ir.Reg(QUEUE, 16)


def page_of_queue():
    """QUEUE's page as a value whose low byte is known to be 0 (what the pair's page was), for a pair put together."""
    return ir.op("shl", (ir.zext(ir.trunc(ir.op("shr", (queue_reg(), ir.const(8, 8)), 16), 8), 16),
                         ir.const(8, 8)), 16)


class Rewriter:
    """The reads of the pair, where it holds the queue, as reads of the queue and the index."""

    def __init__(self, pair):
        self.pair = pair
        self.low = pairs.byte_reg(pair, 0)

    def put_together(self):
        return ir.op("or", (page_of_queue(), ir.zext(self.low, 16)), 16)

    def parts(self, scratch):
        """bottom-up: the pair's page, its low byte, its high byte; 'scratch': for a value that goes into the pair
        (its page as page_of_queue(), so that what masks it again sees the low byte clear)"""
        def change(node):
            if not isinstance(node, ir.Op):
                return None
            name, args = node.name, node.args
            if not args or not pairs.is_pair(args[0], self.pair):
                return None
            if name == "and" and pairs.is_const(args[1], PAGE):
                return page_of_queue() if scratch else queue_reg()
            if name == "and" and pairs.is_const(args[1], 0xFF):
                return ir.zext(self.low, node.bits)
            if name == "shr" and pairs.is_const(args[1], 8):
                return ir.op("shr", (queue_reg(), args[1]), node.bits)
            if name == "trunc" and node.bits == 8:
                return self.low
            return None
        return change

    def whole(self, scratch):
        """the rest: the pair whole, the queue's place at the index (or the pair put together, 'scratch')"""
        def change(node):
            if not pairs.is_pair(node, self.pair):
                return None
            return self.put_together() if scratch else ir.op("add", (queue_reg(), ir.zext(self.low, 16)), 16)
        return change

    def expression(self, node, scratch=False):
        node = ir.rebuild(node, self.parts(scratch))
        return ir.rebuild(node, self.whole(scratch))

    def statement(self, statement, scratch=False):
        ir.map_statement(statement, self.parts(scratch))
        ir.map_statement(statement, self.whole(scratch))


def reads_pair(node, pair):
    return any(pairs.is_pair(inner, pair) for inner in ir.walk(node))


class Transform:
    """One function: what the pair holds through its blocks (the queue or something else, and the stack slot a PUSH
    keeps the queue in), and its statements rewritten from that."""

    def __init__(self, function, flow, pair, queue_entries, own):
        self.function = function
        self.flow = flow
        self.pair = pair
        self.queue_entries = queue_entries
        self.own = own    # a function of STATE_QUEUE_PAIRS: the pair holds the queue where it starts
        self.preserves = pair in getattr(function, "preserved", ())
        self.rewriter = Rewriter(pair)
        self.temps = {}    # temp name -> its SetTemp, where the temp holds a stack slot (a POP through a temp)
        for block in function.blocks.values():
            for statement in block.statements:
                if isinstance(statement, ir.SetTemp) and isinstance(statement.value, ir.Stack):
                    self.temps[statement.temp.name] = statement
        # the temps a POP of the pair goes through
        self.pop_temps = {statement.value.name for block in function.blocks.values() for statement in block.statements
                          if isinstance(statement, ir.SetReg) and statement.index == pair
                          and isinstance(statement.value, ir.Temp) and statement.value.name in self.temps}
        self.dropped = set()    # ids of the statements that go (the queue's PUSH, POP, and the POP's temp)
        self.dropped_slots = set()    # the slots of those PUSHes
        self.dropped_temps = set()    # and the temps of those POPs

    # ---- what the pair holds ----

    def popped_slot(self, statement):
        """The slot a write of the pair takes it back from (a POP), or None."""
        value = statement.value
        if isinstance(value, ir.Temp) and value.name in self.temps:
            value = self.temps[value.name].value
        if isinstance(value, ir.Stack) and value.bits == 16:
            return value.offset
        return None

    def is_push(self, statement):
        return isinstance(statement, ir.SetStack) and statement.bits == 16 and pairs.is_pair(statement.value, self.pair)

    def call_parts(self, call):
        reads, writes, _ = self.flow.call_effect(call)
        return pairs.Splitter.parts_of(reads, self.pair), pairs.Splitter.parts_of(writes, self.pair)

    def touches_slot(self, statement, slot):
        """True if 'statement' writes the slot, or reads it but for the queue's POP (through its temp)."""
        if isinstance(statement, ir.SetStack) and statement.offset == slot:
            return True
        if isinstance(statement, ir.SetTemp) and statement.temp.name in self.pop_temps:
            return False
        if isinstance(statement, ir.SetReg) and statement.index == self.pair and self.popped_slot(statement) == slot:
            return False
        return any(isinstance(node, ir.Stack) and node.offset == slot
                   for expression in ir.statement_expressions(statement) for node in ir.walk(expression))

    def written_parts(self, out):
        """(the page, the low byte) the statements of 'out' (a block's, so far) left in the pair, each None where
        they do not show it: a constant written whole, a byte or a temp written into its low byte."""
        page = low = None
        for statement in reversed(out):
            if isinstance(statement, (ir.Call, ir.TailCall)):
                break
            if not isinstance(statement, ir.SetReg) or statement.index != self.pair:
                continue
            parts, rest, _ = dataflow.partial_write(statement)
            parts &= {0, 1}
            if parts == {0} and low is None:
                inner = rest.args[0] if isinstance(rest, ir.Op) and rest.name == "zext" else None
                if isinstance(inner, (ir.Temp, ir.Const)) and inner.bits == 8:
                    low = inner
                    continue
                break
            if parts == {0, 1} and isinstance(statement.value, ir.Const):
                page = ir.const(statement.value.value & PAGE, 16)
                if low is None:
                    low = ir.const(statement.value.value & 0xFF, 8)
            break
        return page, low

    def placed(self, statement, origin):
        statement.origin = origin
        return statement

    def step(self, statement, state, out):
        """The statements that stand for 'statement' (appended to 'out', None for a dry run) and the state after it.
        A state: (True: the pair holds the queue, the slot a PUSH keeps the queue in or None)."""
        holds, slot = state
        origin = getattr(statement, "origin", None)
        if slot is not None and self.touches_slot(statement, slot):
            refuse(self.function, f"the queue's stack slot {slot} is written or read while it keeps the queue")
        if isinstance(statement, (ir.Call, ir.TailCall)) and statement.target in self.queue_entries:
            if slot is not None:
                refuse(self.function, f"a call of {statement.target:04X} while the queue is pushed")
            if not holds:
                if self.own:
                    refuse(self.function, f"a call of {statement.target:04X} while the pair holds something else")
                if out is not None:
                    # the queue the callee takes is the pair's: its page and its low byte as the block wrote them into
                    # it, where it did
                    page, low = self.written_parts(out)
                    if page is None:
                        page = ir.op("and", (ir.Reg(self.pair, 16), ir.const(PAGE, 16)), 16)
                    else:
                        PAGES.add(page.value)
                    if low is None:
                        low = ir.trunc(ir.Reg(self.pair, 16), 8)
                    out.append(self.placed(ir.SetReg(QUEUE, page), origin))
                    out.append(self.placed(ir.SetReg(self.rewriter.low.index, low), origin))
                    USED.append((self.function.name, "taken out"))
            if out is not None:
                out.append(statement)
            return (True, None)
        if isinstance(statement, (ir.Call, ir.TailCall)):
            if not holds:
                if out is not None:
                    out.append(statement)
                return state
            reads, writes = self.call_parts(statement)
            if reads and out is not None:
                out.append(self.placed(ir.SetReg(self.pair, self.rewriter.put_together()), origin))
                USED.append((self.function.name, "put together"))
            if out is not None:
                out.append(statement)
            return (False, slot) if writes else state
        if self.is_push(statement) and holds and slot is None and not self.preserves:
            # PUSH: the queue stays in its registers (it goes, with its POP)
            if out is not None:
                self.dropped.add(id(statement))
                self.dropped_slots.add(statement.offset)
                USED.append((self.function.name, "kept across a push"))
            return (True, statement.offset)
        if isinstance(statement, ir.SetReg) and statement.index == self.pair:
            popped = self.popped_slot(statement)
            if slot is not None and popped == slot:
                if out is not None:
                    self.dropped.add(id(statement))
                    if isinstance(statement.value, ir.Temp):
                        self.dropped.add(id(self.temps[statement.value.name]))
                        self.dropped_temps.add(statement.value.name)
                return (True, None)
            if not holds:
                if out is not None:
                    out.append(statement)
                return state
            parts = dataflow.partial_write(statement)[0] & {0, 1}
            if parts == {0} and slot is None and not self.preserves:
                # the index moves on
                value = self.rewriter.expression(dataflow.partial_write(statement)[1])
                if out is not None:
                    out.append(self.placed(ir.SetReg(self.rewriter.low.index, ir.trunc(value, 8)), origin))
                    USED.append((self.function.name, "index"))
                return state
            # the pair holds something else from here (its bytes as the queue's where it keeps one)
            if out is not None:
                self.rewriter.statement(statement, scratch=True)
                out.append(statement)
            return (False, slot)
        if out is not None:
            if holds:
                before = repr(statement)
                self.rewriter.statement(statement)
                if repr(statement) != before:
                    USED.append((self.function.name, "read"))
            out.append(statement)
        return state

    def end(self, end, state, out):
        """The block's end: its reads, and what has to be true where the function hands back."""
        holds, slot = state
        if isinstance(end, (ir.Return, ir.InterruptReturn)) and self.own and not self.preserves \
                and (not holds or slot is not None):
            refuse(self.function, "it hands the queue back from where the pair holds something else")
        if out is not None and holds:
            self.rewriter.statement(end)
        return state

    def tail(self, end, state, out):
        """A tail call: a call, then the callee's return is the function's."""
        if self.own and end.target not in self.queue_entries:
            refuse(self.function, f"a tail call of {end.target:04X}, which does not hand the queue back")
        before = None if out is None else []
        state = self.step(end, state, before)
        if out is not None:
            out += before[:-1]    # (what goes before it; the call is the block's end)
        return state

    # ---- the blocks ----

    def states(self):
        """{label: the state where the block starts}, every way into it the same."""
        entry = self.function.entry
        start = {entry: (True, None) if self.own else (False, None)}
        pending = [entry]
        while pending:
            label = pending.pop()
            block = self.function.blocks[label]
            state = start[label]
            for statement in block.statements:
                state = self.step(statement, state, None)
            state = self.tail(block.end, state, None) if isinstance(block.end, ir.TailCall) \
                else self.end(block.end, state, None)
            for successor in block.successors():
                if successor not in start:
                    start[successor] = state
                    pending.append(successor)
                elif start[successor] != state:
                    refuse(self.function, f"the ways into block {successor} disagree on what the pair holds "
                                          f"({start[successor]} and {state})")
        return start

    def run(self):
        start = self.states()
        for label, block in self.function.blocks.items():
            if label not in start:
                continue    # (no way in)
            state = start[label]
            statements = []
            for statement in block.statements:
                state = self.step(statement, state, statements)
            if isinstance(block.end, ir.TailCall):
                self.tail(block.end, state, statements)
            else:
                self.end(block.end, state, statements)
            block.statements = statements
        for block in self.function.blocks.values():
            block.statements = [statement for statement in block.statements if id(statement) not in self.dropped]
        # the temp of the queue's POP that something else reads: it cannot go
        for block in self.function.blocks.values():
            for statement in block.statements + [block.end]:
                for expression in ir.statement_expressions(statement):
                    if any(isinstance(node, ir.Temp) and node.name in self.dropped_temps
                           for node in ir.walk(expression)):
                        refuse(self.function, "what the queue's POP takes is read by something else too")


def split(built, flow, names, wanted):
    """Splits the pairs of memory.STATE_QUEUE_PAIRS ('wanted': (function name, pair name)) in 'built', in place."""
    by_name = {name: entry for entry, name in names.items() if entry in built}
    queue_entries = {}
    for function_name, pair_name in sorted(wanted):
        entry = by_name.get(function_name)
        if entry is None:
            raise SystemExit(f"STATE_QUEUE_PAIRS: {function_name} is no function of the program")
        if pair_name not in ("bc", "de", "hl"):
            raise SystemExit(f"STATE_QUEUE_PAIRS: {function_name}: {pair_name} is no pair of a high and a low byte")
        pair = {"bc": 0, "de": 1, "hl": 2}[pair_name]
        if not any(reads_pair(expression, pair) for block in built[entry].blocks.values()
                   for statement in block.statements + [block.end]
                   for expression in ir.statement_expressions(statement)):
            raise SystemExit(f"STATE_QUEUE_PAIRS: {function_name} does not read {pair_name}")
        queue_entries[entry] = pair
    if len(set(queue_entries.values())) > 1:
        raise SystemExit("STATE_QUEUE_PAIRS: the functions hand the queue to each other in different pairs")
    global PAIR
    pair = PAIR = next(iter(queue_entries.values()))
    callers = {entry for entry, function in built.items()
               for block in function.blocks.values() for statement in block.statements + [block.end]
               if isinstance(statement, (ir.Call, ir.TailCall)) and statement.target in queue_entries}
    for entry in sorted(queue_entries):
        Transform(built[entry], flow, pair, queue_entries, True).run()
        TRANSFORMED.add(names[entry])
    # the guard: a function listed that reads its pair as no queue (no read of it as the queue, no move of its index),
    # before its callers say anything else
    for function_name, pair_name in sorted(wanted):
        if not any(name == function_name and what in ("read", "index") for name, what in USED):
            raise SystemExit(f"STATE_QUEUE_PAIRS: {function_name} reads {pair_name} as no queue")
    for entry in sorted(callers - set(queue_entries)):
        Transform(built[entry], flow, pair, queue_entries, False).run()
        TRANSFORMED.add(names.get(entry, f"{entry:04X}"))
    return queue_entries


# ---- after the cleanup: the queue's page compared, a queue's place read at its page plus an index ----

def page_compare(node):
    """A comparison of QUEUE's page with a number (playlist_command's which screen): QUEUE with the page's start
    (QUEUE's low byte is 0: it only ever holds a page's start)."""
    if not isinstance(node, ir.Op) or node.name not in ("eq", "ne") or not isinstance(node.args[1], ir.Const):
        return None
    inner = node.args[0]
    if isinstance(inner, ir.Op) and inner.name in ("trunc", "zext", "fits"):
        inner = inner.args[0]
    if isinstance(inner, ir.Op) and inner.name == "shr" and isinstance(inner.args[0], ir.Reg) \
            and inner.args[0].index == QUEUE and pairs.is_const(inner.args[1], 8):
        return ir.op(node.name, (inner.args[0], ir.const((node.args[1].value << 8) & 0xFFFF, 16)), node.bits)
    return None


def page_place(node):
    """A load of a queue's page (PAGES) or'ed with a byte: the page's start plus the byte (the queue's place at an
    index: read_midi_byte_screen_1's sound->screen_1_midi_read | 0xE100)."""
    if not isinstance(node, ir.Load) or not isinstance(node.address, ir.Op) or node.address.name != "or":
        return None
    first, second = node.address.args
    for page, index in ((first, second), (second, first)):
        if isinstance(page, ir.Const) and page.value in PAGES and isinstance(index, ir.Op) and index.name == "zext" \
                and index.args[0].bits <= 8:
            return ir.Load(ir.op("add", (page, index), node.address.bits), node.bits)
    return None


def place(writer, load):
    """(C, signed) for a read of a queue's place at its page (PAGES) plus an index, as the queue's byte there:
    sound->midi_queues[0].bytes[sound->screen_1_midi_read]; None for any other read."""
    from decompiler import memory
    from decompiler import pointers
    address = load.address
    if not PAGES or not isinstance(address, ir.Op) or address.name != "add" \
            or not isinstance(address.args[0], ir.Const) or address.args[0].value not in PAGES:
        return None
    page, index = address.args[0].value, address.args[1]
    for first, member, struct, count in memory.STATE_BLOCKS:
        size = pointers.STRUCTS.get(struct, 0)
        if size and first <= page < first + size * count and (page - first) % size == 0:
            prefix = f"{memory.block_owner(first)}->{member}[{(page - first) // size}]."
            found = writer.block_element(struct, 0, index, load.bits, prefix)
            if found is not None:
                USED.append((writer.function.name, "place named"))
                return found[:2]
    return None


def outside(accesses):
    """The accesses ((address, bits): memory.accesses_of's) but the reads of a queue's place (page_place's), which
    place() names as the queue's bytes: no variable of their own at the queue's start."""
    return [access for access in accesses
            if not (PAGES and isinstance(access[0], ir.Op) and access[0].name == "add"
                    and isinstance(access[0].args[0], ir.Const) and access[0].args[0].value in PAGES)]


def queue_struct():
    """The structure of the state the queues' pages (PAGES) are records of (struct midi_queue), or None where they
    are not all records of one."""
    from decompiler import memory
    from decompiler import pointers
    found = set()
    for page in PAGES:
        kinds = {struct for first, _, struct, count in memory.STATE_BLOCKS
                 if pointers.STRUCTS.get(struct, 0) and first <= page < first + pointers.STRUCTS[struct] * count
                 and not (page - first) % pointers.STRUCTS[struct]}
        if len(kinds) != 1:
            return None
        found |= kinds
    return found.pop() if len(found) == 1 else None


def compared_page(node):
    """True for QUEUE compared with a queue's page (page_compare's)."""
    return isinstance(node, ir.Op) and node.name in ("eq", "ne") and node.args[0] == ir.Reg(QUEUE, 16) \
        and isinstance(node.args[1], ir.Const) and node.args[1].value in PAGES


def type_params(emitter, writers):
    """The queue a function of TRANSFORMED takes, where the function only compares it with a queue's page and every
    call to it hands a pointer to a queue: a pointer to one, as its callers' (playlist_command's which screen, queue ==
    &sound->midi_queues[1]), with the function's pointers taken again. The parameter of one that reads it any other
    way stays the number it is."""
    struct = queue_struct()
    if struct is None:
        return
    callers = {}
    for caller in writers.values():
        for block in caller.function.blocks.values():
            for statement in block.statements + ([block.end] if block.end is not None else []):
                if isinstance(statement, (ir.Call, ir.TailCall)) and statement.target is not None:
                    target = emitter.resolve(statement.target & 0xFFFFFF, getattr(statement, "entry", None))[0]
                    callers.setdefault(target, []).append((caller, statement))

    def compared_only(writer):
        def fine(node):
            if compared_page(node):
                return True
            if node == ir.Reg(QUEUE, 16):
                return False
            if isinstance(node, ir.Op):
                return all(fine(arg) for arg in node.args)
            if isinstance(node, ir.Load):
                return fine(node.address)
            return not any(found == ir.Reg(QUEUE, 16) for found in ir.walk(node))
        for block in writer.function.blocks.values():
            for statement in block.statements + ([block.end] if block.end is not None else []):
                if isinstance(statement, ir.SetReg) and statement.index == QUEUE \
                        or isinstance(statement, (ir.Call, ir.TailCall)) \
                        and any(used_index == QUEUE for statement_id, used_index in writer.vars.implicit
                                if statement_id == id(statement)):
                    return False
                if not all(fine(expression) for expression in ir.statement_expressions(statement)):
                    return False
        return True

    def handed(caller, statement):
        previous = caller.current
        caller.current = statement
        try:
            name = caller.implicit_value(QUEUE)
            held = caller.local_pointers.get(name)
            if held is None and name is not None and name == caller.vars.entry_name(QUEUE):
                held = emitter.param_structs.get(caller.entry, {}).get(QUEUE)
        finally:
            caller.current = previous
        return held

    for entry, writer in writers.items():
        if writer.function.name not in TRANSFORMED or ("r", QUEUE) not in writer.params \
                or QUEUE in emitter.param_structs.get(entry, {}):
            continue
        name = writer.vars.entry_name(QUEUE)
        if name is None or name != emitter.param_name(entry, ("r", QUEUE)) or not callers.get(entry) \
                or not compared_only(writer) or any(handed(*call) != struct for call in callers[entry]):
            continue
        emitter.param_structs.setdefault(entry, {})[QUEUE] = struct
        writer.retype()
        USED.append((writer.function.name, "queue typed"))


def compared(writer, node):
    """C for QUEUE, a pointer the C keeps, compared with a queue's page: the pointer with the queue's
    (queue == &sound->midi_queues[1]); None for any other node."""
    from decompiler import emit
    if not PAGES or not compared_page(node):
        return None
    name = writer.vars.use_name(node.args[0])
    struct = writer.local_pointers.get(name)
    place = emit.state_place(node.args[1].value, struct, writer.emitter.layouts) if struct is not None else None
    if place is None:
        return None
    return f"{name} {'==' if node.name == 'eq' else '!='} {place}"


def tidy(function):
    """The comparisons of the queue's page and the reads of a queue's place in 'function', in place."""
    def change(node):
        found = page_compare(node)
        if found is None:
            found = page_place(node)
        if found is not None:
            USED.append((function.name, "page compared" if isinstance(found, ir.Op) else "place read"))
        return found
    for block in function.blocks.values():
        for statement in block.statements + [block.end]:
            ir.map_statement(statement, change)
