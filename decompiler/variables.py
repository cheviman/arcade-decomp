"""
Name:        variables.py
Description: splits each register of a function into the variables it really holds (one per web of
             definitions and uses), each with the width its uses need
Version:     0.1.1
Created:     12-10-2026
Modified:    10-12-2026
Author:      Sebastian Toyos

Hand-written assembly reuses a register for one thing after another. A definition (an assignment, a call
that hands the register back, the function's start) and the uses it reaches make a web; webs that reach a
common use are one variable, and so are the values an assignment works out from the register itself
(r19 += 2 as it walks a list, the low byte counted up), as long as it does not only look something up
with it (r0 = table[r0] is a new value) or keep the rest of it (mov.b #9, R0 puts a new value, a sound
number, in the low byte of whatever R0 held), unless that rest is read afterwards: then the write changes a
part of the one value the register holds (random_number's halves, the A/D converter's bits shifted in, the
Z80's BC with its count in B), and the C says so (x = (x & ~0xFFu) | y); not when the code reads memory
through either of them: a pointer moved to another place of its page is a pointer of its own (the input
test's ports, r12 = IN_PAGE(port_a, 0xAu)). A call that hands a register back through a pointer takes the caller's
variable in and out, so what reaches the call and what it hands back are one web, unless what the
register held does not matter to the call: the callee always writes the whole register and never reads
what it held (queue_sprite_at_depth's bucket head), or it writes every part of it the caller reads
afterwards and only hands the rest back as it was (animate's flag in the low byte of R7, when the caller
looks at nothing else of R7). Then what it hands back starts a web of its own. The web that holds the function's parameter or result has the name
symbols.txt gives it, or the register's (r0); the others are r0_2, r0_3...

A variable is as wide as the bits anyone reads from it: when only the low byte of a web is ever live
(cleanup.py's liveness by parts), it is a uint8_t; when only the low halfword, a uint16_t. The C behaves
the same, because no use looks at the bits the narrower type drops.

Webs with a name (below) are variables by that name. What calls write in registers and nothing reads
(the frame animate hands back to a caller that only wants to know whether the animation ended) goes to
one variable of the function, ignored, whatever the register: the call needs somewhere to write it.
The rest share one variable per register and width, the register itself (r5): values nothing says
more about. To name those (decompile.py --split-webs), each web the function reads (in its own
expressions, as a parameter of a call, or as its result) is instead a variable of its own: one register
holds the screen y, then whether the object went off screen, then a sound, and each is a variable
(r5, r5_2...) that a "local" line can name by the instructions that write it.

The context registers are global variables and stay as they are, but for the ones the game uses as scratch
(signatures.SCRATCH_CONTEXT: R12, R14). Their webs are made like any register's, and only the webs that
carry a value between functions are the global variable: the one with what the register held when the
function started, the ones a call (or an interrupt) leaves in it, and the ones that reach code that reads
it: a call, or the function's end (the code that runs next may read it). The rest, which the function
works out and uses up itself, are locals. With memory.SCRATCH_HANDED, a call that takes the value as a C
argument, or hands it back as a C result, to or from a function where the register is no global variable,
carries it in C, not in the global. With memory.SCRATCH_LOW_PARTS, a write of only the parts no boundary function's
end keeps (R12's low half: x = (x & ~0xFFFFu) | y) is a local of its own when nothing outside the function reads
what it writes and the function reads nothing else of it; the global keeps the rest as it was (find_low_parts).
A web the caller can say more about
(hint: what its values are, an object the code reads fields through, a field it was read from, the
parameter it is passed as) is named for it, with a number when the name repeats: object, object_2,
kind; webs with the same name and width share a variable. symbols.txt can name any of them ("local" lines): by the address of an instruction that writes it,
which stays where it is whatever this module makes of the webs.
"""
from v60 import ir

from . import cpu

from . import dataflow

FULL_PARTS = (0, 1, 2)
# Whether a register that an address reads only through an operation of 16 bits or fewer ((int8_t)x added to a
# table: an index) points at nothing, and so does not keep the two variables of a partial write apart (record).
INDEXES_ARE_NO_POINTERS = False
# memory.OBJECT_TYPES: each web the function reads is a variable of its own, whatever name it shares with another;
# function -> {the variable: the one it would be without this}, so that object_types.py puts back together the ones
# whose types come out the same (two webs of one register never hold their values at the same time)
WEBS_APART = False
# memory.OBJECT_UNTYPED: the functions both settings leave as they were
UNTYPED = frozenset()
SIBLINGS = {}
# memory.OBJECT_LEFTOVERS; function -> {call: {(the variable it hands back, the one that went in)}}
LEFTOVERS = ()
HANDED = {}


def outside_loads(expression):
    """The nodes of an expression, without going into the addresses of the memory it reads."""
    stack = [expression]
    while stack:
        node = stack.pop()
        yield node
        if isinstance(node, ir.Op):
            stack.extend(node.args)


def address_reads(statement):
    """The ids of the register reads in the address of a memory access 'statement' makes (with
    INDEXES_ARE_NO_POINTERS, but for those that read an index)."""
    addresses = [statement.address] if isinstance(statement, ir.Store) else []
    for expression in ir.statement_expressions(statement):
        addresses += [node.address for node in ir.walk(expression) if isinstance(node, ir.Load)]
    walk = pointing_nodes if INDEXES_ARE_NO_POINTERS else ir.walk
    return {id(node) for address in addresses for node in walk(address) if isinstance(node, ir.Reg)}


def pointing_nodes(address):
    """The nodes of an address that may hold its base: nothing under an operation of 16 bits or fewer."""
    stack = [address]
    while stack:
        node = stack.pop()
        yield node
        if isinstance(node, ir.Op) and node.bits > 16:
            stack.extend(node.args)


class Union:
    def __init__(self):
        self.parent = {}

    def find(self, item):
        self.parent.setdefault(item, item)
        while self.parent[item] != item:
            self.parent[item] = self.parent[self.parent[item]]
            item = self.parent[item]
        return item

    def join(self, a, b):
        a, b = self.find(a), self.find(b)
        if a != b:
            self.parent[b] = a


class Variables:
    """Webs of one function. 'call_info(statement)' gives (registers a call reads as arguments, registers it
    hands back); 'end_reads(end)' the registers a block end reads (results, a tail call's arguments)."""

    def __init__(self, function, context, call_info, end_reads, entry_registers, after, live_in, hint=None,
                 entry_names=None, chosen=None, really_reads=None, fresh=None, split=False, passes_only=None,
                 reads_input=None, scratch_context=None, context_effects=None, context_names=None,
                 returned_value=None, new_kind=None, own_values=None, scratch_handed=None, low_part=None,
                 parts_read=None, wide_entries=None):
        self.function = function
        # the registers whose entry web (the parameter) is as wide as the register, whatever the function reads of
        # it (memory.CALLER_WIDE_PARAMETERS); register -> the bits it reads of them
        self.wide_entries = set(wide_entries or ())
        self.entry_reads = {}
        # statement -> (the parts it writes, what it writes them with, the register read it keeps the rest from) for a
        # partial write of a scratch context register that writes only parts no boundary function's end keeps
        # (emit.FunctionWriter.low_part, with memory.SCRATCH_LOW_PARTS; None without it); (statement, register, what
        # is live after it, only what a low part writes) -> the parts of the register the statement itself reads.
        # The low parts that are locals (see the module's notes): {id(statement): low_part's}
        self.low_part = low_part
        self.parts_read = parts_read
        self.low_parts = {}
        self.low_kept = set()     # ids of their kept register reads
        # (the reads with no low part made: id(register read) -> the definitions reaching it, and its statement and
        # node; (id(statement), register) -> the definitions reaching what a call, an effect or an end reads)
        self.first_uses, self.first_use_statement, self.first_implicit = {}, {}, {}
        # call -> the scratch context registers it takes or hands back as C values only, not through the global
        # (emit.FunctionWriter.scratch_handed, with memory.SCRATCH_HANDED; None without it); the roots of the webs that
        # are locals for it
        self.scratch_handed = scratch_handed
        self.handed_locals = set()
        # statement -> True where an assignment gives its register a value of another kind than the one it works it
        # out from (a record's address from its index, the records after a record from the record): a new value,
        # not the same variable changed (emit.FunctionWriter.new_kind, with memory.ROM_LINK_RECORDS)
        self.new_kind = new_kind or (lambda statement: False)
        # call -> the registers it hands typed pointers back in (symbols.txt handback lines): a web of one is a
        # variable of its own even when nothing reads it, never the shared 'ignored' (emit.FunctionWriter.typed_handbacks)
        self.own_values = own_values or (lambda statement: set())
        self.context = set(context)
        # the context registers used as scratch (see the module's notes); statement -> (those it reads, or may
        # leave partly as they were, those it may write), for calls and effects; the global variables' names
        self.scratch_context = set(scratch_context or ())
        self.context_effects = context_effects or (lambda statement: (set(), set()))
        self.context_names = context_names or {}
        # call -> {register it hands back as the value the C function returns (not through a pointer): the
        # bits of that value}
        self.returned_value = returned_value or (lambda statement: {})
        self.returned_bits = {}    # definition -> the bits of the value a call returns into it
        self.call_info = call_info
        self.end_reads = end_reads
        self.entry_registers = entry_registers    # parameters and results: defined when the function starts
        self.after = after                        # cleanup.py: variables live after each statement
        self.live_in = live_in                    # ... and at the function's start
        self.webs = Union()
        self.uses = {}        # id(Reg node) -> definitions reaching it
        self.implicit = {}    # (id(statement), register) -> definitions reaching it
        self.defined = {}     # (id(statement), register) -> its definition
        self.through_pointer = set()    # definitions a call or effect makes, through a pointer to the variable
        self.addressed = set()          # definitions read in the address of a memory access
        self.kept_joins = []            # (definitions of the part a partial write keeps, the write's definition)
        self.hint = hint                # (this, web root, its items) -> a name for it, or None
        self.entry_names = entry_names or {}    # register -> name of the parameter or result it holds
        self.chosen = chosen or {}      # (address of a definition or "entry", "rN") -> symbols.txt's name
        # (statement, register) -> True if a call, an effect or a block end reads the register for what it
        # does (a parameter, a result), not only to hand it back as it was
        self.really_reads = really_reads or (lambda statement, register: True)
        # call -> the registers it hands back that its callee always writes whole and never reads
        self.fresh = fresh or (lambda statement: set())
        self.split = split    # every web the function reads is a variable of its own (for naming them)
        # (call, register) -> True if the callee reads what the register held only to hand it back unchanged
        self.passes_only = passes_only or (lambda statement, register: False)
        # (call, register it hands back) -> True if what the caller's register held matters to the call: the
        # callee reads it for itself, or may hand back as it was some part the caller reads afterwards
        self.reads_input = reads_input or (lambda statement, register: True)
        self.run()

    # ---- definitions and uses of one statement ----

    def scratch(self, index):
        return cpu.kept(index) and (index not in self.context or index in self.scratch_context)

    def statement_defs(self, statement):
        """Registers a statement defines."""
        if isinstance(statement, ir.SetReg):
            return [statement.index] if self.scratch(statement.index) else []
        if isinstance(statement, (ir.Call, ir.TailCall)):
            found = [index for index in self.call_info(statement)[1] if self.scratch(index)]
            return found + sorted(self.context_effects(statement)[1] - set(found))
        if isinstance(statement, ir.Effect):
            found = self.effect_defs(statement)
            # (and what an interrupt that may run there leaves in the scratch context registers)
            return found + sorted(self.context_effects(statement)[1] - set(found))
        return []

    def effect_defs(self, statement):
        if statement.name in ("move_string", "move_bits_down", "move_bits_up", "search_bytes"):
            return [index for index in (27, 28) if self.scratch(index)]
        if statement.name == "search_bits_up":
            return [index for index in (statement.args[4].value, 28) if self.scratch(index)]
        if statement.name == "refresh_read":
            return [statement.args[1].value] if self.scratch(statement.args[1].value) else []
        if statement.name in ("divx", "divux") and isinstance(statement.args[1], ir.Const):
            low = statement.args[1].value
            return [index for index in (low, low + 1) if self.scratch(index)]
        return []

    def implicit_uses(self, statement):
        """Registers a statement reads without an expression naming them."""
        if isinstance(statement, ir.Call):
            arguments, handed_back = self.call_info(statement)
            # a result is copied in by the callee: the caller's value is read too, unless the callee always
            # writes all of it first, or what it may leave as it was is nothing the caller reads afterwards
            found = {index for index in set(arguments) | (set(handed_back) - self.new_values(statement))
                     if self.scratch(index)}
            return sorted(found | self.context_effects(statement)[0])
        if isinstance(statement, ir.Effect):
            found = self.effect_uses(statement)
            # (and the scratch context registers an interrupt that may run there reads)
            return found + sorted(self.context_effects(statement)[0] - set(found))
        if isinstance(statement, (ir.Return, ir.TailCall, ir.InterruptReturn)):
            reads = set(self.end_reads(statement))
            scratch = self.end_scratch(statement)
            if isinstance(statement, ir.TailCall):
                # the function it goes on in writes them, whatever they held: but what it takes by value it reads
                # (a register taken as one value and handed back as another, handback lines)
                reads -= self.new_values(statement) - set(self.call_info(statement)[0])
                scratch |= self.context_effects(statement)[0]
            # (and the scratch context registers the code that runs next may read)
            return sorted({index for index in reads if self.scratch(index)} | scratch)
        return []

    def end_scratch(self, statement):
        """The scratch context registers live where block end 'statement' leaves the function (cleanup.py's
        liveness: those the callers read, all of them where an object's handler ends); all of them unknown."""
        if self.after is None:
            return set(self.scratch_context)
        if not hasattr(self, "_ends"):
            self._ends = {id(block.end): block for block in self.function.blocks.values()}
        block = self._ends.get(id(statement))
        live = self.after.get(("end", id(block))) if block is not None else None
        if live is None:
            return set(self.scratch_context)
        return {index for index in self.scratch_context
                if any(variable[0] == "r" and variable[1] == index for variable in live)}

    def effect_uses(self, statement):
        if statement.name in ("divx", "divux") and isinstance(statement.args[1], ir.Const):
            low = statement.args[1].value
            return [index for index in (low, low + 1) if self.scratch(index)]
        if statement.name == "move_string" \
                and not (isinstance(statement.args[5], ir.Const) and not statement.args[5].value):
            return [26] if self.scratch(26) else []    # (the fill, R26, where the move fills)
        return []

    def new_values(self, statement):
        """The registers a call hands back as values of their own: what they held before does not matter to
        it (see the module's notes)."""
        arguments, handed_back = self.call_info(statement)
        return self.fresh(statement) | {index for index in handed_back
                                        if index not in arguments and not self.reads_input(statement, index)}

    def step(self, statement, state, record):
        if record:
            addresses = address_reads(statement)
            for expression in ir.statement_expressions(statement):
                for node in ir.walk(expression):
                    if isinstance(node, ir.Reg) and self.scratch(node.index):
                        if id(node) in self.low_kept:
                            continue    # (what a low part keeps: what the register held, as it was)
                        reaching = state.get(node.index, frozenset())
                        self.uses[id(node)] = reaching
                        self.use_statement[id(node)] = (statement, node)
                        self.link(reaching)
                        if id(node) in addresses:
                            self.addressed |= reaching
            for index in self.implicit_uses(statement):
                reaching = state.get(index, frozenset())
                if not self.handed(statement, index, True):
                    reaching = self.through_low_parts(reaching)    # (a C argument reads the local)
                self.implicit[(id(statement), index)] = reaching
                self.link(reaching)
        for index in self.statement_defs(statement):
            definition = ("def", id(statement), index)
            state[index] = frozenset([definition])
            if record:
                self.defined[(id(statement), index)] = definition
                self.webs.find(definition)
                if isinstance(statement, ir.SetReg) and not self.new_kind(statement):
                    # worked out from the register itself: the same variable, changed (in a partial write,
                    # the part it writes has to come from the register too); not where the value is of another
                    # kind than the register's (new_kind: a record's address from its index)
                    _, written, keep = dataflow.partial_write(statement)
                    for node in outside_loads(written):
                        if isinstance(node, ir.Reg) and node.index == index:
                            for previous in self.uses.get(id(node), ()):
                                self.webs.join(previous, definition)
                    if keep and self.after is not None and id(statement) not in self.low_parts and any(
                            ("r", index, part) in self.after.get(id(statement), ())
                            for part, bits in dataflow.PARTS if keep & bits):
                        # (the part it keeps is read afterwards: the same value, a part of it changed; joined
                        # once every web is made, unless one of them is a pointer)
                        kept = statement.value.args[0].args[0]
                        self.kept_joins.append((self.uses.get(id(kept), frozenset()), definition))
                returned = self.returned_value(statement) if not isinstance(statement, ir.SetReg) else {}
                if index in returned:
                    self.returned_bits[definition] = returned[index]
                elif not isinstance(statement, ir.SetReg):
                    self.through_pointer.add(definition)
                if isinstance(statement, (ir.Call, ir.TailCall)) and index in self.call_info(statement)[1] \
                        and index not in self.new_values(statement) \
                        or (isinstance(statement, ir.Effect) and statement.name in ("divx", "divux")):
                    # the same variable goes in (copied in, or divided) and comes out; not where what comes out is a
                    # new value (a register taken as one value and handed back as another, handback lines: what
                    # goes in is an argument of its own)
                    # (never a register the function hands back: the emitter may write such a variable through
                    # its own result pointer, and the value that goes on would be lost)
                    if WEBS_APART and self.function.name not in UNTYPED and index in LEFTOVERS and isinstance(statement, ir.Call) \
                            and self.passes_only(statement, index) \
                            and index not in set(self.end_reads(ir.Return())):
                        self.apart_calls.append((id(statement), index))
                    else:
                        for previous in self.implicit.get((id(statement), index), ()):
                            self.webs.join(previous, definition)

    def link(self, definitions):
        definitions = list(definitions)
        for other in definitions[1:]:
            self.webs.join(definitions[0], other)

    def run(self):
        blocks = self.function.blocks
        entry = self.function.entry
        registers = set()
        for block in blocks.values():
            for statement in block.statements + [block.end]:
                for expression in ir.statement_expressions(statement):
                    for node in ir.walk(expression):
                        if isinstance(node, ir.Reg) and self.scratch(node.index):
                            registers.add(node.index)
                registers |= set(self.statement_defs(statement)) | set(self.implicit_uses(statement))
        self.registers = registers
        start_state = {index: frozenset([("entry", index)]) for index in registers}
        start = {entry: start_state}
        pending = [entry]
        while pending:
            label = pending.pop()
            state = dict(start[label])
            for statement in blocks[label].statements:
                self.step(statement, state, False)
            for successor in blocks[label].successors():
                old = start.get(successor)
                if old is None:
                    start[successor] = dict(state)
                    pending.append(successor)
                    continue
                merged = {index: old.get(index, frozenset()) | state.get(index, frozenset())
                          for index in set(old) | set(state)}
                if merged != old:
                    start[successor] = merged
                    pending.append(successor)
        self.block_start = start
        self.record()
        if self.low_part is not None:
            self.find_low_parts()
        if self.scratch_handed is not None:
            handed = self.scratch_handed
            self.scratch_handed = None
            everything = self.crossing_webs()
            self.scratch_handed = handed
            self.handed_locals = (everything - self.global_roots) & {self.webs.find(item) for item in self.read}
        self.name_webs()
        handed = {}
        for call, index in self.apart_calls:
            after = self.names.get(self.webs.find(("def", call, index)))
            found = {self.names.get(self.webs.find(definition)) for definition in self.implicit.get((call, index), ())}
            found.discard(None)
            if after is None or found <= {after}:
                continue
            if len(found) != 1:
                raise SystemExit(f"OBJECT_LEFTOVERS: {self.function.name}: {after} is handed back from {found}")
            handed.setdefault(call, set()).add((after, found.pop()))
        if WEBS_APART:
            HANDED[self.function.name] = handed

    def record(self):
        """The webs, from the definitions that reach each block's start (and the low parts)."""
        self.webs = Union()
        self.uses, self.use_statement, self.implicit, self.defined = {}, {}, {}, {}
        self.through_pointer, self.addressed, self.kept_joins, self.returned_bits = set(), set(), [], {}
        self.apart_calls = []
        blocks = self.function.blocks
        for label, state in self.block_start.items():
            state = dict(state)
            block = blocks[label]
            for statement in block.statements:
                self.step(statement, state, True)
            self.step(block.end, state, True)
        pointers = {self.webs.find(definition) for definition in self.addressed}
        for previous, definition in self.kept_joins:
            if not {self.webs.find(item) for item in previous} & pointers and self.webs.find(definition) not in pointers:
                for item in previous:
                    self.webs.join(item, definition)
        for index in self.registers:
            self.webs.find(("entry", index))
        self.read = self.read_definitions()
        for call in self.apart_calls:    # (what goes in is the caller's variable, to be named as one that is read)
            self.read |= self.implicit.get(call, frozenset())
        self.global_roots = self.crossing_webs()

    # ---- the low parts of the scratch context registers (memory.SCRATCH_LOW_PARTS) ----

    def find_low_parts(self):
        """A partial write of a scratch context register that writes only parts no boundary function's end keeps
        (low_part) is a local of its own, and the global variable keeps the rest as it was, when nothing outside the
        function reads what it writes and the function reads nothing else of it: every call, effect and end that
        it reaches reads none of the parts it writes, and every register read it reaches reads only those parts
        and is reached by such writes only. The global variable then holds, wherever the code that runs next or a
        call reads it, what it would hold with the write: the parts the write keeps, which are the global
        variable's. A web of one that still reaches another function is the global variable again, and the write
        is not a low part."""
        candidates = {}
        for block in self.function.blocks.values():
            for statement in block.statements:
                found = self.low_part(statement) if isinstance(statement, ir.SetReg) else None
                if found is not None:
                    candidates[id(statement)] = found
        if not candidates:
            return
        self.first_uses, self.first_implicit = dict(self.uses), dict(self.implicit)
        self.first_use_statement = dict(self.use_statement)
        accepted = self.accepted_low_parts(candidates, set(candidates))
        while accepted:
            self.low_parts = {statement_id: candidates[statement_id] for statement_id in accepted}
            self.low_kept = {id(found[2]) for found in self.low_parts.values()}
            self.record()
            crossing = {statement_id for statement_id in accepted
                        if self.webs.find(("def", statement_id, self.statement_of(statement_id).index))
                        in self.global_roots}
            if not crossing:
                return
            accepted = self.accepted_low_parts(candidates, accepted - crossing)
        if self.low_parts:
            self.low_parts, self.low_kept = {}, set()
            self.record()

    def accepted_low_parts(self, candidates, accepted):
        """Of 'accepted', the candidates that hold (from the reads as the code has them, with no low part made)."""
        accepted = set(accepted)
        kept_of = {id(found[2]): statement_id for statement_id, found in candidates.items()}
        reads = {}

        def read(statement, index, rest_only=False):
            key = id(statement), index, rest_only
            if key not in reads:
                reads[key] = frozenset(self.parts_read(statement, index, self.live_after(statement), rest_only))
            return reads[key]

        while True:
            rejected = set()
            reads_of = []    # (what reaches a read, its statement, the register, whether it reads only the local)
            for (statement_id, index), reaching in self.first_implicit.items():
                statement = self.statement_of(statement_id)
                reads_of.append((reaching, statement, index, self.handed(statement, index, True)))
            for node_id, reaching in self.first_uses.items():
                if kept_of.get(node_id) not in accepted:    # (what a low part keeps: the global variable's)
                    statement, node = self.first_use_statement[node_id]
                    reads_of.append((reaching, statement, node.index, True))
            for reaching, statement, index, local in reads_of:
                if not local:
                    # (a call, an effect or an end: what it reads of the global variable is not what a low part
                    # writes)
                    rejected |= self.reached_low_parts(reaching, read(statement, index), accepted, candidates)
                    continue
                # (an expression of the function, or a C argument: the local, and nothing else)
                ours = {item[1] for item in reaching if item[0] == "def" and item[1] in accepted}
                if not ours:
                    continue
                if any(not (item[0] == "def" and item[1] in accepted) for item in reaching):
                    rejected |= ours    # (with a value of another kind)
                    continue
                parts = read(statement, index, id(statement) in accepted)
                rejected |= {statement_id for statement_id in ours if parts - candidates[statement_id][0]}
            if not rejected & accepted:
                return accepted
            accepted -= rejected

    def reached_low_parts(self, reaching, parts, accepted, candidates):
        """The low parts in 'accepted' whose written parts a read of 'parts' from 'reaching' gets."""
        found, seen = set(), set()
        pending = [(item, frozenset(parts)) for item in reaching]
        while pending:
            item, wanted = pending.pop()
            if not wanted or (item, wanted) in seen:
                continue
            seen.add((item, wanted))
            if item[0] == "def" and item[1] in accepted:
                written, _, kept = candidates[item[1]]
                if wanted & written:
                    found.add(item[1])
                pending += [(other, wanted - written) for other in self.first_uses.get(id(kept), ())]
        return found

    def through_low_parts(self, reaching):
        """'reaching' with each low part in it replaced by what reaches the register read it keeps the rest from
        (what a call or an end reads of the register there is that)."""
        if not self.low_parts:
            return reaching
        found, seen = set(), set()
        pending = list(reaching)
        while pending:
            item = pending.pop()
            if item in seen:
                continue
            seen.add(item)
            if item[0] == "def" and item[1] in self.low_parts:
                pending += self.first_uses.get(id(self.low_parts[item[1]][2]), ())
            else:
                found.add(item)
        return frozenset(found)

    def live_after(self, statement):
        """cleanup.py's variables live after a statement or a block end, or None."""
        if self.after is None:
            return None
        if not hasattr(self, "_ends"):
            self._ends = {id(block.end): block for block in self.function.blocks.values()}
        block = self._ends.get(id(statement))
        return self.after.get(("end", id(block)) if block is not None else id(statement))

    def crossing_webs(self):
        """The roots of the scratch context registers' webs that carry a value between functions: the global
        variable's (see the module's notes)."""
        found = set()
        for index in self.scratch_context & self.registers:
            found.add(self.webs.find(("entry", index)))
        for (statement_id, index), definition in self.defined.items():
            if index in self.scratch_context and not isinstance(self.statement_of(statement_id), ir.SetReg) \
                    and not self.handed(self.statement_of(statement_id), index, False):
                found.add(self.webs.find(definition))
        for (statement_id, index), definitions in self.implicit.items():
            if index in self.scratch_context and not self.handed(self.statement_of(statement_id), index, True):
                found |= {self.webs.find(definition) for definition in definitions}
        return found

    def handed(self, statement, index, read):
        """True when call 'statement' takes scratch context register 'index' as a C argument or hands it back through
        a pointer ('read'), or hands it back as a C result (not 'read'), with no function it may call having it as the
        global variable (memory.SCRATCH_HANDED)."""
        if self.scratch_handed is None or index not in self.scratch_handed(statement):
            return False
        arguments, handed_back = self.call_info(statement)
        return index in (set(arguments) | set(handed_back) if read else set(handed_back))

    def read_definitions(self):
        """The definitions something reads: an expression of the function, a call that takes the register
        as a parameter, an effect, the function's end that hands it back."""
        found = set()
        for definitions in self.uses.values():
            found |= definitions
        for (statement_id, index), definitions in self.implicit.items():
            if self.really_reads(self.statement_of(statement_id), index):
                found |= definitions
        return found

    # ---- names and widths ----

    def name_webs(self):
        """Each web: its C name and width."""
        members = {}
        for item in list(self.webs.parent):
            members.setdefault(self.webs.find(item), []).append(item)
        self.names = {}
        self.widths = {}
        used_roots = set()
        for definitions in self.uses.values():
            used_roots |= {self.webs.find(definition) for definition in definitions}
        for definitions in self.implicit.values():
            used_roots |= {self.webs.find(definition) for definition in definitions}
        for (statement_id, index), definition in self.defined.items():
            used_roots.add(self.webs.find(definition))
        by_register = {}
        for root, items in members.items():
            if root not in used_roots:
                continue    # nothing reads it (a result the function always writes before it reads it)
            register = root[2] if root[0] == "def" else root[1]
            if root in self.global_roots:
                # (a scratch context register's web that carries a value between functions: the global
                # variable, whole)
                self.names[root] = self.context_names.get(register, cpu.variable_name(register))
                self.widths[root] = 32
                continue
            by_register.setdefault(register, []).append((root, items))
        for register in sorted(self.scratch_context):
            self.unused(self.context_names.get(register, cpu.variable_name(register)))    # (no local's name)
        # the parameters' names first: the prototype has them as they are
        for register in sorted(by_register):
            if register in self.entry_registers and register in self.entry_names:
                self.unused(self.entry_names[register])
        # by the register: a call writes the whole register through its pointer, and two registers a call
        # hands back that nothing reads are two variables, so that the call never gets one pointer twice (it
        # can then work on its results through their pointers)
        ignored = {}
        # (numbered as the function first leaves them unread, then by register: a call's in its arguments' order)
        firsts = []
        for register, webs in by_register.items():
            positions = [self.first_position(items) for _, items in webs
                         if not (any(item == ("entry", register) for item in items) and register in self.entry_registers)
                         and self.chosen_name(register, items) is None and self.ignored(items)]
            if positions:
                firsts.append((min(positions), register))
        for _, register in sorted(firsts):
            whole = cpu.current.register_bits.get(register, 32)
            ignored[register] = self.unused("ignored" if whole == 32 else f"ignored{whole}")
        for register, webs in by_register.items():
            # the web with the parameter or result keeps the parameter's name; the rest by where they
            # start. Webs of one register never hold their values at the same time (each read is where the
            # register held what it reads), so webs can share a variable: the ones with the same name and
            # width, and the ones the function never reads
            webs.sort(key=lambda web: (not any(item == ("entry", register) for item in web[1])
                                       or register not in self.entry_registers, self.first_position(web[1])))
            own = self.entry_names.get(register) if register in self.entry_registers else None
            by_width = {}
            by_register_family = {}
            own_taken = False
            for root, items in webs:
                width = self.width(register, items)
                entry = any(item == ("entry", register) for item in items) and register in self.entry_registers
                if not entry and self.chosen_name(register, items) is None and self.ignored(items):
                    whole = cpu.current.register_bits.get(register, 32)
                    if register not in ignored:
                        ignored[register] = self.unused("ignored" if whole == 32 else f"ignored{whole}")
                    self.names[root] = ignored[register]
                    self.widths[root] = whole
                    continue
                named = None if entry else self.chosen_name(register, items)
                if named is None and not entry and self.hint is not None:
                    named = self.hint(self, root, items)
                if entry or (named is not None and named == own):
                    # the parameter or result, and what is called like it: its variable
                    key = (width, "own")
                    if key not in by_width and own_taken:
                        key = (width, None, root)    # the parameter's name went to another width
                elif named is not None:
                    key = (width, named)
                else:
                    key = (width, None, root if self.split and any(item in self.read for item in items)
                           else "plain")
                apart = None
                if WEBS_APART and self.function.name not in UNTYPED and not entry and any(item in self.read for item in items):
                    apart = (width, "own") if key[1] == "own" else (width, key[1]) if key[1] is not None \
                        else (width, "plain")
                    key = (width, None, root, apart)
                if key not in by_width:
                    if key[1] == "own":
                        by_width[key] = own if own is not None else self.unused(cpu.variable_name(register))    # reserved above
                        own_taken = True
                        by_register_family[width, "own"] = by_width[key]
                    elif key[1] is None:
                        base = apart[1] if apart is not None and apart[1] not in ("own", "plain") else None
                        if apart is not None and apart[1] == "own" and own is not None:
                            base = own
                        by_width[key] = self.unused(base or cpu.variable_name(register))
                    else:
                        by_width[key] = self.unused(named)
                self.names[root] = by_width[key]
                self.widths[root] = width
                if apart is not None:
                    family = by_register_family.setdefault(apart, by_width[key])
                    if family != by_width[key]:
                        SIBLINGS.setdefault(self.function.name, {})[by_width[key]] = family

    def ignored(self, items):
        """True for a web nothing reads whose every value is what a call hands back without reading what
        the register held for anything but handing it back (its fresh outputs, and what it may leave as it
        was), or what a string move leaves: any variable can take it, so one does for all of them."""
        if any(item in self.read for item in items):
            return False
        for item in items:
            if item[0] == "entry" and item[1] not in self.entry_registers:
                continue    # what the register held when the function started, which no caller hands it
            if item[0] != "def":
                return False
            statement = self.statement_of(item[1])
            if isinstance(statement, ir.TailCall) and item[2] in set(self.end_reads(ir.Return())):
                return False    # what the function it goes on in hands back is this one's result
            if isinstance(statement, (ir.Call, ir.TailCall)):
                if item[2] in self.own_values(statement):
                    return False    # (a typed pointer handed back: a variable of its kind, read or not)
                if item[2] not in self.new_values(statement) and not self.passes_only(statement, item[2]):
                    return False
            elif not (isinstance(statement, ir.Effect) and statement.name in ("move_string", "move_bits_down",
                                                                                 "move_bits_up", "search_bits_up",
                                                                                 "search_bytes", "refresh_read")):
                return False
        return True

    def sites(self, register, items):
        """Where a web's values come from: (address of the instruction, or "entry", "rN", how) for each of
        its definitions, as "local" lines name them; 'how' is "entry", "set" (an assignment), "call" (what
        a call hands back) or "effect" (a string move, a division)."""
        found = []
        for item in items:
            if item[0] == "entry":
                found.append(("entry", f"r{register}", "entry"))    # as "local ... entry rN" lines name it
                continue
            statement = self.statement_of(item[1])
            origin = getattr(statement, "origin", None)
            if origin is not None:
                how = "set" if isinstance(statement, ir.SetReg) \
                    else "call" if isinstance(statement, (ir.Call, ir.TailCall)) else "effect"
                found.append((origin, f"r{item[2]}", how))
        return found

    def chosen_name(self, register, items):
        """The name symbols.txt gives the web, by any of its definitions, or None."""
        for spot, value, _ in self.sites(register, items):
            name = self.chosen.get((spot, value))
            if name is not None:
                return name
        return None

    def variable_sites(self):
        """{C name of a variable: the definitions of its webs} (decompile.py --variables)."""
        members = {}
        for item in list(self.webs.parent):
            members.setdefault(self.webs.find(item), []).append(item)
        found = {}
        for root, name in self.names.items():
            register = root[2] if root[0] == "def" else root[1]
            found.setdefault(name, []).extend(self.sites(register, members.get(root, [root])))
        return found

    def unused(self, name):
        """'name', or 'name_2', 'name_3'... if a variable of the function already has it."""
        taken = getattr(self, "_taken", None)
        if taken is None:
            taken = self._taken = set()
        found, number = name, 1
        while found in taken:
            number += 1
            found = f"{name}_{number}"
        taken.add(found)
        return found

    def statement_of(self, statement_id):
        if not hasattr(self, "_by_id"):
            self._by_id = {id(statement): statement for statement in self.all_statements()}
            for block in self.function.blocks.values():
                self._by_id[id(block.end)] = block.end
        return self._by_id.get(statement_id)

    def first_position(self, items):
        order = {id(statement): position for position, statement in enumerate(self.all_statements())}
        positions = [order.get(item[1], 1 << 30) for item in items if item[0] == "def"]
        return min(positions) if positions else -1

    def all_statements(self):
        if not hasattr(self, "_statements"):
            self._statements = [statement for block in self.function.blocks.values() for statement in block.statements]
        return self._statements

    def width(self, register, items):
        """Bits of the web anyone reads: 8, 16 or 32, at most the register's own. A variable a call or an
        effect writes through a pointer keeps the whole register, and one a call returns a value into is
        as wide as that value (the C assigns it as it is). A parameter of memory.CALLER_WIDE_PARAMETERS keeps the whole
        register too (entry_reads: the bits it would have)."""
        whole = cpu.current.register_bits.get(register, 32)
        if any(item in self.through_pointer for item in items):
            width = whole
        else:
            returned = max((self.returned_bits.get(item, 8) for item in items), default=8)
            width = max(returned, self.live_width(register, items, whole))
        if register in self.wide_entries and ("entry", register) in items:
            self.entry_reads[register] = width    # (a parameter as wide as its callers' values:
            return whole                          # memory.CALLER_WIDE_PARAMETERS)
        return width

    def live_width(self, register, items, whole):
        """width()'s bits that anyone reads."""
        parts = set()
        for item in items:
            if item[0] == "entry":
                live = self.live_in
            else:
                live = self.after.get(item[1])
                if live is None:
                    return whole
            found = {variable[2] for variable in live if variable[0] == "r" and variable[1] == register}
            if item[0] == "def" and item[1] in self.low_parts:
                found &= self.low_parts[item[1]][0]    # (the rest is the global variable's)
            parts |= found
        if 2 in parts:
            return min(32, whole)
        if 1 in parts:
            return min(16, whole)
        return 8

    # ---- what the writer asks ----

    def name_of(self, definitions, register):
        if not definitions:
            return cpu.variable_name(register)
        root = self.webs.find(next(iter(definitions)))
        return self.names.get(root, cpu.variable_name(register))

    def use_name(self, node):
        definitions = self.uses.get(id(node))
        return self.name_of(definitions, node.index) if definitions is not None else None

    def implicit_name(self, statement, register):
        definitions = self.implicit.get((id(statement), register))
        return self.name_of(definitions, register) if definitions is not None else None

    def def_name(self, statement, register):
        definition = self.defined.get((id(statement), register))
        return self.name_of([definition], register) if definition is not None else None

    def declarations(self):
        """(name, width) of every variable, the entry webs (parameters, results) included."""
        found = {}
        for root, name in self.names.items():
            found[name] = self.widths[root]
        return found

    def unchanged(self, statement, register):
        """True if 'statement' (a block end) reads the register as the function found it."""
        return self.implicit.get((id(statement), register)) == frozenset([("entry", register)])

    def entry_live(self, register):
        """True if the function reads what the register held when it started."""
        return any(variable[0] == "r" and variable[1] == register for variable in self.live_in)

    def entry_name(self, register):
        """The variable holding what the register held when the function started, or None if nothing
        reads that."""
        root = self.webs.find(("entry", register))
        return self.names.get(root)
