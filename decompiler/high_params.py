# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        high_params.py
Description: a parameter that comes in a register pair, of which the function takes the high byte alone, handed over in
             that byte's own register
Version:     0.1.0
Created:     29-12-2026
Modified:    29-12-2026
Author:      Sebastian Toyos

The 053248's D is A and B. A routine that takes a number in A ("LDA #$8C; LBSR stage_boss_set_state") has D for a
parameter as the data flow sees it, half of which it never looks at, and the C of its callers said the half nobody reads
too: "animation_number = (animation_number & 0xFFu) | 0x8C00u". Here such a parameter is the byte: the function starts
by putting it where the pair has it, and whoever calls it (or jumps to it) takes it out of the pair just before. What
that leaves written and never read goes with the cleanup.

Only a pair whose high byte the function reads and no other part, as the data flow has it, and that it does not hand
back, or hands back written whole whichever way it takes. Where each read of that byte is of what came in or of what the
function put there, it is read from its register, and the pair is not written for it: a caller that goes on with what it
had there still has it. Where a read is of either, by the way it came, the function starts by putting the byte where the
pair has it, which only one that writes the whole pair anyway can do. A low byte alone needs none of this: the parameter
is the pair's variable, a byte wide (emit.py: param_widths). But a function that first puts that byte in its own register
("ANDA #0", D split in it) had two variables for it, state and state_2: low_in_place reads the parameter where the copy
was read.
"""
from . import dataflow
from v60 import ir


ENTRY, OTHER = "entry", "other"
HIGH, LOW = 1, 0    # (dataflow.PARTS)


def is_pair(node, pair):
    return isinstance(node, ir.Reg) and node.index == pair


def reads_pair(statement, pair):
    return any(is_pair(node, pair) for expression in ir.statement_expressions(statement)
               for node in ir.walk(expression))


class Reaching:
    """Where what the two bytes of the pair hold comes from, at each statement of a function: {ENTRY, OTHER}"""

    def __init__(self, flow, function, pair):
        self.flow, self.function, self.pair = flow, function, pair
        self.at = {}    # id(statement or block end) -> (of the low byte, of the high one)
        into = {function.entry: (frozenset([ENTRY]), frozenset([ENTRY]))}
        waiting = [function.entry]
        while waiting:
            label = waiting.pop()
            state = into[label]
            block = function.blocks[label]
            for statement in block.statements:
                self.at[id(statement)] = state
                state = self.after(statement, state)
            self.at[id(block.end)] = state
            for successor in block.successors():
                old = into.get(successor)
                new = state if old is None else (old[0] | state[0], old[1] | state[1])
                if new != old:
                    into[successor] = new
                    waiting.append(successor)

    def after(self, statement, state):
        if isinstance(statement, ir.SetReg):
            if statement.index != self.pair:
                return state
            written = {("r", self.pair, part) for part in dataflow.partial_write(statement)[0]}
            always = written
        elif isinstance(statement, ir.Call):
            _, written, always = self.flow.call_effect(statement)
        elif isinstance(statement, ir.Effect):
            _, written, always = self.flow.effect(statement)
        else:
            return state
        found = []
        for part in (LOW, HIGH):
            variable = ("r", self.pair, part)
            found.append(frozenset([OTHER]) if variable in always else state[part] | {OTHER} if variable in written
                         else state[part])
        return tuple(found)


def targets_of(flow, statement):
    if isinstance(statement, ir.TailCall):
        return [statement.target & 0xFFFFFF]
    if isinstance(statement, ir.Call) and statement.slot is None:
        return flow.call_targets(statement)
    return []


def clear(flow, function, reaching, pair, taking):
    """True if every read of the pair's high byte in the function is of what came in alone, or of none of it"""
    for block in function.blocks.values():
        for statement in block.statements + [block.end]:
            state = reaching.at.get(id(statement))
            if state is None or ENTRY not in state[HIGH]:
                continue
            if reads_pair(statement, pair) and OTHER in state[HIGH] and not keeps_only(statement, pair):
                return False
            for target in targets_of(flow, statement):
                if ("r", pair, HIGH) in flow.summaries[target].reads and target not in taking:
                    return False    # (it goes on in the pair)
            if OTHER in state[HIGH] and any(target in taking for target in targets_of(flow, statement)):
                return False
    return True


def keeps_only(statement, pair):
    """True for a write of the pair that reads of it only the bytes it leaves as they were"""
    if not (isinstance(statement, ir.SetReg) and statement.index == pair):
        return False
    _, rest, keep = dataflow.partial_write(statement)
    return bool(keep) and not any(is_pair(node, pair) for node in ir.walk(rest))


def taking_high_byte(flow, built, found, pair):
    """The functions whose parameter 'pair' (a register number) is its high byte alone: {entry: Reaching, or None for
    one that starts by putting the byte in the pair}"""
    value = ("r", pair)
    both = {("r", pair, LOW), ("r", pair, HIGH)}
    taking = {}
    for entry, signature in found.items():
        function = built[entry]
        summary = flow.summaries[entry]
        if value not in signature.params or value in signature.results and not both <= summary.always:
            continue
        read = {variable[2] for variable in summary.reads if variable[:2] == value}
        if read == {HIGH}:
            taking[entry] = Reaching(flow, function, pair)
    while True:
        unclear = [entry for entry, reaching in taking.items()
                   if reaching is not None and not clear(flow, built[entry], reaching, pair, taking)]
        if not unclear:
            return taking
        for entry in unclear:
            function = built[entry]
            if both <= flow.summaries[entry].writes and not any(
                    function.entry in block.successors() for block in function.blocks.values()):
                taking[entry] = None
            else:
                del taking[entry]


def written_at(statements, pair):
    """The origin of the last statement of 'statements' that writes the pair with no call after it, or None"""
    for statement in reversed(statements):
        if isinstance(statement, ir.Call):
            return None
        if isinstance(statement, ir.SetReg) and statement.index == pair:
            return getattr(statement, "origin", None)
    return None


def read_from_byte(statement, state, pair, high):
    """The reads of the pair a statement makes where its high byte is what came in: from the byte's register"""
    if state is None or state[HIGH] != {ENTRY}:
        return
    byte = ir.op("shl", (ir.zext(ir.Reg(high, 8), 16), ir.const(8, 8)), 16)
    low = ir.op("and", (ir.Reg(pair, 16), ir.const(0xFF, 16)), 16)
    # (what came in the low byte is nothing the function looks at)
    whole = byte if state[LOW] == {ENTRY} else ir.op("or", (byte, low), 16)

    def change(node):
        return whole if is_pair(node, pair) else None

    if isinstance(statement, ir.SetReg) and statement.index == pair:
        parts, rest, keep = dataflow.partial_write(statement)
        if keep:
            kept = ir.op("and", (ir.Reg(pair, 16), ir.const(keep, 16)), 16)
            statement.value = ir.op("or", (kept, ir.rebuild(rest, change)), 16)
            return
    ir.map_statement(statement, change)


def low_in_place(flow, function, results, pair, low):
    """The copies in register 'low' of the low byte of a parameter 'pair' whose high byte nobody reads, left out: what read
    the copy reads the parameter, which is still what came in there. The statements left out; none where something else
    may be in that register too, or a call, a jump or the way out takes the copy"""
    if {variable[2] for variable in flow.summaries[function.entry].reads if variable[:2] == ("r", pair)} != {LOW}:
        return []
    reaching = Reaching(flow, function, pair)
    copies = {id(statement): statement for block in function.blocks.values() for statement in block.statements
              if isinstance(statement, ir.SetReg) and statement.index == low
              and statement.value == ir.trunc(ir.Reg(pair, 16), 8)
              and reaching.at.get(id(statement), (None,))[LOW] == {ENTRY}}
    if not copies:
        return []
    into, waiting, at = {function.entry: frozenset([ENTRY])}, [function.entry], {}
    while waiting:
        label = waiting.pop()
        state, block = into[label], function.blocks[label]
        for statement in block.statements + [block.end]:
            at[id(statement)] = state
            if isinstance(statement, ir.SetReg) and statement.index == low:
                state = frozenset([id(statement)])
            elif isinstance(statement, (ir.Call, ir.Effect)):
                effect = flow.call_effect if isinstance(statement, ir.Call) else flow.effect
                _, written, always = effect(statement)
                if any(variable[:2] == ("r", low) for variable in written):
                    kept = frozenset() if any(variable[:2] == ("r", low) for variable in always) else state
                    state = kept | {OTHER}
        for successor in block.successors():
            old = into.get(successor)
            new = state if old is None else old | state
            if new != old:
                into[successor] = new
                waiting.append(successor)
    reading = []
    for block in function.blocks.values():
        for statement in block.statements + [block.end]:
            writes = at.get(id(statement))
            if writes is None or not writes & set(copies):
                continue
            taken = set(results) if isinstance(statement, (ir.Return, ir.InterruptReturn, ir.TailCall)) else set()
            if isinstance(statement, ir.Call):
                taken |= {variable[:2] for variable in flow.call_effect(statement)[0]}
            elif isinstance(statement, ir.Effect):
                taken |= {variable[:2] for variable in flow.effect(statement)[0]}
            elif isinstance(statement, ir.TailCall):
                taken |= {variable[:2] for variable in flow.combine([statement.target])[0]}
            if ("r", low) in taken:
                return []
            if reads_pair(statement, low):
                if not writes <= set(copies) or reaching.at[id(statement)][LOW] != {ENTRY}:
                    return []
                reading.append(statement)

    def change(node):
        return ir.trunc(ir.Reg(pair, 16), node.bits) if is_pair(node, low) else None

    for statement in reading:
        ir.map_statement(statement, change)
    for block in function.blocks.values():
        block.statements = [statement for statement in block.statements if id(statement) not in copies]
    return list(copies.values())


def changing(flow, built, taking):
    """The functions apply changes: those of 'taking' and their callers"""
    return [entry for entry, function in built.items() if entry in taking or any(
        target in taking for block in function.blocks.values() for statement in block.statements + [block.end]
        for target in targets_of(flow, statement))]


def apply(flow, built, taking, pair, high):
    """The functions of 'taking' (taking_high_byte) with the parameter in register 'high', and their callers, in place.
    Returns the statements put before the calls; the data flow and the signatures have to be worked out again."""
    put = []

    def taken_out(statements, origin):
        written = written_at(statements, pair)
        byte = ir.trunc(ir.op("shr", (ir.Reg(pair, 16), ir.const(8, 8)), 16), 8)
        statement = ir.SetReg(high, byte)
        statement.origin = origin if written is None else written
        put.append(statement)
        return statement

    for entry, function in built.items():
        reaching = taking.get(entry)
        at = reaching.at if reaching is not None else {}
        for block in function.blocks.values():
            statements = []
            for statement in block.statements + [block.end]:
                if any(target in taking for target in targets_of(flow, statement)):
                    new = taken_out(statements, getattr(statement, "origin", None))
                    read_from_byte(new, at.get(id(statement)), pair, high)
                    statements.append(new)
                read_from_byte(statement, at.get(id(statement)), pair, high)
                if statement is not block.end:
                    statements.append(statement)
            block.statements = statements
        if entry in taking and reaching is None:
            whole = ir.SetReg(pair, ir.op("shl", (ir.zext(ir.Reg(high, 8), 16), ir.const(8, 8)), 16))
            whole.origin = entry
            start = function.blocks[function.entry]
            start.statements = [whole] + start.statements
    return put
