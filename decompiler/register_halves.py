"""
Name:        register_halves.py
Description: a register that holds two halfwords, written a half at a time, as two variables, one for each half
             (memory.REGISTER_HALVES)
Version:     0.1.0
Created:     08-12-2026
Modified:    08-12-2026
Author:      Sebastian Toyos

Some code keeps two 16-bit values in one register: the song title's slide and its y (song_title_show loads both with
one long, moves the slide with "sub.h", stores both with one long and hands both to draw_text_at), or a sprite's two
x places (road_row_pair_draw swaps them with "rot #16"). The C read such a register as one 32-bit variable written a
half at a time, position = (position & ~0xFFFFu) | (uint16_t)(position - speed): the other half kept by a mask.

Here a web of such a register (the writes that reach the same reads, and those reads) is written as two variables
when every read of it is one of:
  - its low half (a truncation to 16 bits or less, or a mask of the low bits): the register's own variable;
  - its high half (>> 16): a register the function does not use at all, nor any call or effect in it (a local of
    the C, as memory.SCRATCH_OWN_WEBS picks one), which every write of the web keeps;
  - the whole value stored with one long at a place a register points at: two halfword stores, the low half first
    (the board's order), as the C already writes such a store into two fields;
  - the whole value a call, an effect or the function's way out reads: the two halves put back together right
    before it, (uint16_t)low | high << 16;
and every write of it is one of:
  - a write of the low half alone, (r & 0xFFFF0000) | x: a write of the whole low variable, the high one kept;
  - a long loaded from a place a register points at: two halfword loads, low and high;
  - the swap of the halves, "rot #16": the two variables swapped (through a temporary);
  - any other value of 32 bits, whose reads of the register are its low or high half: the low variable gets the
    value and the high one its high half.
No value of the register's from outside the web (what the function is handed, what a call or an effect leaves)
reaches its reads. What every call, effect and way out reads is what the original holds there; only the function's
own expressions read the halves apart.
"""
from v60 import ir

from . import cpu
from . import memory
from . import scratch_webs
from . import signatures

OWN, FOREIGN = "own", "foreign"
HIGH_MASK = 0xFFFF0000
# the webs split: [(function name, register, the high half's register, how many partial writes went)]
SPLIT = []


class Rejected(Exception):
    """A read or a write of the register the split does not take."""


def is_reg(node, register):
    return isinstance(node, ir.Reg) and node.index == register


def is_const(node, value):
    return isinstance(node, ir.Const) and node.value == value


def low_write(value, register):
    """X of a write of the low half alone, (r & 0xFFFF0000) | zext(X) with X of 16 bits, or None."""
    if not (isinstance(value, ir.Op) and value.name == "or" and value.bits == 32):
        return None
    for kept, written in (value.args, value.args[::-1]):
        if isinstance(kept, ir.Op) and kept.name == "and" and is_reg(kept.args[0], register) \
                and is_const(kept.args[1], HIGH_MASK) and isinstance(written, ir.Op) and written.name == "zext" \
                and written.args[0].bits == 16:
            return written.args[0]
    return None


def half_shift(node, name, register):
    return isinstance(node, ir.Op) and node.name == name and node.bits == 32 and is_reg(node.args[0], register) \
        and is_const(node.args[1], 16)


def is_swap(value, register):
    """True for (r << 16) | (r >> 16), "rot #16"."""
    if not (isinstance(value, ir.Op) and value.name == "or" and value.bits == 32):
        return False
    first, second = value.args
    return (half_shift(first, "shl", register) and half_shift(second, "shr", register)) \
        or (half_shift(first, "shr", register) and half_shift(second, "shl", register))


def register_place(address, register):
    """True for an address a register (not 'register') points at: a place of the state's, not a device's port at a
    constant address."""
    nodes = list(ir.walk(address))
    return any(isinstance(node, ir.Reg) for node in nodes) and not any(is_reg(node, register) for node in nodes)


def plus_two(address):
    if isinstance(address, ir.Op) and address.name == "add" and isinstance(address.args[1], ir.Const):
        return ir.op("add", (address.args[0], ir.Const(address.args[1].value + 2, 32)), 32)
    return ir.op("add", (address, ir.Const(2, 32)), 32)


def halves(node, register, high):
    """'node' with its reads of the register's high half read from 'high'; Rejected for a read of the whole value or
    of any other part."""
    if is_reg(node, register):
        raise Rejected("a read of the whole value")
    if isinstance(node, ir.Op):
        first = node.args[0] if node.args else None
        if is_reg(first, register):
            if node.name == "trunc" and node.bits <= 16:
                return node
            if node.name == "and" and isinstance(node.args[1], ir.Const) and node.args[1].value <= 0xFFFF:
                return node
            if half_shift(node, "shr", register):
                return ir.Reg(high, 32)
        args = tuple(halves(arg, register, high) for arg in node.args)
        return node if all(new is old for new, old in zip(args, node.args)) else ir.Op(node.name, args, node.bits)
    if isinstance(node, ir.Load):
        address = halves(node.address, register, high)
        return node if address is node.address else ir.Load(address, node.bits)
    return node


def implicit_read(flow, statement, register, results):
    """True where a call, an effect or the function's way out reads the register beyond the statement's expressions."""
    if isinstance(statement, (ir.Return, ir.InterruptReturn)):
        return ("r", register) in results
    return register in scratch_webs.statement_effect(flow, statement)[0]


def uses(function, flow, register, results):
    """{id(statement): (statement, the definitions reaching it)} for every statement that reads 'register', in its
    expressions or beyond them. A definition is (OWN, id(SetReg)) or (FOREIGN, ...)."""
    blocks = function.blocks
    found = {}

    def walk(state, block, record):
        for statement in block.statements + [block.end]:
            if record:
                explicit = any(is_reg(node, register) for expression in ir.statement_expressions(statement)
                               for node in ir.walk(expression))
                if explicit or implicit_read(flow, statement, register, results):
                    found[id(statement)] = (statement, frozenset(state))
            if isinstance(statement, ir.SetReg) and statement.index == register:
                state = {(OWN, id(statement))}
            else:
                _, writes, always = scratch_webs.statement_effect(flow, statement)
                if register in always:
                    state = {(FOREIGN, id(statement))}
                elif register in writes:
                    state = state | {(FOREIGN, id(statement))}
        return state

    start = {function.entry: frozenset([(FOREIGN, "entry")])}
    pending = [function.entry]
    while pending:
        label = pending.pop()
        state = walk(set(start[label]), blocks[label], False)
        for successor in blocks[label].successors():
            if successor not in blocks:
                continue
            merged = start.get(successor, frozenset()) | frozenset(state)
            if merged != start.get(successor):
                start[successor] = merged
                pending.append(successor)
    for label, block in blocks.items():
        if label in start:
            walk(set(start[label]), block, True)
    return found


def webs(function, flow, register, results):
    """[(ids of the web's SetReg statements, ids of the statements that read it)] for the webs only the function's own
    writes reach."""
    found = uses(function, flow, register, results)
    parent = {}

    def find(item):
        parent.setdefault(item, item)
        while parent[item] != item:
            parent[item] = parent[parent[item]]
            item = parent[item]
        return item

    spoiled = set()
    for statement_id, (statement, definitions) in found.items():
        own = [definition[1] for definition in definitions if definition[0] == OWN]
        # (a write of a part, or the swap, is the same value changed: one web with what it reads; a write of a whole
        # new value that reads the register, r = r * x, starts a web of its own, and its read is the web before's)
        if isinstance(statement, ir.SetReg) and statement.index == register                 and (low_write(statement.value, register) is not None or is_swap(statement.value, register)):
            own.append(id(statement))
        for definition in own:
            parent[find(definition)] = find(own[0])
        if any(definition[0] != OWN for definition in definitions):
            spoiled |= set(own)
    bad = {find(item) for item in spoiled}
    grouped = {}
    for statement_id, (statement, definitions) in found.items():
        if any(definition[0] != OWN for definition in definitions) or not definitions:
            continue
        root = find(next(iter(definitions))[1])
        if root not in bad:
            grouped.setdefault(root, (set(), set()))[1].add(statement_id)
    for item in list(parent):
        if find(item) in grouped:
            grouped[find(item)][0].add(item)
    return list(grouped.values())


def rewritten(statement, register, high, flow, results, writes, reads, apply=True):
    """The statements that take the place of 'statement' in a web split ('writes', 'reads': the web's ids), or
    Rejected; with 'apply' False, 'statement' itself is left as it is (a dry run)."""
    out = []
    if id(statement) in reads and implicit_read(flow, statement, register, results):
        # (the whole value put back together for what reads it beyond the statement's expressions)
        together = ir.op("or", (ir.zext(ir.trunc(ir.Reg(register, 32), 16), 32),
                                ir.op("shl", (ir.Reg(high, 32), ir.Const(16, 8)), 32)), 32)
        out.append(ir.SetReg(register, together))
    if id(statement) in writes:
        value = statement.value
        written = low_write(value, register)
        if written is not None:
            out.append(ir.SetReg(register, ir.zext(halves(written, register, high), 32)))
        elif is_swap(value, register):
            name = f"t{getattr(statement, 'origin', 0) or 0:06X}_halves"
            temp = ir.Temp(name, 16)
            out += [ir.SetTemp(temp, ir.trunc(ir.Reg(register, 32), 16)), ir.SetReg(register, ir.Reg(high, 32)),
                    ir.SetReg(high, ir.zext(temp, 32))]
        elif isinstance(value, ir.Load) and value.bits == 32 and register_place(value.address, register):
            out += [ir.SetReg(register, ir.zext(ir.Load(value.address, 16), 32)),
                    ir.SetReg(high, ir.zext(ir.Load(plus_two(value.address), 16), 32))]
        else:
            # (a new whole value: what it reads of the register is the web before's, unless the web reaches it, in
            # a loop, when it is a read of this one's like any other)
            if id(statement) in reads:
                changed = halves(value, register, high)
                if apply:
                    statement.value = changed
            out += [statement, ir.SetReg(high, ir.op("shr", (ir.Reg(register, 32), ir.Const(16, 8)), 32))]
    elif isinstance(statement, ir.Store) and statement.bits == 32 and is_reg(statement.value, register) \
            and register_place(statement.address, register):
        out += [ir.Store(statement.address, ir.trunc(ir.Reg(register, 32), 16), 16),
                ir.Store(plus_two(statement.address), ir.trunc(ir.Reg(high, 32), 16), 16)]
    else:
        changed = []
        for expression in ir.statement_expressions(statement):
            changed.append(halves(expression, register, high))
        if apply and any(new is not old for new, old in zip(changed, ir.statement_expressions(statement))):
            replacement = {id(old): new for old, new in zip(ir.statement_expressions(statement), changed)}
            ir.map_statement(statement, lambda node: replacement.get(id(node)))
        out.append(statement)
    for each in out:
        if each is not statement:
            each.origin = getattr(statement, "origin", None)
    return out


def two_halves(statement, register):
    """True for a write of a long loaded from a place a register points at, the swap of the halves, or a read of the
    high half (r >> 16) in the statement's expressions."""
    if isinstance(statement, ir.SetReg) and statement.index == register:
        value = statement.value
        if is_swap(value, register) or isinstance(value, ir.Load) and value.bits == 32                 and register_place(value.address, register):
            return True
    return any(half_shift(node, "shr", register) for expression in ir.statement_expressions(statement)
               for node in ir.walk(expression))


def split(function, flow, signature, name):
    """The webs of the registers memory.REGISTER_HALVES names for the function ('name') split in two (see the
    module's notes); True if one was."""
    results = signature.results
    # (not the context registers, whose webs the C carries between functions: signatures.CONTEXT)
    candidates = sorted({register for function_name, register in memory.REGISTER_HALVES if function_name == name}
                        - set(signatures.CONTEXT))
    if not candidates:
        return False
    taken = scratch_webs.used_registers(function, flow) | scratch_webs.registers_of(
        signature.params | signature.results) | set(signatures.CONTEXT)
    done = False
    for register in candidates:
        for writes, reads in webs(function, flow, register, results):
            partial = [statement for block in function.blocks.values() for statement in block.statements
                       if id(statement) in writes and low_write(statement.value, register) is not None]
            # (and something that holds two halves: a long loaded, the swap, a read of the high half; not a value
            # whose high half is only carried along to where the whole is read)
            statements = [statement for block in function.blocks.values() for statement in block.statements
                          + [block.end] if id(statement) in writes | reads]
            if not partial or not any(two_halves(statement, register) for statement in statements):
                continue
            free = [index for index in range(29) if cpu.kept(index) and index not in taken]
            if not free:
                return done
            high = free[0]
            plan = {}
            try:
                for block in function.blocks.values():
                    for statement in block.statements + [block.end]:
                        if id(statement) in writes or id(statement) in reads:
                            plan[id(statement)] = statement
                # a dry run first: nothing changes unless the whole web is taken
                for statement in plan.values():
                    rewritten(statement, register, high, flow, results, writes, reads, apply=False)
            except Rejected:
                continue
            for block in function.blocks.values():
                statements = []
                for statement in block.statements:
                    statements += rewritten(statement, register, high, flow, results, writes, reads) \
                        if id(statement) in plan else [statement]
                end = block.end
                if id(end) in plan:
                    *before, end = rewritten(end, register, high, flow, results, writes, reads)
                    statements += before
                block.statements = statements
                block.end = end
            taken.add(high)
            SPLIT.append((name, register, high, len(partial)))
            done = True
    return done


# the long loads merged into the write of their low half after them (memory.LOAD_HALF_MERGES): [(function name,
# register)]
MERGED = []


def merged_value(value, register, address):
    """'value' with its one write of the register's low half, (r & 0xFFFF0000) | zext(x), read from the long at
    'address' the register held: ((uint32_t)halfword at address + 2 << 16) | zext(x), x's reads of the register's low
    half the halfword at 'address'; None unless that is every read of the register in 'value'."""
    low = ir.Load(address, 16)
    found = []

    def change(node):
        if isinstance(node, ir.Op) and node.name == "trunc" and node.bits <= 16 and is_reg(node.args[0], register):
            return low if node.bits == 16 else ir.trunc(low, node.bits)
        written = low_write(node, register)
        if written is not None:
            found.append(node)
            high = ir.op("shl", (ir.zext(ir.Load(plus_two(address), 16), 32), ir.Const(16, 8)), 32)
            return ir.op("or", (high, ir.zext(written, 32)), 32)
        return None
    result = ir.rebuild(value, change)
    if len(found) != 1 or any(is_reg(node, register) for node in ir.walk(result)):
        return None
    return result


def merge_loads(function, name):
    """memory.LOAD_HALF_MERGES (the function's 'name' in it): r = the long at a, then in the same block r = f((r & 0xFFFF0000) | zext(x)) with x
    reading only r's low half, and nothing between reading or writing r, writing memory (a store, a call, an effect)
    or changing a register a's address reads: the second write reads the two halfwords at a and a + 2 itself,
    (high << 16) | zext(x), and the first goes (no other statement reads it): player_car_check_rivals' position,
    (segment << 16) | (uint16_t)(segment_fraction << 9). True if one was."""
    done = False
    for block in function.blocks.values():
        statements = block.statements
        dropped = set()
        for index, first in enumerate(statements):
            if not (isinstance(first, ir.SetReg) and isinstance(first.value, ir.Load) and first.value.bits == 32
                    and register_place(first.value.address, first.index)):
                continue
            register, address = first.index, first.value.address
            address_registers = {node.index for node in ir.walk(address) if isinstance(node, ir.Reg)}
            for second in statements[index + 1:]:
                reads = any(is_reg(node, register) for expression in ir.statement_expressions(second)
                            for node in ir.walk(expression))
                if isinstance(second, ir.SetReg) and second.index == register and reads:
                    value = merged_value(second.value, register, address)
                    if value is not None:
                        second.value = value
                        dropped.add(id(first))
                        MERGED.append((name, register))
                    break
                if reads or isinstance(second, (ir.Store, ir.Call, ir.Effect, ir.SetStack)) \
                        or isinstance(second, ir.SetReg) and second.index in address_registers | {register}:
                    break
        if dropped:
            block.statements = [statement for statement in statements if id(statement) not in dropped]
            done = True
    return done


def run(function, flow, signature, name):
    """memory.REGISTER_HALVES' splits and memory.LOAD_HALF_MERGES' merges in the function; True if one changed it."""
    changed = bool(memory.REGISTER_HALVES) and split(function, flow, signature, name)
    if name in memory.LOAD_HALF_MERGES:
        changed = merge_loads(function, name) or changed
    return changed
