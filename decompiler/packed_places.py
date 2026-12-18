"""
Name:        packed_places.py
Description: two 16-bit values a function takes packed in one register (a text's place) as two parameters
             (memory.PACKED_PLACE_PARAMS)
Version:     0.1.0
Created:     18-12-2026
Modified:    18-12-2026
Author:      Sebastian Toyos

(step 9, t9g) OutRunners' text sprites take their place packed in one register: draw_text_sprites the y in R3's low
half and the x in its high one (it reads them as (uint16_t)place and (uint16_t)(place >> 16) and moves along the line
with place += 0x80000, x 8 more), draw_text_at the x in the low half and the y in the high one, a text record's order,
which it swaps ("rot #16") before handing it on. Their callers pack the two values into the register: a text record's
long, a constant y << 16 with an x written into the low half, a slide with the y kept in the high half, a table's long.
The C kept each as a 32-bit place written a half at a time, (place & ~0xFFFFu) | (uint16_t)(place + x).

memory.PACKED_PLACE_PARAMS = {function: (register, low half's register, high half's register)}: the function takes
the two halves of the packed register apart, one in the register itself and the other in a register no function of
the option and no caller of one uses, and no function such a caller calls writes (a local of the C's, as
register_halves picks one): one more parameter of the function's, printed right after the register's (order).

The signatures (widen, once they are made): the other register is an input of each function of the option in the data
flow's summaries, what a call of it reads, so that what its callers write there is kept for the call, and a parameter.
Once a function's web is split, a call of the option reads the low 16 bits of each of the two registers, so that its
variables of the halves are 16 bits (the split makes every function of the option read no more: check_used stops the
decompile where one is not split); before, the whole register, whose high half is the other value (narrowed).

The split (split, each function's IR, right after register_halves'): the web of the register that reaches a call of a
function of the option, and in a function of the option the web of what it is handed, become two values, as
register_halves splits a web (its kinds: a write of the low half alone, a long loaded from a place a register points
at, a long stored there, any other read of a half, a new whole value), each value of the web with its halves in the
register and the other one in one of two placements, the register the low half or the other one: what the function is
handed and what a call of the option reads in the placement the option gives, the swap ("rot #16") between two values
in the other placement from the one before it (the same two registers, now read the other way: no statement at all),
every other write and read in the placement of the values it reads. And with these kinds too:
  - a call of a function of the option reads both registers as they are: nothing put back together;
  - the step, r += K where K's low half is 0 (a constant, or a register whose one value there is such a constant): the
    high half's register += K >> 16, the low half untouched (draw_text_sprites' x 8 more each character);
  - a new whole value X << 16: the low half 0, the high half X's low 16 bits;
  - the halves put back together, r = (uint16_t)r | k << 16 (register_halves' own, before a call): the high half k;
  - a copy of the long into a stack slot and its reload: two halfword slots, low and high;
  - a long loaded into a temp (an instruction that moves its source register on after the load): two halfword temps.
Refused where a value from outside the function (or, in a function of the option, other than what it is handed) reaches
the web, where the web meets another value of the register, where something other than a call of the option reads the
whole value, where a value is wanted in both placements, or where a stack slot or a temp holds more than the web's long.
"""
import copy

from v60 import ir

from . import cpu
from . import dataflow
from . import memory
from . import register_halves
from . import signatures

WIDENED = {}    # entry -> name: the functions whose summaries took the other register
# the webs split: [(function name, register, other register, statements rewritten, True where the function is of the
# option)]
TAKEN = []
ANCHOR = "anchor"    # (the placements' fixed point: the register the low half is parity 0)
HIGH_PARTS = 0xFFFF0000    # (dataflow's part of a register that is its high half)
# entry -> (its summary as widen makes it, the same reading 16 bits of each register): the second while the function
# being written has had its web split (and once every function has), the first before (narrowed)
SUMMARIES = {}
FLOW = []


def refuse(name, text):
    raise SystemExit(f"PACKED_PLACE_PARAMS: {name}: {text}")


def check_options():
    """The option's shape: function name -> (register, low half's register, high half's register), the register one
    of the two, three registers the passes keep."""
    for name, value in sorted(memory.PACKED_PLACE_PARAMS.items()):
        if not (isinstance(name, str) and isinstance(value, tuple) and len(value) == 3
                and all(isinstance(register, int) for register in value)):
            raise SystemExit(f"PACKED_PLACE_PARAMS: {name!r}: no (register, low half's register, high half's register)")
        register, low, high = value
        if low == high or register not in (low, high) or not cpu.kept(low) or not cpu.kept(high):
            refuse(name, f"R{low} and R{high} are no two registers the passes keep, one of them R{register}")


def other(name):
    """The register a function of the option takes the half that is not in its own register in."""
    register, low, high = memory.PACKED_PLACE_PARAMS[name]
    return high if low == register else low


def parity(name):
    """0 where the function takes the low half in its register, 1 where the high one."""
    register, low, _high = memory.PACKED_PLACE_PARAMS[name]
    return 0 if low == register else 1


def is_reg(node, register):
    return isinstance(node, ir.Reg) and node.index == register


def mentions(function, register):
    """True where the function's own statements write or read the register."""
    for block in function.blocks.values():
        for statement in block.statements + [block.end]:
            if isinstance(statement, ir.SetReg) and statement.index == register or any(
                    is_reg(node, register) for expression in ir.statement_expressions(statement)
                    for node in ir.walk(expression)):
                return True
    return False


def calls_of(built, flow):
    """{callee entry: {caller entry: [call statements]}} of every call and tail call of the program's functions."""
    found = {}
    for entry, function in built.items():
        for block in function.blocks.values():
            for statement in block.statements + [block.end]:
                if isinstance(statement, ir.TailCall):
                    targets = [statement.target & 0xFFFFFF] if statement.target is not None else []
                elif isinstance(statement, ir.Call):
                    try:
                        targets = flow.call_targets(statement)
                    except ValueError:
                        targets = []
                else:
                    continue
                for target in targets:
                    found.setdefault(target, {}).setdefault(entry, []).append(statement)
    return found


def widen(built, flow, found, names):
    """Decompile.py, once the signatures are made: each function's other register an input of its in the data flow's
    summaries and a parameter of its; refused where it is one the function or a caller of it uses."""
    check_options()
    WIDENED.clear(), TAKEN.clear(), SUMMARIES.clear(), FLOW.clear()    # (this decompile's own: none of one before it)
    if not memory.PACKED_PLACE_PARAMS:
        return
    by_name = {name: entry for entry, name in names.items()}
    calls = calls_of(built, flow)
    for name, (register, _low, _high) in sorted(memory.PACKED_PLACE_PARAMS.items()):
        extra = other(name)
        entry = by_name.get(name)
        if entry is None or entry not in found or entry not in built:
            raise SystemExit(f"PACKED_PLACE_PARAMS: {name} is no function of the program's")
        signature = found[entry]
        if ("r", register) not in signature.params:
            refuse(name, f"R{register} is no parameter of its")
        if ("r", register) in signature.results:
            refuse(name, f"R{register} handed back")
        if extra in signatures.CONTEXT or ("r", extra) in signature.params | signature.results \
                or mentions(built[entry], extra):
            refuse(name, f"R{extra} one of its own")
        callers = calls.get(entry, {})
        if not callers:
            refuse(name, "no function calls it")
        for caller, statements in sorted(callers.items()):
            caller_name = names.get(caller, f"{caller:06X}")
            if any(isinstance(statement, ir.Call) and statement.slot is not None for statement in statements):
                refuse(name, f"called through a slot by {caller_name}, which hands it nothing")
            own = caller_name in memory.PACKED_PLACE_PARAMS
            if own and (memory.PACKED_PLACE_PARAMS[caller_name][0], other(caller_name)) != (register, extra):
                refuse(name, f"called by {caller_name}, of the option with other registers")
            if not own and ("r", extra) in found[caller].params | found[caller].results \
                    or mentions(built[caller], extra):
                refuse(name, f"R{extra} one of {caller_name}'s own")
            if any(variable[0] == "r" and variable[1] == extra for variable in flow.summaries[caller].writes):
                # (what a function it calls leaves there would reach the call: the C would keep what made it)
                refuse(name, f"R{extra} written by what {caller_name} calls")
        summary = flow.summaries[entry]    # (what a call of it reads: its callers keep what they write there)
        summary.reads |= dataflow.register_parts(extra, dataflow.FULL)
        summary.base |= dataflow.register_parts(extra, dataflow.FULL)
        narrow = copy.copy(summary)    # (and once split, 16 bits of each: what its callers' variables of them hold)
        narrow.reads = summary.reads - dataflow.register_parts(register, HIGH_PARTS) \
            - dataflow.register_parts(extra, HIGH_PARTS)
        narrow.base = summary.base - dataflow.register_parts(register, HIGH_PARTS) \
            - dataflow.register_parts(extra, HIGH_PARTS)
        SUMMARIES[entry] = (summary, narrow)
        WIDENED[entry] = name
    FLOW.append(flow)
    for entry, name in WIDENED.items():    # (then the parameter: once every caller is checked)
        found[entry].params = set(found[entry].params) | {("r", other(name))}


def order(entry, values):
    """'values' (a function's parameters in the registers' order, emit.by_value) with the other register of a function
    of the option right after its register: the two halves side by side."""
    name = WIDENED.get(entry)
    if name is None:
        return values
    register, extra = memory.PACKED_PLACE_PARAMS[name][0], other(name)
    if ("r", register) not in values or ("r", extra) not in values:
        return values
    values = [value for value in values if value != ("r", extra)]
    at = values.index(("r", register)) + 1
    return values[:at] + [("r", extra)] + values[at:]


def callee_of(statement, names):
    """The name of the function of the option a call or tail call (not through a slot) goes to, or None."""
    if isinstance(statement, ir.TailCall) or isinstance(statement, ir.Call) and statement.slot is None:
        target = getattr(statement, "target", None)
        if target is not None:
            name = names.get(target & 0xFFFFFF)
            return name if name in memory.PACKED_PLACE_PARAMS else None
    return None


def step_of(value, register, statement, function, flow, results):
    """K of a step r = r + K whose K's low half is 0 (a constant, or a register whose one definition reaching the
    statement is such a constant), or None."""
    if not (isinstance(value, ir.Op) and value.name == "add" and value.bits == 32 and len(value.args) == 2):
        return None
    for kept, added in (value.args, value.args[::-1]):
        if not is_reg(kept, register):
            continue
        if isinstance(added, ir.Const) and added.value & 0xFFFF == 0:
            return added.value
        if isinstance(added, ir.Reg) and added.index != register:
            reached = register_halves.uses(function, flow, added.index, results).get(id(statement))
            definitions = reached[1] if reached is not None else ()
            if len(definitions) == 1 and next(iter(definitions))[0] == register_halves.OWN:
                made = next(iter(definitions))[1]
                write = next((each for block in function.blocks.values() for each in block.statements
                              if id(each) == made), None)
                if isinstance(write, ir.SetReg) and isinstance(write.value, ir.Const) \
                        and write.value.value & 0xFFFF == 0:
                    return write.value.value
    return None


def put_together(value, register):
    """k of the halves put back together, r = zext(trunc(r, 16)) | k << 16 (register_halves' own), or None."""
    if not (isinstance(value, ir.Op) and value.name == "or" and value.bits == 32 and len(value.args) == 2):
        return None
    for low, high in (value.args, value.args[::-1]):
        if isinstance(low, ir.Op) and low.name == "zext" and isinstance(low.args[0], ir.Op) \
                and low.args[0].name == "trunc" and low.args[0].bits == 16 and is_reg(low.args[0].args[0], register) \
                and isinstance(high, ir.Op) and high.name == "shl" and high.bits == 32 \
                and isinstance(high.args[0], ir.Reg) and high.args[0].index != register \
                and isinstance(high.args[1], ir.Const) and high.args[1].value == 16:
            return high.args[0].index
    return None


def shifted(value):
    """X of a new whole value X << 16 (its low half 0), or None."""
    if isinstance(value, ir.Op) and value.name == "shl" and value.bits == 32 and isinstance(value.args[1], ir.Const) \
            and value.args[1].value == 16:
        return value.args[0]
    return None


def kept_part(statement, register, function, flow, results):
    """True for a write of the register that keeps a part of its value: a write of the low half alone, the swap, the
    step, the halves put back together."""
    if not (isinstance(statement, ir.SetReg) and statement.index == register):
        return False
    value = statement.value
    return register_halves.low_write(value, register) is not None or register_halves.is_swap(value, register) \
        or step_of(value, register, statement, function, flow, results) is not None \
        or put_together(value, register) is not None


def stack_nodes(function):
    """[(statement, offset, bits, True for a write)] of every stack slot the function writes or reads."""
    found = []
    for block in function.blocks.values():
        for statement in block.statements + [block.end]:
            if isinstance(statement, ir.SetStack):
                found.append((statement, statement.offset, statement.bits, True))
            for expression in ir.statement_expressions(statement):
                for node in ir.walk(expression):
                    if isinstance(node, ir.Stack):
                        found.append((statement, node.offset, node.bits, False))
    return found


def check_slot(function, offset, register, writes):
    """Rejected unless the stack slot at 'offset' is written once, by the web's copy, read only by the web's reloads,
    and no other slot overlaps it."""
    nodes = stack_nodes(function)
    for statement, at, bits, written in nodes:
        if at == offset and bits == 32 and (written and is_reg(statement.value, register)
                                            or not written and isinstance(statement, ir.SetReg)
                                            and statement.index == register and id(statement) in writes
                                            and isinstance(statement.value, ir.Stack)):
            continue
        if at < offset + 4 and offset < at + bits // 8:
            raise register_halves.Rejected(f"the stack slot {offset} holds more than the web's long")
    if sum(1 for _statement, at, _bits, written in nodes if written and at == offset) != 1:
        raise register_halves.Rejected(f"the stack slot {offset} holds more than the web's long")


def temp_load(statement, register, function):
    """The SetTemp of a long the web's write r = t takes from a temp: t = Load(place, 32) in the same block before
    it, a place a register points at, t read nowhere else; or Rejected."""
    temp = statement.value
    for block in function.blocks.values():
        listed = block.statements + [block.end]
        if not any(each is statement for each in listed):
            continue
        before = listed[:next(at for at, each in enumerate(listed) if each is statement)]
        sets = [each for each in before if isinstance(each, ir.SetTemp) and each.temp.name == temp.name]
        reads = sum(1 for each_block in function.blocks.values() for each in each_block.statements + [each_block.end]
                    for expression in ir.statement_expressions(each) for node in ir.walk(expression)
                    if isinstance(node, ir.Temp) and node.name == temp.name)
        if len(sets) == 1 and isinstance(sets[0].value, ir.Load) and sets[0].value.bits == 32 \
                and register_halves.register_place(sets[0].value.address, register) and reads == 1:
            return sets[0]
    raise register_halves.Rejected(f"R{register}'s long from the temp {temp.name} held otherwise than loaded once")


def renamed(statement, register, extra, target, reads):
    """A copy of 'statement' with the register's reads (where 'reads') and its write (where 'target') in 'extra'."""
    statement = copy.copy(statement)
    if reads:
        ir.map_statement(statement, lambda node: ir.Reg(extra, node.bits) if is_reg(node, register) else None)
    if target:
        statement.index = extra
    return statement


class Web:
    """The web of 'register' a function splits, with its placements (parity 0: the low half in the register itself, 1:
    in 'extra'): union-find over the web's definitions with each one's parity to its root."""

    def __init__(self, name, register, extra):
        self.name, self.register, self.extra = name, register, extra
        self.parent = {}

    def find(self, item):
        self.parent.setdefault(item, (item, 0))
        root, bit = self.parent[item]
        if root == item:
            return item, 0
        top, more = self.find(root)
        self.parent[item] = (top, bit ^ more)
        return top, bit ^ more

    def join(self, first, second, bit):
        """The placements of 'first' and 'second' differ by 'bit'."""
        (one, a), (two, b) = self.find(first), self.find(second)
        if one == two:
            if a ^ b != bit:
                refuse(self.name, f"R{self.register}'s halves wanted in both of R{self.register} and R{self.extra}")
            return
        if two == ANCHOR:
            one, two, a, b = two, one, b, a
        self.parent[two] = (one, a ^ b ^ bit)

    def placement(self, definition):
        """(the low half's register, the high half's) of a definition of the web's."""
        root, bit = self.find(definition)
        if root != ANCHOR:    # (a part of the web nothing fixes: the register the low half, as register_halves)
            self.join(definition, ANCHOR, 0)
            root, bit = self.find(definition)
        return (self.register, self.extra) if bit == 0 else (self.extra, self.register)


def rewritten(statement, web, place_in, place_out, function, flow, results, writes, reads, names, temps, apply):
    """The statements that take the place of 'statement' in the web ('writes', 'reads': ids), reading the web's halves
    where 'place_in' puts them and writing them where 'place_out' does, or Rejected; 'temps' {id(SetTemp): its two
    halfword SetTemps} gathers the temps' splits; with 'apply' False nothing changes."""
    register = web.register
    out = None
    if id(statement) in reads and callee_of(statement, names) is not None:
        return [statement]    # (a call of the option: it reads both, in the placement the option gives)
    if isinstance(statement, ir.SetReg) and statement.index == register and id(statement) in writes:
        value = statement.value
        low, high = place_out
        step = step_of(value, register, statement, function, flow, results)
        joined = put_together(value, register)
        moved = shifted(value)
        if register_halves.is_swap(value, register) and id(statement) in reads:
            if place_in == place_out:
                raise register_halves.Rejected(f"R{register}'s swap between two values in one placement")
            return []    # (the same two registers read the other way from here)
        if step is not None:
            out = [ir.SetReg(high, ir.zext(ir.op("add", (ir.trunc(ir.Reg(high, 32), 16), ir.Const(step >> 16, 16)),
                                                 16), 32))]
        elif joined is not None:
            if joined in (register, web.extra):
                raise register_halves.Rejected(f"R{register}'s halves put together from R{joined}")
            out = [ir.SetReg(high, ir.Reg(joined, 32))]
        elif moved is not None and id(statement) not in reads:
            out = [ir.SetReg(low, ir.Const(0, 32)), ir.SetReg(high, ir.zext(ir.trunc(moved, 16), 32))]
            if low == register:    # (X may read the register: the high half from it first)
                out.reverse()
        elif isinstance(value, ir.Stack) and value.bits == 32:
            check_slot(function, value.offset, register, writes)
            out = [ir.SetReg(low, ir.zext(ir.Stack(value.offset, 16), 32)),
                   ir.SetReg(high, ir.zext(ir.Stack(value.offset + 2, 16), 32))]
        elif isinstance(value, ir.Temp) and value.bits == 32:
            loaded = temp_load(statement, register, function)
            low_temp, high_temp = ir.Temp(value.name + "_low", 16), ir.Temp(value.name + "_high", 16)
            address = loaded.value.address
            temps[id(loaded)] = [ir.SetTemp(low_temp, ir.Load(address, 16)),
                                 ir.SetTemp(high_temp, ir.Load(register_halves.plus_two(address), 16))]
            for each in temps[id(loaded)]:
                each.origin = getattr(loaded, "origin", None)
            out = [ir.SetReg(low, ir.zext(low_temp, 32)), ir.SetReg(high, ir.zext(high_temp, 32))]
    elif isinstance(statement, ir.SetStack) and statement.bits == 32 and is_reg(statement.value, register) \
            and id(statement) in reads:
        check_slot(function, statement.offset, register, writes)
        low, high = place_in
        out = [ir.SetStack(statement.offset, ir.trunc(ir.Reg(low, 32), 16), 16),
               ir.SetStack(statement.offset + 2, ir.trunc(ir.Reg(high, 32), 16), 16)]
    if out is not None:
        for each in out:
            each.origin = getattr(statement, "origin", None)
        return out
    if id(statement) in reads and register_halves.implicit_read(flow, statement, register, results):
        raise register_halves.Rejected(f"R{register} read whole by {type(statement).__name__} at "
                                       f"{getattr(statement, 'origin', None) or 0:06X}")
    # (register_halves' kinds, in the placement: the low half's register the one it splits)
    place = place_out if id(statement) in writes else place_in
    if place[0] == register:
        return register_halves.rewritten(statement, register, web.extra, flow, results, writes, reads, apply)
    target = isinstance(statement, ir.SetReg) and statement.index == register and id(statement) in writes
    copied = renamed(statement, register, web.extra, target, id(statement) in reads)
    copied.origin = getattr(statement, "origin", None)
    return register_halves.rewritten(copied, web.extra, register, flow, results,
                                     writes | ({id(copied)} if id(statement) in writes else set()),
                                     reads | ({id(copied)} if id(statement) in reads else set()), apply)


def split(function, flow, signature, name, names):
    """The function's web of the register that reaches a call of a function of the option, or that it is handed
    when it is of the option itself, split in two (see the module's notes); True if there was one."""
    results = signature.results
    statements = [statement for block in function.blocks.values() for statement in block.statements + [block.end]]
    calls = [statement for statement in statements if callee_of(statement, names) is not None]
    own = name in memory.PACKED_PLACE_PARAMS
    pairs = {(memory.PACKED_PLACE_PARAMS[callee][0], other(callee)) for callee in
             [callee_of(call, names) for call in calls] + ([name] if own else [])}
    if not pairs:
        return False
    if len(pairs) != 1:
        refuse(name, "calls functions of the option with other registers")
    register, extra = next(iter(pairs))
    if not own and (("r", extra) in signature.params | signature.results
                    or any(isinstance(statement, ir.SetReg) and statement.index == extra for statement in statements)):
        refuse(name, f"R{extra} one of its own")
    found = register_halves.uses(function, flow, register, results)
    for call in calls:
        if id(call) not in found:
            refuse(name, f"a call of {callee_of(call, names)} that is handed no R{register}")
    handed = (register_halves.FOREIGN, "entry")
    by_id = {id(statement): statement for statement in statements}
    reads = {id(call) for call in calls}
    definitions = {handed} if own else set()
    changed = True
    while changed:
        changed = False
        for read in list(reads):
            for definition in found[read][1]:
                if definition[0] != register_halves.OWN and not (own and definition == handed):
                    refuse(name, f"R{register} that reaches a call of the option comes from outside the function")
                if definition not in definitions:
                    definitions.add(definition)
                    changed = True
        for definition in list(definitions):
            write = by_id.get(definition[1]) if definition[0] == register_halves.OWN else None
            if write is not None and id(write) not in reads and id(write) in found \
                    and kept_part(write, register, function, flow, results):
                reads.add(id(write))
                changed = True
        for read, (_statement, reached) in found.items():
            if read not in reads and reached & definitions:
                reads.add(read)
                changed = True
    for read in reads:
        if not found[read][1] <= definitions:
            refuse(name, f"R{register} read where the web meets another value")
    writes = {definition[1] for definition in definitions if definition[0] == register_halves.OWN}
    # the placements: what the function is handed and what each call of the option reads as the option says, the
    # swap's value in the other placement from the one it reads, every other read and write in its values' one
    web = Web(name, register, extra)
    if own:
        web.join(handed, ANCHOR, parity(name))
    order_of = {id(statement): at for at, statement in enumerate(statements)}
    for read in sorted(reads, key=order_of.get):
        statement, reached = found[read]
        first = next(iter(reached))
        for definition in reached:
            web.join(definition, first, 0)
        callee = callee_of(statement, names)
        if callee is not None:
            web.join(first, ANCHOR, parity(callee))
        elif read in writes:
            swap = register_halves.is_swap(statement.value, register)
            web.join((register_halves.OWN, read), first, 1 if swap else 0)

    def places(statement):
        reached = found[id(statement)][1] if id(statement) in reads else ()
        place_in = web.placement(next(iter(reached))) if reached else None
        place_out = web.placement((register_halves.OWN, id(statement))) if id(statement) in writes else place_in
        return place_in or place_out, place_out

    plan = [statement for statement in statements if id(statement) in writes | reads]
    temps = {}
    try:
        for statement in plan:    # (a dry run first: nothing changes unless the whole web is taken)
            rewritten(statement, web, *places(statement), function, flow, results, writes, reads, names, temps, False)
    except register_halves.Rejected as rejected:
        refuse(name, str(rejected))
    temps = {}
    planned = {id(statement): places(statement) for statement in plan}
    for block in function.blocks.values():
        new = []
        for statement in block.statements:
            new += rewritten(statement, web, *planned[id(statement)], function, flow, results, writes, reads, names,
                             temps, True) if id(statement) in planned else [statement]
        end = block.end
        if id(end) in planned:
            *before, end = rewritten(end, web, *planned[id(end)], function, flow, results, writes, reads, names,
                                     temps, True)
            new += before
        block.statements = new
        block.end = end
    for block in function.blocks.values():    # (the temps' loads, two halfwords each: once the web is rewritten)
        block.statements = [each for statement in block.statements
                            for each in temps.get(id(statement), [statement])]
    TAKEN.append((name, register, extra, len(plan), own))
    return True


def narrowed(narrow):
    """The summaries of the functions of the option the data flow has: what a call reads of the packed register, the
    whole of it (before the calling function's web is split: its high half is the other value) or 16 bits of each of
    the two registers (after)."""
    for entry, pair in SUMMARIES.items():
        FLOW[0].summaries[entry] = pair[1 if narrow else 0]


def begin():
    """Decompile.py, before each function is cleaned up: the whole register, until its web is split."""
    narrowed(False)


def run(function, flow, signature, name, names):
    """The split (decompile.py's per-function hook, after register_halves'); True if it changed the function."""
    if not memory.PACKED_PLACE_PARAMS or not split(function, flow, signature, name, names):
        return False
    narrowed(True)    # (its cleanup again: what it hands a call of the option is two halfwords now)
    return True


def check_used():
    """After the C: every function of the option had its web split."""
    for name in sorted(set(memory.PACKED_PLACE_PARAMS) - {row[0] for row in TAKEN if row[4]}):
        raise SystemExit(f"PACKED_PLACE_PARAMS: {name}: no web of its place split")
    narrowed(True)
