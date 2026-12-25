"""
Name:        scratch_webs.py
Description: the webs of a scratch context register a function works out and reads itself, in a function where
             the register is the global variable, as a local of its own (memory.SCRATCH_OWN_WEBS)
Version:     0.1.0
Created:     08-12-2026
Modified:    08-12-2026
Author:      Sebastian Toyos

In a function where a scratch context register (signatures.SCRATCH_CONTEXT: OutRunners' R12, R14) is the global
variable (signatures.GLOBAL_USERS), variables.py makes the global variable of every web that carries a value between
functions: one that reaches the function's end, where the code that runs next may read it, is one. Most of the
draw routines' R12 is such a web: draw_object_between_segments puts the next projected segment's address in R12,
reads its scale and its point through it, and on the way where the scale is 0 leaves it there, so the C read the
segment through the global: PROJECTED_SEGMENT(r12)->scale.

Here such a web, when every read of it in the function's own expressions is a read of what the function put there
(no value of the register's when the function starts, none a call or an interrupt leaves, reaches them), is moved
to a register the function does not use at all, nor any call or effect in it: a local of the C (next_segment->scale).
Each write of it writes the local, and right after it the global variable gets the same value, so that everything
outside the function's own expressions (a call, an effect, the function's end) reads what it read before: what the
original leaves in the register is unchanged, only the function's own reads take the local. Where nothing outside
reads the global after a write, the copy is dead and cleanup.py takes it out.

This runs once the signatures are made (decompile.write_c): the data flow's summaries are those of the original,
in which the function does not write the local's register, as in the C, where a local is no caller's.
"""
from v60 import ir

from . import cpu
from . import memory
from . import signatures

OWN, FOREIGN = "own", "foreign"
# the ids of the writes of a link read by a walk of slots nothing tests (memory.SCRATCH_UNTESTED_WALKS), and the
# functions where such a write was moved
UNTESTED = set()
UNTESTED_MOVED = set()


def registers_of(variables):
    return {variable[1] for variable in variables if variable[0] == "r"}


def statement_effect(flow, statement):
    """(registers read, registers written, registers always written) by a call or an effect beyond its expressions."""
    if isinstance(statement, ir.Call):
        reads, writes, always = flow.call_effect(statement)
    elif isinstance(statement, ir.TailCall):
        reads, writes, always = flow.combine([statement.target & 0xFFFFFF])
    elif isinstance(statement, ir.Effect):
        reads, writes, always = flow.effect(statement)
    else:
        return set(), set(), set()
    return registers_of(reads), registers_of(writes), registers_of(always)


def global_call(flow, statement, register):
    """True for a call that reads 'register' where every function it may go to has it as the global variable (a call
    through a memory slot included)."""
    if not isinstance(statement, ir.Call) or register not in statement_effect(flow, statement)[0]:
        return False
    if statement.slot is not None:
        return True
    users = (signatures.GLOBAL_USERS or {}).get(register, ())
    return all(target in users for target in flow.call_targets(statement))


def used_registers(function, flow):
    """Every register the function's statements name, set, or a call or an effect in it reads or writes."""
    found = set()
    for block in function.blocks.values():
        for statement in block.statements + [block.end]:
            if isinstance(statement, ir.SetReg):
                found.add(statement.index)
            for expression in ir.statement_expressions(statement):
                found |= {node.index for node in ir.walk(expression) if isinstance(node, ir.Reg)}
            reads, writes, _ = statement_effect(flow, statement)
            found |= reads | writes
    return found


def reaching(function, flow, register):
    """{(id(statement), id(Reg node)): the definitions of 'register' reaching that read} for the reads in the
    function's own expressions, and the ids of the function's own writes that reach a way out or an effect that reads
    the register. A definition is (OWN, id(SetReg)) or (FOREIGN, ...): what the register held at the
    start, what a call or an effect may leave in it."""
    blocks = function.blocks
    escapes = set()

    def walk(state, block, reads=None):
        for statement in block.statements + [block.end]:
            if reads is not None and (isinstance(statement, (ir.Return, ir.TailCall, ir.InterruptReturn))
                                      or isinstance(statement, ir.Effect)
                                      and register in statement_effect(flow, statement)[0]
                                      or global_call(flow, statement, register)):
                # (what the code that runs next, an interrupt or a call that has the register as the global variable
                # reads: the global variable's; a web another call reads is one variables.py may carry in C,
                # memory.SCRATCH_HANDED, and is left to it)
                escapes.update(definition[1] for definition in state if definition[0] == OWN)
            if reads is not None:
                for expression in ir.statement_expressions(statement):
                    for node in ir.walk(expression):
                        if isinstance(node, ir.Reg) and node.index == register:
                            reads[(id(statement), id(node))] = (frozenset(state), statement)
            if isinstance(statement, ir.SetReg) and statement.index == register:
                state = {(OWN, id(statement))}
            else:
                _, writes, always = statement_effect(flow, statement)
                if register in always:
                    state = {(FOREIGN, id(statement))}
                elif register in writes:
                    state = state | {(FOREIGN, id(statement))}
        return state

    start = {function.entry: frozenset([(FOREIGN, "entry")])}
    pending = [function.entry]
    while pending:
        label = pending.pop()
        block = blocks[label]
        state = walk(set(start[label]), block)
        for successor in block.successors():
            if successor not in blocks:
                continue
            merged = start.get(successor, frozenset()) | frozenset(state)
            if merged != start.get(successor):
                start[successor] = merged
                pending.append(successor)
    reads = {}
    for label, block in blocks.items():
        if label in start:
            walk(set(start[label]), block, reads)
    return reads, escapes


def own_webs(function, flow, register):
    """The webs of 'register' that only the function's own writes reach in its own expressions, each with a read
    there, that reach a way out or an effect (the global variable's webs): [(ids of their SetReg statements, the (id(statement), id(Reg node)) of their reads)]. A read in a
    call's expressions (a call through a computed address) spoils its web: the data flow's summaries say what a call
    reads."""
    reads, escapes = reaching(function, flow, register)
    parent = {}

    def find(item):
        parent.setdefault(item, item)
        while parent[item] != item:
            parent[item] = parent[parent[item]]
            item = parent[item]
        return item

    # the writes of the register each temporary goes into, in its block (t = r12 >> 4; r12 = t)
    into = {}
    for block in function.blocks.values():
        temps = {}
        for statement in block.statements:
            if isinstance(statement, ir.SetTemp):
                temps[id(statement)] = statement.temp.name
        for statement in block.statements:
            if isinstance(statement, ir.SetReg) and statement.index == register:
                read_temps = {node.name for node in ir.walk(statement.value) if isinstance(node, ir.Temp)}
                for setter_id, name in temps.items():
                    if name in read_temps:
                        into.setdefault(setter_id, []).append(id(statement))
    spoiled = set()
    for key, (definitions, statement) in reads.items():
        own = [definition[1] for definition in definitions if definition[0] == OWN]
        # (a write that reads the register, or a temporary that does, is the same variable changed, r12 += 2: one
        # web with what it reads)
        if isinstance(statement, ir.SetReg) and statement.index == register:
            own.append(id(statement))
        elif own:
            own += into.get(id(statement), [])
        for definition in own:
            parent[find(definition)] = find(own[0])
        if any(definition[0] != OWN for definition in definitions) \
                or isinstance(statement, (ir.Call, ir.TailCall)):
            spoiled |= set(own)
    # (a constant in the register is the place CONTEXT_CONSTANTS reads the register's global as; a write of only some
    # parts is one of the web's, the rest it keeps read as any read is: of the web's, or of the global variable's,
    # which spoils it)
    for block in function.blocks.values():
        # (a link read into the register by a register the block then moves on by one link, link = [walker],
        # walker += 4, which the block's branch then tests against 0: a walk of a list, whose end closed_lists.py
        # finds by those statements alone; not a walk of slots nothing tests, road_tiles_change_update's pages)
        tested = {register}
        if memory.SCRATCH_UNTESTED_WALKS:
            tested = set()
        if memory.SCRATCH_UNTESTED_WALKS and isinstance(block.end, ir.Branch):
            names = {node.name for node in ir.walk(block.end.condition) if isinstance(node, ir.Temp)}
            tested = {statement.value.index for statement in block.statements if isinstance(statement, ir.SetTemp)
                      and statement.temp.name in names and isinstance(statement.value, ir.Reg)}
            tested |= {node.index for node in ir.walk(block.end.condition) if isinstance(node, ir.Reg)}
        walkers = {statement.index for statement in block.statements if isinstance(statement, ir.SetReg)
                   and statement.value == ir.op("add", (ir.Reg(statement.index), ir.Const(4, 32)), 32)}
        for statement in block.statements:
            if not isinstance(statement, ir.SetReg) or statement.index != register:
                continue
            value = statement.value
            if isinstance(value, ir.Temp):
                value = next((each.value for each in block.statements
                              if isinstance(each, ir.SetTemp) and each.temp.name == value.name), value)
            address = value.address if isinstance(value, ir.Load) else None
            if isinstance(address, ir.Reg) and address.index in walkers:
                if register in tested:
                    spoiled.add(id(statement))
                else:
                    UNTESTED.add(id(statement))
            if register in memory.CONTEXT_CONSTANTS and isinstance(statement.value, ir.Const):
                spoiled.add(id(statement))
    bad = {find(item) for item in spoiled}
    webs = {}
    for key, (definitions, _) in reads.items():
        if definitions and all(definition[0] == OWN for definition in definitions):
            root = find(next(iter(definitions))[1])
            if root not in bad:
                webs.setdefault(root, (set(), set()))[1].add(key)
    for item in list(parent):
        if find(item) in webs:
            webs[find(item)][0].add(item)
    # (only the webs that are the global variable: one that reaches no way out is a local already)
    return [web for web in webs.values() if web[0] & escapes]


def split(built, flow, found, function_names=None):
    """The functions' own webs of the scratch context registers moved to locals (see the module's notes):
    {function entry: {register: (the local's register, how many writes, how many reads, the function's name, the
    instructions of its writes)}} (names(): what symbols.txt names there in the register names the local).
    'function_names' is {entry: name}."""
    moved = {}
    for entry, function in built.items():
        globals_here = {index for index in signatures.SCRATCH_CONTEXT
                        if entry in (signatures.GLOBAL_USERS or {}).get(index, ())}
        if not globals_here:
            continue
        signature = found[entry]
        taken = used_registers(function, flow) | registers_of(signature.params | signature.results) | set(
            signatures.CONTEXT) | set(memory.REGISTER_ADDRESSES) | memory.REGISTER_ZERO_HIGH
        name = (function_names or {}).get(entry, getattr(function, "name", None))
        # (the functions whose register's kept values the profile says: theirs; SCRATCH_WALKS' walks are in their
        # own registers already, which the function then uses)
        globals_here -= {register for function_name, register in memory.SCRATCH_KEPT if function_name == name}
        for register in sorted(globals_here):
            webs = own_webs(function, flow, register)
            if not webs:
                continue
            free = [index for index in range(29) if cpu.kept(index) and index not in taken]
            if not free:
                continue
            other = free[0]
            taken.add(other)
            writes = set().union(*(web[0] for web in webs))
            read_keys = set().union(*(web[1] for web in webs))

            def renamed(node, statement_id):
                if isinstance(node, ir.Reg) and node.index == register and (statement_id, id(node)) in read_keys:
                    return ir.Reg(other, node.bits)
                return None
            for block in function.blocks.values():
                statements = []
                for statement in block.statements + [block.end]:
                    statement_id = id(statement)
                    if any(key[0] == statement_id for key in read_keys):
                        ir.map_statement(statement, lambda node, statement_id=statement_id: renamed(node, statement_id))
                    if statement is block.end:
                        continue
                    statements.append(statement)
                    if statement_id in writes:
                        statement.index = other
                        # (at no instruction of its own: what is found by the instruction that writes the register,
                        # a local line's name, a closed list's test, is the local's)
                        copy = ir.SetReg(register, ir.Reg(other, 32))
                        copy.origin = None
                        statements.append(copy)
                block.statements = statements
            spots = {getattr(statement, "origin", None) for block in function.blocks.values()
                     for statement in block.statements if id(statement) in writes}
            if writes & UNTESTED:
                UNTESTED_MOVED.add(name)
            moved.setdefault(entry, {})[register] = (other, len(writes), len(read_keys), name, spots)
    return moved


def names(moved, locals_, local_structs):
    """symbols.txt's local lines (load_names' locals and local_structs: {(function, spot, "rN"): name}) that name a
    write of a moved web by its register, made to name the local's register too."""
    for entry, registers in moved.items():
        for register, (other, _, _, name, spots) in registers.items():
            for table in (locals_, local_structs):
                for spot in spots:
                    key = (name, spot, f"r{register}")
                    if key in table:
                        table[(name, spot, f"r{other}")] = table[key]
