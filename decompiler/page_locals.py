"""
Name:        page_locals.py
Description: pointers into one record that the code swaps or copies by their low halves, as whole pointers
             (memory.PAGE_LOCAL_POINTERS)
Version:     0.1.0
Created:     10-12-2026
Modified:    10-12-2026
Author:      Sebastian Toyos

Some code keeps several pointers into one record that lies inside one 64 KB page (race_car_draw's riders and sprays,
places of current_object, an object of 0x100 bytes at a multiple of 0x100) and swaps or copies them by their low
halves alone ("xch.h R28, R27", "mov.h R27, R28"): the high half is the page's on both sides. The IR writes such a
copy as a write of the low half, (r & 0xFFFF0000) | x, or, where nothing reads the high half after it, as the low
half alone, zext(x); the C read it as pointer_to(LINKED(address_of(second_rider), (uint16_t)address_of(first_rider))).

Here such writes are the copy of the whole pointer (second_rider = first_rider) where every value they put together
is proved to be an address inside the record: the function's base register (memory.PAGE_LOCAL_POINTERS) holds the
record's start all along (nothing in the function writes it), and a value is inside the record when it is
  - the base plus a constant less than the record's size (r = base + 0x90);
  - one of the writes taken here (a greatest fixed point: a write is taken while every definition that reaches the
    values it reads is a base place or a write taken);
  - a temporary the code keeps the low half of such a value in ("xch.h" through a temporary), read only by the writes
    taken: it keeps the whole value.
A write of the low half alone (zext(x)) is taken only where every read it reaches is of the low half (a truncation to
16 bits or less), and the register is none of the function's results nor a context register, the function is no
interrupt's, and no call, tail call or effect in it reads the register: the whole value it now holds is read nowhere
else.

This runs once the signatures are made (decompile.write_c), after register_halves: the data flow's summaries are
the original's, in which the function writes the low halves.
"""
from v60 import ir

from . import memory
from . import scratch_webs
from . import signatures

DONE = set()    # the functions something was written in (decompile.py stops on one named where nothing was)
KEPT = set()    # (function, register) of memory.PAGE_KEPT_WRITES written whole

HIGH = 0xFFFF0000


def base_place(value, base, size):
    """True for the base register plus a constant inside the record: add32(base, c), 0 <= c < size."""
    if not (isinstance(value, ir.Op) and value.name == "add" and value.bits == 32):
        return False
    first, second = value.args
    if isinstance(first, ir.Const):
        first, second = second, first
    return isinstance(first, ir.Reg) and first.index == base and isinstance(second, ir.Const) \
        and 0 <= second.value < size


def low_source(node):
    """The 16-bit value a write of a low half puts there: a register's low half (the Reg node) or a 16-bit temporary
    (the Temp node); None for any other."""
    if isinstance(node, ir.Op) and node.name == "trunc" and node.bits == 16 and isinstance(node.args[0], ir.Reg) \
            and node.args[0].bits == 32:
        return node.args[0]
    if isinstance(node, ir.Temp) and node.bits == 16:
        return node
    return None


def write_of(statement):
    """(kind, kept, source) for a write of a low half: ("partial", the Reg node of (r & 0xFFFF0000), the source) for
    r = (r & 0xFFFF0000) | x, ("low", None, the source) for r = zext(x), x a low_source; None for any other
    statement."""
    if not isinstance(statement, ir.SetReg):
        return None
    value = statement.value
    if isinstance(value, ir.Op) and value.name == "zext" and value.bits == 32:
        source = low_source(value.args[0])
        return ("low", None, source) if source is not None else None
    if not (isinstance(value, ir.Op) and value.name == "or" and value.bits == 32):
        return None
    for kept, written in (value.args, value.args[::-1]):
        if isinstance(kept, ir.Op) and kept.name == "and" and kept.args[1] == ir.Const(HIGH, 32) \
                and isinstance(kept.args[0], ir.Reg) and kept.args[0].index == statement.index \
                and isinstance(written, ir.Op) and written.name == "zext" and written.bits == 32:
            source = low_source(written.args[0])
            if source is not None:
                return "partial", kept.args[0], source
    return None


def parents(expression):
    """{id(node): its parent} of every node inside 'expression'."""
    found = {}
    for node in ir.walk(expression):
        for child in ir.children(node):
            found[id(child)] = node
    return found


def run(function, flow, signature, name):
    """memory.PAGE_LOCAL_POINTERS' rewrite in the function 'name' (the module's notes), 'signature' its signature; the
    number of writes it made whole copies (0: none)."""
    if name not in memory.PAGE_LOCAL_POINTERS:
        return 0
    base, size = memory.PAGE_LOCAL_POINTERS[name]
    if size & (size - 1) or not 0 < size <= 0x10000:
        raise SystemExit(f"PAGE_LOCAL_POINTERS: {name}'s record of 0x{size:X} bytes is no power of two up to a 64 KB "
                         "page")
    statements = [(block, statement) for block in function.blocks.values()
                  for statement in block.statements + ([block.end] if block.end is not None else [])]
    for _block, statement in statements:
        if isinstance(statement, ir.SetReg) and statement.index == base \
                or base in scratch_webs.statement_effect(flow, statement)[1]:
            return 0    # (the base register is not the record's start all along)

    places = {id(statement) for _block, statement in statements
              if isinstance(statement, ir.SetReg) and base_place(statement.value, base, size)}
    writes = {}
    temps = {}    # the temporary's name -> (its SetTemp, the Reg node of the low half it keeps)
    for block, statement in statements:
        found = write_of(statement)
        if found is not None:
            writes[id(statement)] = (statement,) + found
        if isinstance(statement, ir.SetTemp) and statement.temp.bits == 16:
            source = low_source(statement.value)
            if isinstance(source, ir.Reg):
                if statement.temp.name in temps:
                    temps[statement.temp.name] = None    # (set twice: none of these)
                else:
                    temps[statement.temp.name] = (statement, source)
    if not writes:
        return 0
    registers = {write[0].index for write in writes.values()}
    for write in writes.values():
        if isinstance(write[3], ir.Reg):
            registers.add(write[3].index)
    for entry in temps.values():
        if entry is not None:
            registers.add(entry[1].index)
    reaching = {register: scratch_webs.reaching(function, flow, register) for register in registers}
    # (the registers whose whole value something beyond the function's own expressions reads)
    called = scratch_webs.registers_of(signature.results) | set(signatures.CONTEXT)
    for _block, statement in statements:
        called |= scratch_webs.statement_effect(flow, statement)[0]
    passed = any(isinstance(statement, ir.InterruptReturn) for _block, statement in statements)

    # (every use of each temporary: the writes that read it are the only ones it may have)
    temp_uses = {}
    for _block, statement in statements:
        for expression in ir.statement_expressions(statement):
            for node in ir.walk(expression):
                if isinstance(node, ir.Temp):
                    temp_uses.setdefault(node.name, []).append(id(statement))

    def inside(statement, node, taken):
        """True when every definition of the register 'node' reads at 'statement' is a place inside the record."""
        definitions = reaching[node.index][0].get((id(statement), id(node)), (frozenset(), None))[0]
        return bool(definitions) and all(kind == scratch_webs.OWN and (key in places or key in taken)
                                         for kind, key in definitions)

    def low_reads_only(statement):
        """True when every read of the register a write of the low half alone writes, where that write reaches, is of
        its low half, and no way out, call or effect reads it."""
        register = statement.index
        reads, _escapes = reaching[register]
        if passed or register in called:
            return False
        for (statement_id, node_id), (definitions, reader) in reads.items():
            if (scratch_webs.OWN, id(statement)) not in definitions:
                continue
            for expression in ir.statement_expressions(reader):
                above = parents(expression)
                for node in ir.walk(expression):
                    if id(node) != node_id:
                        continue
                    parent = above.get(id(node))
                    if not (isinstance(parent, ir.Op) and parent.name == "trunc" and parent.bits <= 16):
                        return False
        return True

    taken = set(writes)
    while True:
        dropped = set()
        for key in taken:
            statement, kind, kept, source = writes[key]
            good = kind == "partial" and inside(statement, kept, taken) \
                or kind == "low" and low_reads_only(statement)
            if good and isinstance(source, ir.Reg):
                good = inside(statement, source, taken)
            elif good:
                entry = temps.get(source.name)
                good = entry is not None and inside(entry[0], entry[1], taken) \
                    and all(user in taken for user in temp_uses.get(source.name, ()))
            if not good:
                dropped.add(key)
        if not dropped:
            break
        taken -= dropped
    if not taken:
        return 0

    for key in taken:
        statement, _kind, _kept, source = writes[key]
        if isinstance(source, ir.Reg):
            statement.value = ir.Reg(source.index)
        else:
            set_temp, register = temps[source.name]
            if set_temp.temp.bits == 16:
                set_temp.temp = ir.Temp(source.name, 32)
                set_temp.value = ir.Reg(register.index)
            statement.value = ir.Temp(source.name, 32)
    DONE.add(name)
    return len(taken)


def keep_page(function, name):
    """memory.PAGE_KEPT_WRITES' rewrite in the function 'name': each write of the low half of one of its registers with
    another register's, the high half left as whoever ran before left it, as the copy of the whole register (what the
    profile's line says of that high half: it is the source's). The number of writes."""
    written = 0
    for register in sorted(register for where, register in memory.PAGE_KEPT_WRITES if where == name):
        for block in function.blocks.values():
            for statement in block.statements:
                found = write_of(statement) if isinstance(statement, ir.SetReg) and statement.index == register else None
                if found is None or not isinstance(found[2], ir.Reg) or found[2].index == register:
                    continue
                statement.value = ir.Reg(found[2].index)
                KEPT.add((name, register))
                written += 1
    return written
