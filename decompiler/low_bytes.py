"""
Name:        low_bytes.py
Description: a halfword of a state record whose low byte the code changes alone, loaded and stored back, as the byte
             member the record holds there (memory.STATE_LOW_BYTES)
Version:     0.1.0
Created:     16-12-2026
Modified:    16-12-2026
Author:      Sebastian Toyos

(step 9, r9e) OutRunners' west_east_panel_update and route_map_direction_sign_show step a colour counter that is the
low byte of a halfword of their object (colour_count, colour_timer, at 10): mov.h 10[R20], R0 loads the halfword into
R0's low half, inc.b R0 steps its low byte alone, mov.h R0, 10[R20] stores the halfword back. The high byte goes back
to memory as it came, and nothing else reads it: the C kept it as a partial write of the register,
palette = (palette & ~0xFFu) | (uint8_t)(palette + 1u). Here the load and the store are of the byte (symbols.txt gives
the record a byte member there), the register takes the byte zero-extended, and the partial write's kept bits are
known zero (kept_bits.py prints the byte's own write).

memory.STATE_LOW_BYTES = {function: (register, offset)}: in the function, the halfword at offset[register]. Checked on
the program's IR before anything is taken out of it (each stops the decompile):
  - every access of that halfword in the function is a load into a temporary that a register's low half takes
    ((R & 0xFFFF0000) | zext(t), and nothing else reads t), or a store of the register's low half after it in the same
    block; each load has its store and each store its load;
  - between the two, nothing writes memory, calls, writes the record's pointer, and every write of the register keeps
    its bits 8-15 (so the store's high byte is the one loaded);
  - with the store of the byte alone, the register's bits 8-15 are needed by nothing after the load (needs.py's bits,
    what every call and the function's end need of them, with the shifts by a constant count, which needs.py reads as
    a helper that needs every bit, worked out bit by bit).
Then the load reads the byte (zext(Load8)) and the store writes the byte (trunc(value, 8)): the memory holds what the
original leaves there (its high byte is not written, and the original wrote it back unchanged), and the registers what
the original's hold wherever something reads them."""
from v60 import ir

from . import context_masks
from . import dataflow
from . import memory
from . import needs

DONE = set()    # the functions of STATE_LOW_BYTES whose halfwords were taken (decompile.py's guard)
WIDE = (1 << 64) - 1


def refuse(text):
    raise SystemExit(f"STATE_LOW_BYTES: {text}")


class PreciseReader(needs.Reader):
    """needs.Reader, with the V60's shift by a constant count (helper:shl: the count's low byte, signed; negative goes
    right) bit by bit: a bit of the result needs the one bit of the value it comes from."""

    def worked_out(self, node, mask):
        if isinstance(node, ir.Op) and node.name == "helper:shl" and isinstance(node.args[1], ir.Const):
            value = node.args[0]
            count = node.args[1].value & 0xFF
            count = count - 0x100 if count & 0x80 else count
            if abs(count) < value.bits:
                if count >= 0:
                    return self.demand(value, mask >> count)
                return self.demand(value, mask << -count & needs.width(value.bits))
        return super().worked_out(node, mask)


def is_place(node, register, offset):
    return isinstance(node, ir.Op) and node.name == "add" and len(node.args) == 2 \
        and isinstance(node.args[0], ir.Reg) and node.args[0].index == register \
        and isinstance(node.args[1], ir.Const) and node.args[1].value == offset


def low_half_load(statement, temp):
    """The register whose low half 'statement' sets from temporary 'temp' ((R & 0xFFFF0000) | zext(t)), or None."""
    if not isinstance(statement, ir.SetReg):
        return None
    value = statement.value
    if not (isinstance(value, ir.Op) and value.name == "or" and len(value.args) == 2):
        return None
    for kept, loaded in (value.args, value.args[::-1]):
        if isinstance(kept, ir.Op) and kept.name == "and" and isinstance(kept.args[0], ir.Reg) \
                and kept.args[0].index == statement.index and isinstance(kept.args[1], ir.Const) \
                and kept.args[1].value & 0xFFFF == 0 and isinstance(loaded, ir.Op) and loaded.name == "zext" \
                and isinstance(loaded.args[0], ir.Temp) and loaded.args[0].name == temp.name:
            return statement.index
    return None


def reads_temp(statement, temp):
    return any(isinstance(node, ir.Temp) and node.name == temp.name
               for expression in ir.statement_expressions(statement) for node in ir.walk(expression))


def pairs(name, function, register, offset):
    """[(block label, load position, store position, the register)] of the function's halfwords at offset[register];
    refuses where an access of it is no such pair."""
    found = []
    for label, block in function.blocks.items():
        statements = block.statements
        loads = []
        stores = []
        for position, statement in enumerate(statements + [block.end]):
            if isinstance(statement, ir.Store) and is_place(statement.address, register, offset):
                if statement.bits != 16:
                    refuse(f"{name} writes {offset:X}[R{register}] {statement.bits} bits wide")
                stores.append(position)
            elif isinstance(statement, ir.SetTemp) and isinstance(statement.value, ir.Load) \
                    and statement.value.bits == 16 and is_place(statement.value.address, register, offset):
                loads.append(position)
            elif any(isinstance(node, ir.Load) and is_place(node.address, register, offset)
                     for expression in ir.statement_expressions(statement) for node in ir.walk(expression)):
                refuse(f"{name} reads {offset:X}[R{register}] otherwise than into a temporary, 16 bits wide")
        for at in loads:
            temp = statements[at].temp
            readers = [position for position, statement in enumerate(statements) if reads_temp(statement, temp)]
            loaded = low_half_load(statements[readers[0]], temp) if len(readers) == 1 else None
            if loaded is None:
                refuse(f"{name} loads {offset:X}[R{register}] otherwise than into a register's low half")
            following = [position for position in stores if position > at]
            if not following:
                refuse(f"{name} loads {offset:X}[R{register}] into R{loaded} with no store of it back after")
            found.append((label, at, readers[0], following[0], loaded))
        if len(stores) != len(loads) or len({row[3] for row in found if row[0] == label}) != len(stores):
            refuse(f"{name} stores {offset:X}[R{register}] with no load of it before in its block")
    return found


def check_between(name, function, label, at, store, loaded, register, offset):
    """Nothing between the load and the store writes memory, calls, writes the pointer, or changes the register's
    bits 8-15; the store stores the register's low half."""
    statements = function.blocks[label].statements
    value = statements[store].value
    if isinstance(value, ir.Temp):
        setting = [statement for statement in statements[at:store]
                   if isinstance(statement, ir.SetTemp) and statement.temp.name == value.name]
        value = setting[-1].value if setting else value
    if not (isinstance(value, ir.Op) and value.name in ("trunc", "fits") and isinstance(value.args[0], ir.Reg)
            and value.args[0].index == loaded):
        refuse(f"{name} stores {offset:X}[R{register}] from another value than R{loaded}'s low half")
    for statement in statements[at + 1:store]:
        if isinstance(statement, (ir.Store, ir.Call, ir.Effect, ir.SetStack)):
            refuse(f"{name}: a {type(statement).__name__} between the load of {offset:X}[R{register}] and its store")
        if isinstance(statement, ir.SetReg) and statement.index == register:
            refuse(f"{name} writes R{register} between the load of {offset:X}[R{register}] and its store")
        if isinstance(statement, ir.SetReg) and statement.index == loaded \
                and low_half_load(statement, statements[at].temp) is None \
                and needs.kept_bits(statement) & 0xFF00 != 0xFF00:
            refuse(f"{name} writes R{loaded}'s high byte between the load of {offset:X}[R{register}] and its store")


def check_unread(name, found, entry, label, loaded_at, store, loaded, ends, into):
    """With the store of the byte alone, nothing after the load needs the register's bits 8-15."""
    code = found.code[entry]
    block = code.blocks[label]
    plain = code.reader
    code.reader = PreciseReader(code.space)
    try:
        exit_live = ends[entry] & ~code.preserved
        live = found.end_back(code, block, into, exit_live, found.need)
        bits = 0xFF00 << 32 * loaded
        statements = list(block.statements)
        statements[store] = ir.Store(statements[store].address, ir.trunc(statements[store].value, 8), 8)
        afters = {}
        for position in range(len(statements) - 1, loaded_at, -1):
            afters[position] = live
            live = found.back(code, statements[position], live, found.need)
        if live & bits:
            # (what reads them: walking on from the load, the first statement that needs them itself)
            reader = "the block's end"
            for position in range(loaded_at + 1, len(statements)):
                if found.back(code, statements[position], afters[position] & ~bits, found.need) & bits:
                    reader = f"a {type(statements[position]).__name__}"
                    break
            refuse(f"{name}: R{loaded}'s high byte read after its load by {reader}")
    finally:
        code.reader = plain


def run(built, flow):
    """Takes memory.STATE_LOW_BYTES' halfwords in the program's functions ('built', before the cleaning)."""
    if not memory.STATE_LOW_BYTES:
        return
    by_name = {function.name: entry for entry, function in built.items() if getattr(function, "name", None)}
    copies = context_masks.copies_of(built)
    found = needs.Needs(copies, flow, dataflow.INTERRUPT_EFFECTS)
    for entry in found.code:
        found.ask((entry, 0))
    found.settle()
    ends = found.ends()
    for name, (register, offset) in sorted(memory.STATE_LOW_BYTES.items()):
        entry = by_name.get(name)
        if entry is None:
            refuse(f"{name} is no function of the program")
        rows = pairs(name, copies[entry], register, offset)
        if not rows:
            refuse(f"{name} has no halfword at {offset:X}[R{register}] loaded and stored back")
        into = found.live(entry, ends[entry])
        for label, at, loaded_at, store, loaded in rows:
            check_between(name, copies[entry], label, at, store, loaded, register, offset)
            check_unread(name, found, entry, label, loaded_at, store, loaded, ends, into)
        for label, at, _, store, _ in rows:
            statements = built[entry].blocks[label].statements
            load = statements[at]
            load.value = ir.zext(ir.Load(load.value.address, 8), 16)
            stored = statements[store]
            statements[store] = ir.Store(stored.address, ir.trunc(stored.value, 8), 8)
        DONE.add(name)
