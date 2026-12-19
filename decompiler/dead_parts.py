"""
Name:        dead_parts.py
Description: a partial write of a register whose written part nothing reads, while what it keeps is read, taken out:
             the register keeps the value it had (memory.DEAD_WRITTEN_PARTS)
Version:     0.1.0
Created:     17-12-2026
Modified:    17-12-2026
Author:      Sebastian Toyos

(step 9, r9f) A byte or halfword instruction on a register changes its low part and keeps the rest: the C writes it
as a partial write, r = (r & ~0xFFu) | x. Where nothing after it reads the part written, but something reads the part
kept, the write changes nothing anyone sees, and the C can leave the register as it was: OutRunners'
entry_traffic_car_drive takes its spin chance with "and.b #7F, R1" from the random number's swapped bytes and tests
it (the byte's zero flag), and then reads only R1's sign ("tst.w R1; bge"): the C wrote
random_swapped = (random_swapped & ~0xFFu) | spin_chance between the two, a partial write of a byte no one reads.

memory.DEAD_WRITTEN_PARTS = {function}: in each, every write "R = (R & keep) | rest" (needs.kept_bits) whose written
bits (those keep does not keep) are needed by nothing after it, while some kept bit is, and whose rest reads no memory
and calls no helper (nothing but the value goes), is taken out. What is needed is needs.py's, on the program's IR
before anything is taken out of it (what every call and the function's end need, as low_bytes.py asks it), with a
reader that is needs.Reader but for two things, each exact: a shift by a constant count (helper:shl, low_bytes.
PreciseReader) needs the bits its result's bits come from, and a signed comparison with 0 that only the sign decides
(x < 0, 0 <= x) needs only the sign bit (needs.Reader takes every bit of what a comparison reads).
A write so found is taken out of the function where its blocks are cleaned (drop, before expressions.drop_repacks):
the statement that is there then is the one found, or the decompile stops. A function of the set that is none of the
program's, or that has no such write, stops the decompile (decompile.py checks every write found went)."""
from v60 import ir

from . import context_masks
from . import dataflow
from . import low_bytes
from . import memory
from . import needs

FOUND = {}      # name -> [the statements of the built function to take out]
DROPPED = {}    # name -> how many went


def refuse(text):
    raise SystemExit(f"DEAD_WRITTEN_PARTS: {text}")


class SignReader(low_bytes.PreciseReader):
    """low_bytes.PreciseReader, with a signed comparison with 0 that the sign decides (lt(x, 0), le(0, x)) needing only
    the sign bit of x."""

    def worked_out(self, node, mask):
        if isinstance(node, ir.Op) and node.name in ("lt", "le") and len(node.args) == 2:
            first, second = node.args
            if node.name == "lt" and isinstance(second, ir.Const) and second.value == 0:
                return self.demand(first, 1 << first.bits - 1)
            if node.name == "le" and isinstance(first, ir.Const) and first.value == 0:
                return self.demand(second, 1 << second.bits - 1)
        return super().worked_out(node, mask)


def pure(value):
    """True if the expression reads no memory and calls no helper."""
    return not any(isinstance(node, ir.Load) or isinstance(node, ir.Op) and node.name.startswith("helper:")
                   for node in ir.walk(value))


def dead_writes(found, entry, ends):
    """[(label, index)] of the function's partial writes whose written bits nothing after them needs, while a kept
    bit is needed."""
    code = found.code[entry]
    plain = code.reader
    code.reader = SignReader(code.space)
    rows = []
    try:
        into = found.live(entry, ends[entry])
        exit_live = ends[entry] & ~code.preserved
        for label, block in code.blocks.items():
            live = found.end_back(code, block, into, exit_live, found.need)
            after = [0] * len(block.statements)
            for index in range(len(block.statements) - 1, -1, -1):
                after[index] = live
                live = found.back(code, block.statements[index], live, found.need)
            for index, statement in enumerate(block.statements):
                if not isinstance(statement, ir.SetReg):
                    continue
                kept = needs.kept_bits(statement) & needs.width(statement.value.bits)
                written = needs.width(statement.value.bits) & ~kept
                wanted = after[index] >> 32 * statement.index & needs.FULL
                if kept and written and not wanted & written and wanted & kept and pure(statement.value):
                    rows.append((label, index))
    finally:
        code.reader = plain
    return rows


def run(built, flow):
    """Finds memory.DEAD_WRITTEN_PARTS' writes in the program's functions ('built', before the cleaning)."""
    if not memory.DEAD_WRITTEN_PARTS:
        return
    by_name = {function.name: entry for entry, function in built.items() if getattr(function, "name", None)}
    copies = context_masks.copies_of(built)
    found = needs.Needs(copies, flow, dataflow.INTERRUPT_EFFECTS)
    for entry in found.code:
        found.ask((entry, 0))
    found.settle()
    ends = found.ends()
    for name in sorted(memory.DEAD_WRITTEN_PARTS):
        entry = by_name.get(name)
        if entry is None:
            refuse(f"{name} is no function of the program")
        rows = dead_writes(found, entry, ends)
        if not rows:
            refuse(f"{name} has no partial write whose written part nothing reads and whose kept part something does")
        FOUND[name] = [built[entry].blocks[label].statements[index] for label, index in rows]


def drop(function):
    """Takes the function's writes run found out of its blocks (where it is cleaned); stops where one is not there."""
    name = getattr(function, "name", None)
    if name not in FOUND:
        return
    wanted = {id(statement) for statement in FOUND[name]}
    for block in function.blocks.values():
        kept = [statement for statement in block.statements if id(statement) not in wanted]
        DROPPED[name] = DROPPED.get(name, 0) + len(block.statements) - len(kept)
        block.statements = kept
    if DROPPED[name] != len(wanted):
        refuse(f"{name}: {len(wanted) - DROPPED[name]} of its writes found changed before they went")
