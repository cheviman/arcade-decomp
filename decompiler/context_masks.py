"""
Name:        context_masks.py
Description: the scratch context registers' masks (signatures.SCRATCH_CONTEXT) proved from the code: the least that
             hold (memory.SCRATCH_MASKS_PROVED)
Version:     0.1.0
Created:     03-12-2026
Modified:    03-12-2026
Author:      Sebastian Toyos

signatures.SCRATCH_CONTEXT gives, for each scratch context register, the bits that are live where a boundary
function ends: what runs next (the next object's handler, the code after the call through a slot, an interrupt) may
read them, so the C keeps them in the global variable. Here they are worked out from the code instead (needs.py):

- what is live where a boundary function ends starts from nothing;
- a call through a slot needs it (any boundary function may be the one it runs), and so does an interrupt;
- it grows by what the boundary functions and the interrupt handlers need where they start, and what is read after
  a call through a slot, until it stays the same.

The least masks that hold are what it stays at; check() stops the decompile unless they are the profile's, bit for
bit: fewer bits would leave a value something reads out of the global, more would keep in it bits nothing reads."""
import copy

from . import dataflow
from . import needs
from . import signatures
from .needs import FULL


def copies_of(functions):
    """The functions with their blocks and statements copied (as handed_in.Original: needs.py keeps them)."""
    copies = {}
    for entry, function in functions.items():
        kept = copies[entry] = copy.copy(function)
        kept.blocks = {}
        for label, block in function.blocks.items():
            other = kept.blocks[label] = copy.copy(block)
            other.statements = [copy.copy(statement) for statement in block.statements]
            other.end = copy.copy(block.end)
    return copies


def needed(built, flow, ends):
    """With 'ends' (bits of the scratch registers) live where each boundary function ends and needed by each call
    through a slot and each interrupt: what of the scratch registers the boundary functions and the interrupt
    handlers need where they start, and what is live after a call through a slot."""
    found = needs.Needs(copies_of(built), flow, dataflow.INTERRUPT_EFFECTS)
    other = found.context & ~found.scratch
    found.boundary_ends = ends
    found.slot_need = found.interrupt_need = other | ends
    for entry in found.code:
        found.ask((entry, 0))
    found.settle()
    live_at_end = found.ends()
    starts = set(flow.boundaries) | set(found.handlers)
    grown = 0
    for entry, code in found.code.items():
        into = found.live(entry, live_at_end[entry])
        if entry in starts:
            grown |= into[code.entry]
        exit_live = live_at_end[entry] & ~code.preserved
        for block in code.blocks.values():
            live = found.end_back(code, block, into, exit_live, found.need)
            for statement in reversed(block.statements):
                if getattr(statement, "slot", None) is not None:
                    grown |= live
                live = found.back(code, statement, live, found.need)
    return grown & found.scratch


def least_masks(built, flow):
    """{register: the least mask that holds}, for each scratch context register."""
    ends = 0
    while True:
        grown = needed(built, flow, ends)
        if grown & ~ends == 0:
            return {register: ends >> 32 * register & FULL for register in flow.scratch}
        ends |= grown


def check(built, flow):
    """Stop unless the least masks are signatures.SCRATCH_CONTEXT's."""
    found = least_masks(built, flow)
    given = {register: mask & FULL for register, mask in signatures.SCRATCH_CONTEXT.items()}
    if found != given:
        shown = "; ".join(f"R{register}: the profile's {given.get(register, 0):08X}, proved "
                          f"{found.get(register, 0):08X}" for register in sorted(set(found) | set(given))
                          if found.get(register, 0) != given.get(register, 0))
        raise SystemExit(f"SCRATCH_MASKS_PROVED: the scratch context registers' masks are not the least that hold "
                         f"({shown})")
    return found

