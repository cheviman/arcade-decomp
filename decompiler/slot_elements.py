"""memory.SLOT_ELEMENT_POINTERS (step 9, v9h): a stack slot that keeps a pointer into an array of plain values (an
"elements" kind), as a pointer of the C's own, where the profile names the slot: (function, the slot's name).

pointers.py follows a pointer through a stack slot inside a function, but emit types a slot only as a link to a
record (FunctionWriter.slot_kind: ROM_STRUCTS, STATE_SLOTS, ROM_SLOTS), so a slot that keeps a pointer into an array
of values stays a number: road_surface_lines keeps the line scroll table's place it starts from as scroll_bottom =
address_of(scroll_place), and reads the value before it as LINE_TABLE_VALUES(scroll_bottom - 2)[0]. With the slot
named here, every store to it a pointer of one elements kind by pointers' notes of the register it takes, the slot is
declared as that pointer (uint16_t *scroll_bottom), its store is the pointer (scroll_bottom = scroll_place) and a
value at a whole number of elements from it is that element (scroll_bottom[-1]). Refused where the slot is read as a
number (it would be the address again), or where a slot named keeps no such pointer."""
from v60 import ir

from . import memory, pointers

taken = set()      # ((function, slot)) of SLOT_ELEMENT_POINTERS the C keeps as a pointer: decompile.py's guard


def kind(writer, offset):
    """The elements kind of the pointer every store to the stack slot at 'offset' of writer's function keeps, where
    memory.SLOT_ELEMENT_POINTERS names the slot; None for any other slot, or where the stores keep anything else."""
    name = writer.slots.get(offset) or writer.slot_chosen(offset)
    if (writer.function.name, name) not in memory.SLOT_ELEMENT_POINTERS:
        return None
    moves = getattr(writer.fields, "moves", {})
    found = set()
    for statement in writer.slot_stores(offset):
        base = statement.value
        held = moves.get(id(statement), ({}, None))[0].get(base.index) if isinstance(base, ir.Reg) else None
        found.add(held[0] if held is not None and len(held) == 2 and held[0] in pointers.ELEMENTS and not held[1]
                  and statement.bits == pointers.POINTER_BITS else None)
    if len(found) != 1 or None in found:
        return None
    taken.add((writer.function.name, name))
    return found.pop()


def number(writer, base, distance, struct):
    """The element 'distance' bytes on from where the stack slot 'base' points, where it keeps a pointer into an
    array of 'struct' (kind) and the distance is whole elements; None for any other."""
    if not isinstance(base, ir.Stack) or base.offset == 0 or struct not in pointers.ELEMENTS \
            or writer.slot_kind(base.offset) != struct or distance % pointers.STRUCTS[struct]:
        return None
    return distance // pointers.STRUCTS[struct]


def number_read(writer, name):
    """Stops where a slot of memory.SLOT_ELEMENT_POINTERS is read as a number (emit's Names.slot)."""
    if (writer.function.name, name) in memory.SLOT_ELEMENT_POINTERS:
        raise SystemExit(f"SLOT_ELEMENT_POINTERS: {writer.function.name}: {name}, a pointer into an array of values, "
                         "read as a number")


def check_options():
    """Stops where memory.SLOT_ELEMENT_POINTERS holds what is no (function, slot) pair (decompile.py, before the C)."""
    for entry in sorted(memory.SLOT_ELEMENT_POINTERS, key=repr):
        if not (isinstance(entry, tuple) and len(entry) == 2 and all(isinstance(part, str) for part in entry)):
            raise SystemExit(f"SLOT_ELEMENT_POINTERS: {entry!r} is no (function, slot) pair")


def check_used():
    """Stops where a slot memory.SLOT_ELEMENT_POINTERS names keeps no pointer into an array of values (decompile.py,
    after the C)."""
    for function, name in sorted(memory.SLOT_ELEMENT_POINTERS - taken):
        raise SystemExit(f"SLOT_ELEMENT_POINTERS: {function}: {name} keeps no pointer into an array of values")
