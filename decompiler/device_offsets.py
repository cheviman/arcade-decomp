"""An offset moved to a device's place, a variable of its own (memory.DEVICE_OFFSET_PLACES, step 9, v9h).

The tile unpacker works a match's place out as an offset back (copy_source = (int32_t)halfword >> 3, -1 to -8192)
and then moves it by the place it unpacks to (copy_source += destination): the register holds a number, then a
place of the tile memory. variables.py makes one variable of a register worked out from itself (r19 += 2), so the
number and the place would be one web, which device_places.py cannot keep as a place (a place's every definition is
one). In the functions of memory.DEVICE_OFFSET_PLACES, an assignment that adds to its register, which pointers.py
says points at no device, a value pointers.py says points into one ("io"), gives the register a value of another
kind (emit.FunctionWriter.new_kind): the place is a variable of its own, the offset another, and the C says
place = offset + destination. A function of the option where no assignment is such stops the decompile
(check_used)."""
from v60 import ir

from . import memory

taken = set()      # (the functions of DEVICE_OFFSET_PLACES where an offset was moved to a place: the guard)


def offset_place(writer, statement):
    """True where 'statement', in a function of memory.DEVICE_OFFSET_PLACES, is register = register + a pointer into
    a device (pointers.py's "io"), the register pointing at none before it."""
    if writer.function.name not in memory.DEVICE_OFFSET_PLACES or not isinstance(statement, ir.SetReg):
        return False
    value = statement.value
    if not (isinstance(value, ir.Op) and value.name == "add" and len(value.args) == 2
            and any(isinstance(arg, ir.Reg) and arg.index == statement.index for arg in value.args)):
        return False
    moves = getattr(writer.fields, "moves", None)
    found = moves.get(id(statement)) if moves else None
    if found is None or found[1] is None or found[1][0] != "io":
        return False
    held = found[0].get(statement.index)
    if held is not None and held[0] == "io":
        return False    # (a place moved on: the same variable)
    taken.add(writer.function.name)
    return True


def check_used():
    """Stops where a function of memory.DEVICE_OFFSET_PLACES moves no offset to a place (decompile.py, after the C)."""
    for name in sorted(memory.DEVICE_OFFSET_PLACES - taken):
        raise SystemExit(f"DEVICE_OFFSET_PLACES: {name} moves no offset to a device's place")
