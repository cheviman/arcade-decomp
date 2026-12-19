"""Moves between two places of devices as the layer's call (memory.DEVICE_MOVES, step 9, v9i).

In a function of memory.DEVICE_MOVES, a string move of halfwords (MOVCU, the same count both ways) whose destination
and source are both places of devices (device_places.py: a field of DEVICE_FIELDS or DEVICE_FIELD_ARRAYS, a web that
holds one) is the call the option names, video_tile_halfwords_move(to, from, count): the layer moves its own memory, and the PC's
back-end moves the board's halfwords as the original did. The ends the move leaves (R27 past the destination, R28 past
the source) that the code reads are those places on by the count, places too. A move into a place from what is no
place, or one of another shape, stops the decompile; a function of the option that moves nothing so stops it too
(check_used)."""

import re

from v60 import ir

from . import device_calls
from . import memory

taken = set()          # function names whose move was printed (check_used's guard)
ENDS = (27, 28)        # the registers the move leaves past the destination and past the source
_ends = {}             # id(statement) -> (the statement, the synthetic ir.SetReg of its R28 end): source_end


def shape(statement):
    """(source, dest, count) when 'statement' is an upward move of halfwords with the same count both ways, or None."""
    if not isinstance(statement, ir.Effect) or statement.name != "move_string":
        return None
    source, length1, dest, length2, size, fill, downward = statement.args
    if not isinstance(size, ir.Const) or size.value != 2:
        return None
    if not isinstance(fill, ir.Const) or fill.value != 0:
        return None
    if not isinstance(downward, ir.Const) or downward.value != 0:
        return None
    if length1 != length2:
        return None
    return source, dest, length1


def between(places, statement):
    """True when the function is in DEVICE_MOVES, 'statement' has the right shape, and both ends are places."""
    if places.writer.function.name not in memory.DEVICE_MOVES:
        return False
    found = shape(statement)
    if found is None:
        return False
    source, dest, _count = found
    return places.leaves(dest, places.candidates) is not None and places.leaves(source, places.candidates) is not None


def source_end(places, statement, index):
    """The synthetic ir.SetReg(28, source) for 'statement' when index is 28 and between, else None."""
    if index != 28 or not between(places, statement):
        return None
    kept = _ends.get(id(statement))
    if kept is None or kept[0] is not statement:
        kept = _ends[id(statement)] = (statement, ir.SetReg(index=28, value=shape(statement)[0]))
    return kept[1]


def refuse(writer, what):
    """Stops the decompile with the function's name and what went wrong."""
    raise SystemExit(f"DEVICE_MOVES: {writer.function.name}: {what}")


def emit(writer, statement):
    """C lines for the move, or None when the statement is not a move between two places of devices."""
    name = memory.DEVICE_MOVES.get(writer.function.name)
    if name is None or not isinstance(statement, ir.Effect) or statement.name != "move_string":
        return None
    places = writer.device_places
    dest = statement.args[2]
    to = places.text(dest)
    if to is None:
        return None
    found = shape(statement)
    if found is None:
        refuse(writer, "a move into a device's place that is no upward move of halfwords with the same count both ways")
    source, dest, count = found
    source_text = places.text(source)
    if source_text is None:
        refuse(writer, "a move into a device's place from what is no place")
    for node in (dest, source):
        devices = device_calls.devices(writer, node)
        if not devices:
            refuse(writer, "a move between places whose devices the function does not tell")
    taken.add(writer.function.name)
    count_text = writer.exact(count)
    lines = [f"{name}({to}, {source_text}, {count_text});"]
    live = writer.after.get(id(statement), set())
    for index, node in ((27, dest), (28, source)):
        if any(variable[0] == "r" and variable[1] == index for variable in live):
            lines.append(f"{writer.register_set(index)} = {places.inner(node)} + {count_text} * 2u;")
    return lines


def check_options():
    """Stops where DEVICE_MOVES names no C call (decompile.py, before the C)."""
    for function, name in memory.DEVICE_MOVES.items():
        if not isinstance(function, str) or not isinstance(name, str) or not re.match(r"^[A-Za-z_]\w*$", name):
            raise SystemExit(f"DEVICE_MOVES: {function!r}: {name!r} is no C call's name")
    # (with no places of devices nothing moves between two: check_used stops)


def check_used():
    """Stops where a function of DEVICE_MOVES moved nothing between two places (decompile.py, after the C)."""
    missing = sorted(set(memory.DEVICE_MOVES) - taken)
    if missing:
        raise SystemExit(f"DEVICE_MOVES: {', '.join(missing)} moves nothing between two places of devices")
