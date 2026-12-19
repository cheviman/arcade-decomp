"""The reads of the board's devices the C prints as a layer's calls (memory.DEVICE_READ_CALLS, step 9, v9h).

A read of a device of memory.DEVICE_READ_CALLS at a place of it (the helpers read8_at, read16_at, read32_at) is
printed as the call the option names for that device and that helper, with the place as its one argument:
video_tile_byte_at(place), not device_read8_at(place). The game then reads back from the layer what it wrote there
(the tile pages' bytes the unpacker copies a match from), and the layer's back-end reads its memory.

The device of a place is what device_calls.devices tells of it (device_places.py's webs, the fields of
memory.DEVICE_CALL_FIELDS). A place that may be in devices of which some have no call, or whose calls differ, and a
helper a device's entry gives no call stop the decompile; a read whose place's device the function does not tell
stays the device's read (and device_calls.read stops it where the device has DEVICE_CALLS)."""

from . import device_calls
from . import memory

taken = set()      # ((device, helper)) the C prints as a call: decompile.py's guard (a call that takes nothing)


def call(writer, helper, place):
    """The name of the call memory.DEVICE_READ_CALLS gives the read by 'helper' ("read8_at", "read16_at",
    "read32_at"...) at the place 'place' (its IR), or None where the option is empty, the place's devices are not
    told, or none of them has an entry in the option."""
    if not memory.DEVICE_READ_CALLS:
        return None
    found = device_calls.devices(writer, place)
    if found is None:
        return None
    called = {device for device in found if device in memory.DEVICE_READ_CALLS}
    if not called:
        return None
    if called != found:
        raise SystemExit(f"DEVICE_READ_CALLS: {writer.function.name}: {helper} of a place that may be in "
                         f"{', '.join(sorted(found))}, not all of which DEVICE_READ_CALLS has")
    names = {memory.DEVICE_READ_CALLS[device].get(helper) for device in called}
    if None in names:
        device = sorted(device for device in called if helper not in memory.DEVICE_READ_CALLS[device])[0]
        raise SystemExit(f"DEVICE_READ_CALLS: {writer.function.name}: a read of {device} by {helper}, which "
                         f"DEVICE_READ_CALLS gives no call")
    if len(names) != 1:
        raise SystemExit(f"DEVICE_READ_CALLS: {writer.function.name}: {helper} of a place that may be in "
                         f"{', '.join(sorted(called))}, whose calls differ ({', '.join(sorted(names))})")
    taken.update((device, helper) for device in called)
    return names.pop()


HELPERS = frozenset(("read8_at", "read16_at", "read32_at"))


def check_options():
    """Stops where memory.DEVICE_READ_CALLS names what is not there (decompile.py, before the C)."""
    if not memory.DEVICE_READ_CALLS:
        return
    if not (memory.DEVICE_PLACES and memory.DEVICES):
        raise SystemExit("DEVICE_READ_CALLS: the layer's reads take the devices' places: they need "
                         "DEVICE_PLACES and DEVICES")
    names = {name for _, _, name in memory.DEVICES}
    for device, calls in sorted(memory.DEVICE_READ_CALLS.items()):
        if device not in names:
            raise SystemExit(f"DEVICE_READ_CALLS: {device} is no device of DEVICES")
        for helper, name in sorted(calls.items()):
            if helper not in HELPERS:
                raise SystemExit(f"DEVICE_READ_CALLS: {device}: {helper} is none of the helpers that read a device "
                                 f"at a place")
            if not name.isidentifier():
                raise SystemExit(f"DEVICE_READ_CALLS: {device}: {helper}'s call {name!r} is no name of the C")


def check_used():
    """Stops where a call of memory.DEVICE_READ_CALLS takes no read of the C (decompile.py, after the C)."""
    for device, calls in sorted(memory.DEVICE_READ_CALLS.items()):
        for helper, name in sorted(calls.items()):
            if (device, helper) not in taken:
                raise SystemExit(f"DEVICE_READ_CALLS: {name}, the call of {device}'s reads by {helper}, takes none")