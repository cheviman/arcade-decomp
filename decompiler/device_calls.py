"""The writes of the board's devices the C prints as a layer's calls (memory.DEVICE_CALLS, step 9, v9).

A write of a device of memory.DEVICE_CALLS, by a register's name (device_write16(BACKGROUND_COLOUR_1, colour)) or at a
place of it (device_write32_at(place, colours), set_halfwords_at, copy_table_at, copy_values_at...), is printed as the
call the option names for that device and that helper, with the same arguments: video_background(BACKGROUND_COLOUR_1,
colour), video_colours(place, colours). The game then hands the layer what it draws (a colour, a mixer's settings, the
sprite chip's mode) and the layer's back-end writes the device (runtime/src/video_devices.c: the PC's, which writes the
board's register at the call, as the original did).

The device of a place is what device_places.py tells of it in the function (a constant's, a unit's run, a web's
definitions), and for a field that holds a place (memory.DEVICE_FIELDS) the device memory.DEVICE_CALL_FIELDS gives it.
A place that may be in devices with different calls, a helper a device's entry gives no call, a device's read, and a
fill out of the block of zeros that goes on with a copy stop the decompile. A write whose place's device the function
does not tell (a parameter, a call's result) stays the device's write, and is counted (untold) for decompile.py's
guard."""
from v60 import ir

from . import device_places
from . import device_scopes
from . import memory

taken = set()      # ((device, helper)) the C prints as a call: decompile.py's guard (a call that takes nothing)
untold = set()      # ((function, helper)) writes at a place whose device no function tells


def devices(writer, node, seen=frozenset()):
    """The devices the place 'node' may be in, as writer's function tells (device_places.Places.devices) and with the
    fields of DEVICE_CALL_FIELDS; None where it does not tell."""
    places = writer.device_places
    node = device_places.unwrap(node)
    if isinstance(node, ir.Load):
        entry = places.device_field(node)
        return field_devices(entry) if entry in memory.DEVICE_CALL_FIELDS else None
    if isinstance(node, ir.Const):
        found = device_places.device_of(node.value & 0xFFFFFFFF)
        return {found[0]} if found is not None else None
    if isinstance(node, (ir.Reg, ir.Temp)):
        key = places.key(node)
        if key not in places.places or key not in places.definitions:
            return None
        if key in seen:
            return set()    # (a loop: the web's other definitions say)
        told = device_scopes.parameter_devices(writer, key)
        if told is not None:
            return told    # (a parameter's place: memory.DEVICE_PARAMETERS)
        statements = places.definitions[key]
        if not statements:
            return None     # (a parameter, a callee's result)
        found = set()
        for statement in statements:
            each = devices(writer, places.def_value(statement), seen | {key})
            if each is None:
                return None
            found |= each
        return found or None
    if not isinstance(node, ir.Op):
        return None
    found = device_places.unit(node)
    if found is not None:
        return set(device_places.unit_run(found[0])) or None
    first = device_places.unit_clear(node)
    if first is not None:
        return {first}
    carrying = [arg for arg in node.args if places.carries(arg, places.places)]
    return devices(writer, carrying[0], seen) if len(carrying) == 1 else None


def field_devices(entry):
    """{the devices} the places of DEVICE_CALL_FIELDS' 'entry' may be in (a name, or a tuple of names)."""
    value = memory.DEVICE_CALL_FIELDS[entry]
    return set(value) if isinstance(value, tuple) else {value}


def at_address(address):
    """{the device of memory.DEVICES the bus address 'address' is in}, or an empty set."""
    found = device_places.device_of(address & 0xFFFFFFFF)
    return {found[0]} if found is not None else set()


def call(writer, helper, place=None, address=None):
    """The name of the call memory.DEVICE_CALLS gives the write by 'helper' ("write16", "write32_at", "set_halfwords_at",
    "copy_table_at", "copy_values_at"...) of the register at the bus address 'address' (named) or at the place 'place'
    (its IR), or None where the device has none (or the option is empty)."""
    if not memory.DEVICE_CALLS:
        return None
    if address is not None:
        found = at_address(address)
    else:
        found = devices(writer, place)
        if found is None:
            untold.add((writer.function.name, helper))
            return None
    called = {device for device in found if device in memory.DEVICE_CALLS}
    if not called:
        return None
    where = writer.emitter.memory.device(address) if address is not None else "a place"
    if called != found:
        raise SystemExit(f"DEVICE_CALLS: {writer.function.name}: {helper} of {where} that may be in "
                         f"{', '.join(sorted(found))}, not all of which DEVICE_CALLS has")
    names = {memory.DEVICE_CALLS[device].get(helper) for device in called}
    if None in names:
        device = sorted(device for device in called if helper not in memory.DEVICE_CALLS[device])[0]
        raise SystemExit(f"DEVICE_CALLS: {writer.function.name}: a write of {device} by {helper}, which DEVICE_CALLS "
                         f"gives no call")
    if len(names) != 1:
        raise SystemExit(f"DEVICE_CALLS: {writer.function.name}: {helper} of {where} that may be in "
                         f"{', '.join(sorted(called))}, whose calls differ ({', '.join(sorted(names))})")
    taken.update((device, helper) for device in called)
    return names.pop()


def read(writer, place=None, address=None):
    """Stops at a read of a device of DEVICE_CALLS: the layer's calls only write, and the C would read the board."""
    if not memory.DEVICE_CALLS:
        return
    found = at_address(address) if address is not None else devices(writer, place)
    called = sorted((found or set()) & set(memory.DEVICE_CALLS))
    if called:
        where = writer.emitter.memory.device(address) if address is not None else "a place"
        raise SystemExit(f"DEVICE_CALLS: {writer.function.name} reads {where} of {called[0]}, which the layer's calls "
                         f"only write")


HELPERS = frozenset(f"write{bits}{at}" for bits in (8, 16, 32) for at in ("", "_at")) | frozenset(
    f"{kind}_{unit}{backward}_at" for kind in ("move", "set") for unit in ("bytes", "halfwords")
    for backward in ("", "_backward")) | frozenset(("copy_values_at", "copy_table_at", "copy_table_backward_at"))


def check_options():
    """Stops where memory.DEVICE_CALLS or DEVICE_CALL_FIELDS name what is not there (decompile.py, before the C)."""
    if not memory.DEVICE_CALLS and not memory.DEVICE_CALL_FIELDS:
        return
    if not (memory.DEVICE_CALLS and memory.DEVICE_PLACES and memory.DEVICES and memory.DEVICE_NUMBERS):
        raise SystemExit("DEVICE_CALLS: the layer's calls take the devices' places and registers by number: they need "
                         "DEVICE_PLACES, DEVICES and DEVICE_NUMBERS (and DEVICE_CALL_FIELDS needs DEVICE_CALLS)")
    names = {name for _, _, name in memory.DEVICES}
    for device, calls in sorted(memory.DEVICE_CALLS.items()):
        if device not in names:
            raise SystemExit(f"DEVICE_CALLS: {device} is no device of DEVICES")
        for helper, name in sorted(calls.items()):
            if helper not in HELPERS:
                raise SystemExit(f"DEVICE_CALLS: {device}: {helper} is none of the helpers that write a device")
            if not name.isidentifier():
                raise SystemExit(f"DEVICE_CALLS: {device}: {helper}'s call {name!r} is no name of the C")
    for entry in sorted(memory.DEVICE_CALL_FIELDS):
        if entry not in memory.DEVICE_FIELDS and entry not in memory.DEVICE_FIELD_ARRAYS:
            raise SystemExit(f"DEVICE_CALL_FIELDS: {entry} is no field of DEVICE_FIELDS")
        for each in sorted(field_devices(entry)):
            if each not in memory.DEVICE_CALLS:
                raise SystemExit(f"DEVICE_CALL_FIELDS: {entry}'s device {each} has no calls in DEVICE_CALLS")


def check_used():
    """Stops where a call of memory.DEVICE_CALLS takes no write of the C (decompile.py, after the C)."""
    for device, calls in sorted(memory.DEVICE_CALLS.items()):
        for helper, name in sorted(calls.items()):
            if (device, helper) not in taken:
                raise SystemExit(f"DEVICE_CALLS: {name}, the call of {device}'s writes by {helper}, takes none")
    if memory.DEVICE_CALLS and untold:
        print(f"DEVICE_CALLS: {len(untold)} writes at places whose device their function does not tell stay the "
              f"devices' writes: {', '.join(f'{function} ({helper})' for function, helper in sorted(untold))}")
