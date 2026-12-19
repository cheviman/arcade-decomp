"""Devices whose constant addresses are their places only in some functions (memory.DEVICE_SCOPES, step 9, v9h).

A device of memory.DEVICES may lie inside an area of the board's memories the C reaches as a structure (OutRunners'
tile pages, TILE_PAGES and TILE_PAGES_HIGH, are the first 0x18000 bytes of the video RAM, struct video_ram): the
unpacker and the road's tile pages work out their places from the area's start, 0x300000 + 0x400 * page, and the
code that clears the whole video RAM (clear_video_ram, LOOP_CLEARS' memset of video->ram_words) or reaches its
other parts starts from the same address. device_places.py takes a constant address in a device as a place of it
only in the functions memory.DEVICE_SCOPES gives that device; everywhere else the address is the area's, as it was.
A function of a scope that prints no constant place of its device stops the decompile (check_used).

memory.DEVICE_PARAMETERS gives the devices the places a function's parameters hold are in, where its callers tell
them and the function cannot (unpack, which its callers give the tile pages' places): its writes and reads at them
are then the calls of DEVICE_CALLS and DEVICE_READ_CALLS (device_calls.devices). The profile says it; the back-end's
calls take any place of their devices, so the picture compared with the reference checks it."""
from v60 import ir

from . import memory

printed = set()      # ((device, function)) of DEVICE_SCOPES whose C printed a constant place of the device
parameters_used = set()    # (the functions of DEVICE_PARAMETERS whose parameters' places told a call its devices)


def allows(device, function):
    """True where a constant address in 'device' is a place of it in 'function' (always for a device with no scope)."""
    return device not in memory.DEVICE_SCOPES or function in memory.DEVICE_SCOPES[device]


def note(device, function):
    """The C of 'function' printed a constant place of 'device' (device_places.Places.place)."""
    if device in memory.DEVICE_SCOPES:
        printed.add((device, function))


def parameter_devices(writer, key):
    """{the devices} memory.DEVICE_PARAMETERS gives the places of writer's function's parameters, for the web 'key' that
    holds one of them (a web with no definition of its own: a parameter, or a callee's result); None for any other."""
    function = writer.function.name
    if function not in memory.DEVICE_PARAMETERS:
        return None
    variables = writer.vars
    if not any(variables.webs.find(("entry", index)) == key for index in range(64)
               if ("entry", index) in variables.webs.parent):
        return None    # (a callee's result)
    parameters_used.add(function)
    return set(memory.DEVICE_PARAMETERS[function])


def stored_place(writer, statement):
    """C for the place a store into a field of memory.DEVICE_FIELDS writes where it works the place out of a constant
    address of a scoped device (request->destination = DEVICE_PLACE(TILE_PAGES, 0u) + page * 0x400), not out of a
    variable that holds one, which the C prints as itself; None for any other store."""
    places = writer.device_places
    if not isinstance(statement, ir.Store) or places.device_field(statement, statement) is None:
        return None
    if not any(isinstance(node, ir.Const) and device_of_scoped(node.value & 0xFFFFFFFF)
               for node in ir.walk(statement.value)):
        return None
    return places.text(statement.value)


def or_place(places, node):
    """(device, low) where the place 'node' is a constant address of a device of memory.DEVICE_SCOPES, its low
    halfword zero, or'd with a number of 16 bits (clear_tile_page's 0x300000 | page: DEVICE_PLACE(TILE_PAGES, page)),
    in a function the device's scope has; None for any other (an or with a device of no scope stays the C's)."""
    if not memory.DEVICE_SCOPES or not (isinstance(node, ir.Op) and node.name == "or" and len(node.args) == 2):
        return None
    function = places.writer.function.name
    for constant, low in (node.args, node.args[::-1]):
        if not isinstance(constant, ir.Const) or constant.value & 0xFFFF or isinstance(low, ir.Const) \
                or not places.narrow(low):
            continue
        for start, size, name in memory.DEVICES:
            if start <= constant.value & 0xFFFFFFFF < start + size and name in memory.DEVICE_SCOPES \
                    and allows(name, function):
                return name, low
    return None


def device_of_scoped(value):
    """True where the address 'value' is in a device of memory.DEVICE_SCOPES."""
    return any(start <= value < start + size and name in memory.DEVICE_SCOPES for start, size, name in memory.DEVICES)


def check_options():
    """Stops where memory.DEVICE_SCOPES names a device DEVICES has not (decompile.py, before the C)."""
    names = {name for _start, _size, name in memory.DEVICES}
    for device in sorted(memory.DEVICE_SCOPES):
        if device not in names:
            raise SystemExit(f"DEVICE_SCOPES: {device} is no device of DEVICES")
    for function, devices in sorted(memory.DEVICE_PARAMETERS.items()):
        if not isinstance(devices, tuple) or not devices or not set(devices) <= names:
            raise SystemExit(f"DEVICE_PARAMETERS: {function}: {devices!r} is no tuple of devices of DEVICES")


def check_used():
    """Stops where a function of a device's scope prints no constant place of it (decompile.py, after the C)."""
    for device, functions in sorted(memory.DEVICE_SCOPES.items()):
        for function in sorted(functions):
            if (device, function) not in printed:
                raise SystemExit(f"DEVICE_SCOPES: {function} has no constant place of {device}")
    for function in sorted(set(memory.DEVICE_PARAMETERS) - parameters_used):
        raise SystemExit(f"DEVICE_PARAMETERS: no write or read of {function} is at a parameter's place")
