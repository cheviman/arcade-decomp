"""The board's devices with no bus address anywhere (step 9, b9b: memory.REGISTER_PLACES).

A register symbols.txt names is its place: the value of its name in ram.h's enum memory.DEVICE_ENUM is
DEVICE_PLACE(DEVICE, offset), the offset from the device's start, so register_place(NAME) is the name itself and
device_write16(NAME, value) reaches the layer by the device's number and the offset (devices/layer.h). Neither the
registers' addresses nor the devices' windows are written beside the C: what each device is, and its size, is the
runtime's back-end's.

What the C would still need the bus for stops the decompile: a register's address as a number, and a move or a fill of
the string instructions into a device's places, which the runtime makes through the bus (memory.DEVICE_CALLS gives the
layer's call for it)."""
import re

from . import memory

# what the C says where it reaches a device by a bus address: a register's, or a string move's into its places
THROUGH_THE_BUS = re.compile(r"\b(device_address|set_bytes_at|set_halfwords_at|copy_table_at|copy_table_backward_at"
                             r"|copy_values_at|move_bytes_at|move_halfwords_at|move_bytes_backward_at"
                             r"|move_halfwords_backward_at)\(")


def check_options():
    """The options REGISTER_PLACES needs, and each device's registers in one of memory.DEVICES."""
    if memory.REGISTER_PLACES and not (memory.DEVICE_NUMBERS and memory.DEVICE_PLACES and memory.DEVICES):
        raise SystemExit("REGISTER_PLACES: a register is its place only with DEVICE_NUMBERS, DEVICE_PLACES and DEVICES")


def place(address, name):
    """(device, offset from the device's start) of the register 'name' at the bus address 'address'."""
    for start, size, device in memory.DEVICES:
        if start <= address < start + size:
            return device, address - start
    raise SystemExit(f"REGISTER_PLACES: the register {name} ({address:06X}) is in no device of DEVICES")


def declarations(named, lines):
    """ram.h's 'lines' up to the registers' comment, then the devices' numbers, the registers' places and the board's
    plain memories (memory.Memory.declarations')."""
    note = memory.NOTES["hardware"]
    above, lines = lines[:len(lines) - len(note)], lines[len(lines) - len(note):]
    result = ["/* the devices by their numbers: a place in one is DEVICE_PLACE(DEVICE, offset), read and written through",
              "   device_read8_at(place)... (devices/layer.h); what each is, and its size, is the layer's back-end's */",
              f"enum {memory.DEVICE_PLACE_ENUM}", "{", f"\t{memory.DEVICE_PLACE_NONE},"]
    result += [f"\t{name}," for _start, _size, name in memory.DEVICES]
    result += [f"\t{memory.DEVICE_PLACE_ENUM.upper()}_COUNT", "};", ""]
    registers = [f"enum {memory.DEVICE_ENUM}", "{", f"\t{memory.DEVICE_NONE},"]
    for address, item in sorted(named.hardware.items()):
        device, offset = place(address, item.name)
        registers.append(f"\t{item.name} = DEVICE_PLACE({device}, 0x{offset:02X}u),")
    registers[-1] = registers[-1].rstrip(",")
    return above + result + lines + registers + ["};"] + named.board_declarations()


def check_texts(texts, names):
    """Raises SystemExit where a function's C ('texts', by entry, each named in 'names') needs a device's bus address,
    or a place in a device that does not start its page by its page's offset (the enum's are from its start)."""
    inside = [name for start, _size, name in memory.DEVICES if start & 0xFFFF]
    for entry, text in sorted(texts.items()):
        found = THROUGH_THE_BUS.search(text)
        if found:
            raise SystemExit(f"REGISTER_PLACES: {names.get(entry, f'{entry:06X}')} reaches a device through the bus "
                             f"({found.group(1)}): give it the layer's call (DEVICE_CALLS)")
        for device in inside:
            if re.search(rf"\bDEVICE_PLACE\({device}\b", text):
                raise SystemExit(f"REGISTER_PLACES: {names.get(entry, f'{entry:06X}')} works a place out of {device}, "
                                 "which does not start its 64 KB page: its offsets would be the page's")
