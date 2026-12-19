"""memory.STATE_ARRAY_SLICES: the values of an array of the game's state (symbols.txt: var NAME[COUNT]) at a constant
address, one after the other, as the C's place of the first one (&game->video_registers[1]), where typed_slice() asks
for them: a copy of a table of the program's data into them (init_video's
memcpy(&game->video_registers[1], video_register_defaults, 0x8Eu)). An array the host keeps (HOST_VARIABLES), one
with no count of its own, or values of another width than the array's are none of it."""


def element(writer, address, count, width):
    """'&NAME[i]' for 'count' values 'width' bytes wide at 'address', all inside one array of the state's whose values
    are that wide, the first at a value's start; None for anything else."""
    for item in writer.emitter.memory.variables.values():
        if not item.state or item.host or not item.indexed or item.count is None or item.bits // 8 != width:
            continue
        offset = address - item.address
        if 0 <= offset and offset % width == 0 and offset + count * width <= item.count * width:
            writer.emitter.__dict__.setdefault("state_slices_used", set()).add(writer.entry)
            return f"&{item.c}[{offset // width}]"
    return None
