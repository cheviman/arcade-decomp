"""A copy of a table of the program's into records of the board's as a call of the layer's (memory.TABLE_CALLS, step 9,
v9g).

OutRunners' init_sprite_lists copies sprite_ram_start_entries, the chip's five start commands of the sprite lists (the
clip, the origin, two jumps, an end: the chip's words), into the sprite list's first records. With the option the C
calls the layer instead (video_sprite_lists_start(&sprites->entries[0])) and the PC's back-end copies the table: the
game holds no command of the chip's. The words the board gets are the same.

What is checked (each stops the decompile): the copy is of the whole table, upward, of a count the code knows, into
records of BOARD_RECORD_ARRAYS at a constant place (record_array_place), and the code reads not where it ends. After the
C, a table of the option whose copy is nowhere."""
from v60 import ir

from . import memory

taken = set()    # the tables whose copy the rule took: check_used


def stop(writer, text):
    raise SystemExit(f"TABLE_CALLS: {writer.function.name}: {text}")


def copy_line(writer, text, width, dest, count, unit, downward, ends):
    """The copy's line (rom_copies.values): the layer's call with the records' place."""
    from .emit import constant_parts    # (here: emit imports this module)
    if downward or ends or not isinstance(count, ir.Const) or isinstance(dest, (str, tuple)):
        stop(writer, f"a copy from {text} down, or whose end the code reads, of a count not known, or to a place that "
                     f"is no address")    # (a fill's end, a device's place)
    items = [item for item in writer.emitter.memory.tables.values() if item.name == text]
    whole = items[0].count * items[0].bits // 8 if len(items) == 1 and items[0].count else None
    if whole is None or count.value * unit != whole:
        stop(writer, f"a copy of 0x{count.value * unit:X} bytes from {text}, not the whole table")
    base, offset = constant_parts(dest)
    record = memory.record_array_place((base.value + offset) & 0xFFFFFF, whole) \
        if isinstance(base, ir.Const) and memory.BOARD_RECORD_ARRAYS else None
    if record is None:
        stop(writer, f"a copy from {text} into no records of BOARD_RECORD_ARRAYS at a constant place")
    taken.add(text)
    return [f"{memory.TABLE_CALLS[text]}({record});"]


def check_options():
    """Stops where memory.TABLE_CALLS is not of its shape (draw_calls.check_options, before the C)."""
    for text, call in sorted(memory.TABLE_CALLS.items()):
        if not isinstance(text, str) or not isinstance(call, str) or not call.isidentifier():
            raise SystemExit(f"TABLE_CALLS: {text!r}: a table's name -> the call of the layer's its copy is")


def check_used():
    """Stops where a table of memory.TABLE_CALLS had no copy the rule took (draw_calls.check_used, after the C)."""
    for text, call in sorted(memory.TABLE_CALLS.items()):
        if text not in taken:
            raise SystemExit(f"TABLE_CALLS: {call}, the call of {text}'s copy, takes nothing")
