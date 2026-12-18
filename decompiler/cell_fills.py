"""A fill of text cells whose value the C writes as a constant (memory.CONSTANT_CELL_FILLS, step 9, t9h).

TEXT_CELL_CALLS' fill (text_cells.fill, t9b) takes a fill of the layer's cells (fill_halfwords of the array) where every
definition of the fill's value register (R26) is a constant of no colour. clear_text_layer sets R26 to 0 once before its
loop of fills, and the emitter prints the value as the constant it knows (fill_halfwords(block, block_halfwords, 0u)):
no definition reaches the fill in the variables' map, and text_cells.fill stops there. In a function of the option,
a fill of the kind's cells whose value the emitter writes as a literal constant (0u, 0x20u) that fits the character's
bits (no colour) is the layer's fill call with that character and colour 0, as text_cells.fill writes it.

What is checked (each stops the decompile): a function of the option that is none of TEXT_CELL_CALLS' fill functions; a
fill there whose value is no literal constant, or one with colour bits; after the C, a function with no fill taken."""
import re

from . import memory
from . import text_cells

taken = set()    # function names a fill was taken in: check_used's guard


def refuse(name, text):
    raise SystemExit(f"CONSTANT_CELL_FILLS: {name}: {text}")


def fill(writer, kind, place, count, value):
    """The layer's fill call for a fill of the kind's cells in a function of the option; None for any other."""
    name = writer.function.name
    if name not in memory.CONSTANT_CELL_FILLS:
        return None
    cells, entry = text_cells.fill_entry_of(name)
    if cells != kind:
        return None
    match = re.fullmatch(r"(0x[0-9A-F]+|[0-9]+)u", value.strip())
    if match is None:
        refuse(name, f"a fill of cells with {value}, no constant the C writes")
    if int(match.group(1), 0) & 0xFFFF > (1 << entry["shift"]) - 1:
        refuse(name, f"a fill of cells with {value}, a constant with a colour")
    taken.add(name)
    text_cells.fills.add((kind, name))
    return f"{entry['fill']}({place}, {count}, {value}, 0u);"


def check_options():
    """Refuses a function of the option that is none of TEXT_CELL_CALLS' fill functions."""
    for name in sorted(memory.CONSTANT_CELL_FILLS):
        if text_cells.fill_entry_of(name)[0] is None:
            refuse(name, "no fill function of TEXT_CELL_CALLS")


def check_used():
    """After the C: refuses a function of the option with no fill taken."""
    for name in sorted(memory.CONSTANT_CELL_FILLS - taken):
        refuse(name, "no fill of cells with a constant")
