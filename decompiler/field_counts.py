"""A number of bytes a field of the state holds, added to the address of a value of an array of the board's areas, as
a number of the array's values (memory.BOARD_ARRAY_FIELD_COUNTS, step 9, t9b).

OutRunners' unused kanji_text_viewer_update keeps its cursor as a number of bytes into a row of the text layer, in its
object's x (0xA, 0xC or 0xE: the three digits' cells), and its cursor's cell is 31F500 + x: in the C a pointer made
from a number (pointer_to(address_of(&video->text_layer[TEXT_CELL(0, 10)]) + current_object->x)). Where every store
of the field in the function is a small constant, or the field moved by a constant, each a whole number of the
array's values, the field holds a whole number of them wherever it is read there, and the pointer is the value that
many values on: &video->text_layer[TEXT_CELL(0, 10) + current_object->x / 2u].

What is checked (each stops the decompile): the entry names a function and a member of symbols.txt's structures; a
store of the field there of anything else (a value worked out, an odd number of bytes). After the C, an entry whose
function made no such pointer (decompile.py's guard)."""
from v60 import ir

from . import memory

taken = set()    # the functions a pointer was made in: decompile.py's guard
WRAPS = ("zext", "fits", "trunc")


def refuse(writer, text):
    raise SystemExit(f"BOARD_ARRAY_FIELD_COUNTS: {writer.function.name}: {text}")


def unwrap(node):
    while isinstance(node, ir.Op) and node.name in WRAPS:
        node = node.args[0]
    return node


def member(writer, text):
    """(struct, offset) of the entry's "struct.field", or a refusal."""
    struct, _, name = text.partition(".")
    for offset, found in writer.emitter.layouts.names.get(struct, {}).items():
        if found == name:
            return struct, offset
    refuse(writer, f"{text} is no field of symbols.txt's structures")


def index(writer, count, size):
    """The number of the array's values (of 'size' bytes) the byte count 'count' is, where it reads the entry's field
    in a function of the option: count / size; None for any other count."""
    text = memory.BOARD_ARRAY_FIELD_COUNTS.get(writer.function.name)
    load = unwrap(count)
    if text is None or not isinstance(load, ir.Load) or size & (size - 1):
        return None
    field = member(writer, text)
    if tuple((writer.fields.get(id(load)) or ())[:2]) != field:
        return None
    for block in writer.function.blocks.values():
        for statement in block.statements:
            if isinstance(statement, ir.Store) and tuple((writer.fields.get(id(statement)) or ())[:2]) == field:
                check_store(writer, statement, field, size)
    taken.add(writer.function.name)
    return ir.op("udiv", (count, ir.Const(size, count.bits)), count.bits)


def check_store(writer, statement, field, size):
    """Stops where a store of the field is no whole number of values: a small constant, or the field moved by one."""
    value = unwrap(statement.value)
    if isinstance(value, ir.Const):
        whole = value.value % size == 0 and memory.small(value)
    elif isinstance(value, ir.Op) and value.name in ("add", "sub") and len(value.args) == 2:
        read = unwrap(value.args[0])
        step = unwrap(value.args[1])
        whole = isinstance(read, ir.Load) and tuple((writer.fields.get(id(read)) or ())[:2]) == field \
            and isinstance(step, ir.Const) and step.value % size == 0
    else:
        whole = False
    if not whole:
        refuse(writer, f"a store of {field[0]}'s field at {field[1]:X} that is no whole number of the array's values")


def check_used():
    """Stops where an entry's function made no such pointer (decompile.py, after the C)."""
    for function in sorted(set(memory.BOARD_ARRAY_FIELD_COUNTS) - taken):
        raise SystemExit(f"BOARD_ARRAY_FIELD_COUNTS: {function} makes no pointer into an array from its field")
