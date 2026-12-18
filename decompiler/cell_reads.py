"""A text cell the game reads back outside the layer's calls, as one of the layer's read calls (memory.CELL_WORD_READS,
step 9, t9h).

In a function of memory.TEXT_CELL_CALLS the rule writes every store into a cell as a call of the layer's, and the reads
its patterns take (the blink's flip, the masks, the recolours) go into those calls. What is left is a cell read where
the code only asks what it shows: test_mode_blink_prompt reads the prompt's first cell whole and tests it against 0 (is
the prompt on the screen?) and blanks the cells until one is 0; the unused erase_text_layer_to_blank_cell does the
same; the unused erase_text_layer_to_blank_character reads the cell's low byte (the V70's byte at the cell's address,
the character's low 8 bits) until it is 0. Each such load is the layer's call instead of the cell's word:
- a cell's 16 bits compared with 0 (eq or ne against a constant 0, through widenings): the option's "shows" call,
  video_text_shows(cell), not 0 when the cell shows something (its character or its colour is not 0): the word is 0
  exactly when both are, so the test is the original's for every cell;
- the cell's byte at its own address (8 bits there, or its 16 bits cut to 9 bits or fewer): the option's "character"
  call, video_text_character(cell), cut back to the bits the code read ((uint8_t)video_text_character(cell)): the
  character is the word's low 9 bits, so its low byte is the byte the original read.
Any other load of a cell in such a function that the C prints outside the rule's own text stops the decompile (a read of
the cell's word the layer does not give), and so does an option whose calls the C never writes."""
from v60 import ir

from . import memory
from . import text_cells

used = set()    # (kind, "shows" or "character") the C wrote: check_used's guard
WRAPS = ("zext", "fits")


def refuse(writer, text):
    raise SystemExit(f"CELL_WORD_READS: {writer.function.name}: {text}")


def reads(writer):
    """{id(a load of a cell): (what the code asks of it: "shows", "character" or None, the bits it keeps)} of the
    writer's function, worked out once; {} where the function is none of TEXT_CELL_CALLS' or its kind is none of the
    option's."""
    done = getattr(writer.function, "cell_word_reads", None)
    if done is not None:
        return done
    found = {}
    kind, _entry = text_cells.entry_of(writer.function.name)
    if kind is not None and kind in memory.CELL_WORD_READS:
        for block in writer.function.blocks.values():
            for statement in block.statements + ([block.end] if block.end is not None else []):
                for expression in ir.statement_expressions(statement):
                    visit(writer, kind, expression, None, found)
    writer.function.cell_word_reads = found
    return found


def visit(writer, kind, node, parent, found):
    """Each load of a cell under 'node', with the operator that reads it ('parent', past the widenings)."""
    if isinstance(node, ir.Load):
        if text_cells.is_cell(writer, kind, node):
            found[id(node)] = shape(writer, node, parent)
    through = parent if isinstance(node, ir.Op) and node.name in WRAPS else node
    for child in ir.children(node):
        visit(writer, kind, child, through, found)


def shape(writer, load, parent):
    """("shows", 16) for a cell's 16 bits compared with 0; ("character", bits) for the cell's low byte at its own
    address (8 bits) or its 16 bits cut to 9 bits or fewer; (None, 0) for any other read."""
    if load.bits == 16 and isinstance(parent, ir.Op) and parent.name in ("eq", "ne") and len(parent.args) == 2 \
            and any(isinstance(text_cells.unwrap(arg), ir.Const) and text_cells.unwrap(arg).value == 0
                    for arg in parent.args):
        return "shows", 16
    if load.bits == 16 and isinstance(parent, ir.Op) and parent.name == "trunc" and parent.bits <= 9:
        return "character", parent.bits
    if load.bits == 8 and own_byte(writer, load):
        return "character", 8
    return None, 0


def own_byte(writer, load):
    """True for a byte at the cell's own address (its low byte on the V70): a field's offset 0, or an even constant
    address."""
    field = writer.fields.get(id(load))
    if field is not None:
        return len(field) >= 2 and field[1] == 0
    address = load.address
    while isinstance(address, ir.Op) and address.name in text_cells.WRAPS:
        address = address.args[0]
    return isinstance(address, ir.Const) and address.value % 2 == 0


def text(writer, address, bits, key, plain):
    """The C of a cell's load the option takes, as FunctionWriter.memory gives it ((text, signed, lvalue)); None where
    'key' is no load of the function's the option looks at, or the rule prints the statement itself. 'plain' gives
    the writer's own text of an access ((address, bits, key) -> (text, ...)), for the cell's place."""
    found = reads(writer).get(key)
    if found is None:
        return None
    cells = text_cells.plan(writer)
    if cells and cells.inside:
        return None    # (the rule's own text of a statement it writes as a call)
    what, kept = found
    if what is None:
        refuse(writer, "a read of a cell's word that is no test against 0 nor its character's bits")
    kind, _entry = text_cells.entry_of(writer.function.name)
    place = plain(address, 16, key)
    if place is None:
        refuse(writer, "a cell's read whose place the C does not name")
    call = memory.CELL_WORD_READS[kind][what]
    used.add((kind, what))
    value = f"{call}({text_cells.cell_place(place[0])})"
    if what == "character" and kept < 9:
        value = f"(uint{max(kept, 8)}_t){value}"    # (the bits the code read: the character's low byte)
    return value, False, False


def check_options():
    """Refuses a malformed option: a kind that is no entry of TEXT_CELL_CALLS, or calls other than "shows" and
    "character"."""
    for kind, calls in sorted(memory.CELL_WORD_READS.items()):
        if kind not in memory.TEXT_CELL_CALLS:
            raise SystemExit(f"CELL_WORD_READS: {kind} is no kind of TEXT_CELL_CALLS")
        if not isinstance(calls, dict) or set(calls) != {"shows", "character"} \
                or not all(isinstance(name, str) and name.isidentifier() for name in calls.values()):
            raise SystemExit(f"CELL_WORD_READS: {kind} needs the calls \"shows\" and \"character\", each a C name")


def check_used():
    """After the C: refuses a call of the option the C never wrote."""
    for kind, calls in sorted(memory.CELL_WORD_READS.items()):
        for what in sorted(calls):
            if (kind, what) not in used:
                raise SystemExit(f"CELL_WORD_READS: no read of a cell of {kind} is the layer's {calls[what]}")
