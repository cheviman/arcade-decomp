"""The text layer's cells kept as the layer's own records, not as the chip's halfwords (memory.TEXT_CELL_STORAGE,
step 9, t9h).

Once the game's C reaches a cell of the text layer only through the layer's calls (TEXT_CELL_CALLS' stores, fills,
flips and masks; CELL_WORD_READS' reads back; TEXT_CELL_WORDS' whole words of the code that is not translated), nothing
of it reads or writes the chip's word any more, so the layer can keep the cell as it likes: the option names, for a
kind of an array of BOARD_BLOCKS, the record its values are (STRUCT: struct STRUCT, which the runtime's video/layer.h
declares as the cell's character and colour). pointers.element_ctype gives that type for the kind's values: the
array's member in its memory's structure (src/ram.h, at the same place and of the same size: the record is a halfword
wide), the pointers the C keeps into it, the program's tables of links into it. The back-end packs the chip's word where
it shows the layer to the board's devices.

The guard: a load or a store of a cell the C would still print as the cell's word (outside the rules' own text), and a
fill of cells no rule takes (fill_halfwords over the cells), stop the decompile once the C is written (the first one the
emitter met: so a rule's own refusal, which stops it while it writes the C, and the other options' checks of what the C
used, which come before this one's, keep their messages), and so does an option whose kind no type of the C is."""
from v60 import ir

from . import cell_words
from . import memory
from . import text_cells

used = set()    # the kinds whose type the C asked for (pointers.element_ctype): check_used's guard
left = []       # (function, what) of each cell's word or fill the C printed as halfwords, in the emitter's order


def ctype(kind):
    """The C type of a value of the kind's array the option keeps as a record, or None."""
    name = memory.TEXT_CELL_STORAGE.get(kind)
    if name is None:
        return None
    used.add(kind)
    return f"struct {name}"


def refuse(writer, text):
    """Notes a cell the C prints as its word, which check_used refuses."""
    left.append((writer.function.name, text))


def cells(writer):
    """{id(a load or a store of a cell of a kind of the option's)} of the writer's function, worked out once."""
    done = getattr(writer.function, "cell_storage_accesses", None)
    if done is not None:
        return done
    found = set()
    arrays = {block[2] for block in memory.board_arrays()}
    kinds = [kind for kind in sorted(memory.TEXT_CELL_STORAGE) if kind in arrays]    # (none in the sound program)
    for block in writer.function.blocks.values() if kinds else ():
        for statement in block.statements + ([block.end] if block.end is not None else []):
            if isinstance(statement, ir.Store):
                note(writer, kinds, statement, found)
            for expression in ir.statement_expressions(statement):
                for node in ir.walk(expression):
                    if isinstance(node, ir.Load):
                        note(writer, kinds, node, found)
    writer.function.cell_storage_accesses = found
    return found


def note(writer, kinds, access, found):
    if any(text_cells.is_cell(writer, kind, access) for kind in kinds):
        found.add(id(access))


def guard(writer, key, address, bits):
    """Refuses the access 'key' (FunctionWriter.memory's) where it is a cell of the option's kinds the C would print
    as its word: none of the rules' own text (TEXT_CELL_CALLS' calls, CELL_RECORDS' pairs of cells, TEXT_CELL_WORDS' word
    handed whole; CELL_WORD_READS' reads give the place themselves)."""
    if key not in cells(writer):
        return
    plan = text_cells.plan(writer)
    if (plan and (plan.inside or key in plan.pairs)) or cell_words.printing:
        return    # (CELL_RECORDS' two cells of a record: text_cells' store finds their places, cell_records.lines)
    found = writer.memory_plain(address, bits, key)
    refuse(writer, f"a cell's word the C reads or writes as a halfword, {found[0] if found else "at a place with no name"}")


def fill(writer, kind):
    """Refuses a fill of cells of the option's kinds no rule took (the C's fill_halfwords over them)."""
    if kind in memory.TEXT_CELL_STORAGE:
        refuse(writer, "a fill of cells no rule takes, as halfwords")


def check_options():
    """Refuses a malformed option: a kind that is no entry of TEXT_CELL_CALLS, a record's name that is no C name."""
    for kind, name in sorted(memory.TEXT_CELL_STORAGE.items()):
        if kind not in memory.TEXT_CELL_CALLS:
            raise SystemExit(f"TEXT_CELL_STORAGE: {kind} is no kind of TEXT_CELL_CALLS")
        if not isinstance(name, str) or not name.isidentifier():
            raise SystemExit(f"TEXT_CELL_STORAGE: {kind}: {name!r} is no C name")


def check_used():
    """After the C: refuses the first cell's word or fill of halfwords the C printed, and a kind whose type the C never
    wrote."""
    if left:
        name, text = left[0]
        raise SystemExit(f"TEXT_CELL_STORAGE: {name}: {text}")
    for kind in sorted(memory.TEXT_CELL_STORAGE):
        if kind not in used:
            raise SystemExit(f"TEXT_CELL_STORAGE: no value of {kind} in the C")
