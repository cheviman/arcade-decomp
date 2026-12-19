"""The functions whose text cells stay the board's words, each with its reason (memory.TEXT_CELL_WORDS, step 9, t9h).

A function of the option writes a text cell's word as the original makes it (the chip's halfword: the character in its
low bits, the colour above) and is not translated: the unused print_text_layer_halfwords (its characters are halfwords
or-ed with the attribute byte shifted 8 left, so where a character passes 255 its ninth bit meets the attribute's low
bit, and no record of the program's is one: no value tells the two apart), and the arcade's memory test
(src/arcade/: the decision of 16-12, kept as the original). Each store of 16 bits into a cell there is the layer's
call that takes the board's word, the option's "call" (video_text_word(cell, word)): the PC's back-end keeps the
word as it is, a port's takes it apart into the character (its low 9 bits) and the colour (the rest) as the chip shows
it. The functions are left out of the census of what reads or writes a cell's word, by their reasons.

What is checked (each stops the decompile): a function of the option that is no function of the program, or is one of
TEXT_CELL_CALLS' (the rule writes its cells already); a load of a cell there, or a store of another width than 16 bits;
a function whose reason says "unused" that the program calls or names in a table of its code; after the C, a function
of the option with no store the call took."""
import re

from v60 import ir

from . import memory
from . import text_cells

taken = set()       # function names a store became the call in: check_used's guard
printing = set()    # ids of the stores whose own text is being printed (store's recursion)


def refuse(name, text):
    raise SystemExit(f"TEXT_CELL_WORDS: {name}: {text}")


def entry_of(name):
    """(kind, entry) of the option whose functions name 'name', else (None, None)."""
    for kind, entry in sorted(memory.TEXT_CELL_WORDS.items()):
        if name in entry["functions"]:
            return kind, entry
    return None, None


def store(writer, statement):
    """The line of a store into a cell in a function of the option: the layer's call with the cell and the word; else
    None."""
    if id(statement) in printing:
        return None
    kind, entry = entry_of(writer.function.name)
    if kind is None or not text_cells.is_cell(writer, kind, statement):
        return None
    check_loads(writer, kind)
    if statement.bits != 16:
        refuse(writer.function.name, f"a store of {statement.bits} bits into a cell")
    printing.add(id(statement))
    try:
        lines = writer.statement(statement)
    finally:
        printing.discard(id(statement))
    match = re.fullmatch(r"(.+?) = (.+);", lines[0].strip()) if len(lines) == 1 else None
    if match is None:
        refuse(writer.function.name, f"a store into a cell printed as {lines}")
    taken.add(writer.function.name)
    return [f"{entry['call']}({text_cells.cell_place(match.group(1))}, {match.group(2)});"]


def check_loads(writer, kind):
    """Refuses a load of a cell in the writer's function (the word the call takes is only ever written)."""
    if getattr(writer.function, "cell_words_checked", False):
        return
    for block in writer.function.blocks.values():
        for statement in block.statements + ([block.end] if block.end is not None else []):
            for expression in ir.statement_expressions(statement):
                for node in ir.walk(expression):
                    if isinstance(node, ir.Load) and text_cells.is_cell(writer, kind, node):
                        refuse(writer.function.name, "a read of a cell's word")
    writer.function.cell_words_checked = True


def check_options(names):
    """Refuses a malformed option ('names' the program's function names): a kind that is no array of BOARD_BLOCKS of
    the board's, a call that is no C name, a function that is none of the program's or is one of TEXT_CELL_CALLS', a
    reason that is no text."""
    arrays = {block[2] for block in memory.board_arrays()}
    for kind, entry in sorted(memory.TEXT_CELL_WORDS.items()):
        if kind not in arrays:
            raise SystemExit(f"TEXT_CELL_WORDS: {kind} is no kind of an array of BOARD_BLOCKS")
        if not isinstance(entry, dict) or set(entry) != {"call", "functions"} or not str(entry["call"]).isidentifier():
            raise SystemExit(f"TEXT_CELL_WORDS: {kind} needs a \"call\" (a C name) and its \"functions\"")
        for name, reason in sorted(entry["functions"].items()):
            if name not in names:
                refuse(name, "no function of the program")
            if any(name in cells["functions"] for cells in memory.TEXT_CELL_CALLS.values()):
                refuse(name, "a function of TEXT_CELL_CALLS (the rule writes its cells)")
            if not isinstance(reason, str) or not reason.strip():
                refuse(name, "no reason")


def check_unused(callers, entries_by_name, code_entries):
    """Refuses a function whose reason says it is unused where the program calls it (callers: call_graph's) or keeps it
    in a table of its code (code_entries)."""
    for kind, entry in sorted(memory.TEXT_CELL_WORDS.items()):
        for name, reason in sorted(entry["functions"].items()):
            if not reason.startswith("unused"):
                continue
            function = entries_by_name.get(name)
            if callers.get(function):
                refuse(name, "unused by its reason, but the program calls it")
            if function in code_entries:
                refuse(name, "unused by its reason, but a table of the program's code holds it")


def check_used():
    """After the C: refuses a function of the option no store of which became the call."""
    for kind, entry in sorted(memory.TEXT_CELL_WORDS.items()):
        for name in sorted(set(entry["functions"]) - taken):
            refuse(name, "no store into a cell became the layer's call")
