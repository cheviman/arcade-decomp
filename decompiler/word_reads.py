"""
Name:        word_reads.py
Description: the functions that take a 32-bit value of a native record of one 32-bit value apart (a 24-bit link with a
             byte on top) by masks other than the ones emit already reads (memory.WORD_RECORD_READS)
Version:     0.1.0
Created:     16-12-2026
Modified:    16-12-2026
Author:      Sebastian Toyos

A native record of the loader's can be one 32-bit value of the program's data, a 24-bit link with a byte on top
(symbols.txt's top lines: ROM_MEMBER_LINK_24 and ROM_MEMBER_TOP_BYTE). The emitter reads such a value taken whole into
a register as the pointer to its record, its low 24 bits (value & 0xFFFFFF) as the link member and its bytes the other
way round cut to a byte as the member on top (emit.word_link, word_top: radio_songs[song].title, .sound). OutRunners'
lists of tile pages are such records, and unpack_tile_pages and queue_tile_pages take each apart another way:

    mov.w [R10], R0; mov.w R0, R12; and.w #FF000000, R0      (the value, a copy, and its top byte in place)
    rvbyt R0, R0; shl.w #8, R0 ...                           (the page: the top byte brought down)
    xor.w R0, R12                                            (the link: the value less its top byte)
    test.w [R10]; blt ...                                    (the closing entry: the value's sign)

In the functions of memory.WORD_RECORD_READS, a block's reads of those forms are written as the ones the emitter knows,
each the same value for any 32-bit value 'word':
  - word ^ (word & 0xFF000000)                 -> word & 0xFFFFFF                      (the link)
  - byte_swap(word & 0xFF000000)               -> zext(trunc(byte_swap(word), 8), 32)  (the byte on top)
  - 0 <= word, signed at 32 bits               -> trunc(byte_swap(word), 8) < 0x80, unsigned (the top byte's sign)
where 'word' is a register the block set to a 32-bit load or to a copy of one, or the load itself: the test's, and the
top byte's where no register holds the value any more (the link was read in place) but the load reads the same (no
store, call or effect since, and its address's registers not set again); the masked register is then dead
(cleanup.eliminate). The printer writes the byte on top read from a pointer or a register of the
record's as its member (printed): page_list->page < 0x80u, entry->page. Whether the value is such a record's is
the emitter's: anything else of it read whole still stops the decompile (emit's "read as a number"). A function of the
option none of whose blocks has such a read stops it too.
"""
from v60 import ir

from . import memory

TOP = 0xFF000000
REWRITTEN = {}    # {function name: how many reads it wrote}


def stop(reason):
    raise SystemExit(f"WORD_RECORD_READS: {reason}")


def check_options(names):
    """Each function of the option is one of the program's (names: the C names of its functions)."""
    missing = sorted(set(memory.WORD_RECORD_READS) - set(names))
    if missing:
        stop("no function " + ", ".join(missing))


def is_top_mask(node, whole):
    """The register 'node' masks to its top byte, where it holds a whole value (its key), or None."""
    if isinstance(node, ir.Op) and node.name == "and" and node.args[1] == ir.Const(TOP, 32) \
            and isinstance(node.args[0], ir.Reg) and node.args[0].index in whole:
        return whole[node.args[0].index]
    return None


def top_of(word):
    """The byte on top of a 32-bit value, as the emitter reads it: its bytes the other way round, cut to a byte."""
    return ir.Op("trunc", (ir.Op("helper:byte_swap", (word,), 32),), 8)


def run(function):
    """Writes the function's reads of the forms above (the module's notes); True if it wrote one."""
    if function.name not in memory.WORD_RECORD_READS:
        return False
    count = 0
    for block in function.blocks.values():
        whole, tops = {}, {}    # register -> key of the whole value it holds; register -> key of the top byte it holds
        fresh = {}    # key -> its load, while a load there reads the same value

        def holder(key):
            index = next((index for index, other in sorted(whole.items()) if other == key), None)
            return ir.Reg(index, 32) if index is not None else fresh.get(key)

        def change(node):
            nonlocal count
            if isinstance(node, ir.Op) and node.name == "xor" and len(node.args) == 2 \
                    and all(isinstance(arg, ir.Reg) and arg.bits == 32 for arg in node.args):
                first, second = node.args
                for word, top in ((first, second), (second, first)):
                    if word.index in whole and tops.get(top.index) == whole[word.index]:
                        count += 1
                        return ir.Op("and", (word, ir.Const(0xFFFFFF, 32)), 32)
            if isinstance(node, ir.Op) and node.name == "helper:byte_swap" and isinstance(node.args[0], ir.Reg) \
                    and node.args[0].index in tops:
                word = holder(tops[node.args[0].index])
                if word is not None:
                    count += 1
                    return ir.Op("zext", (top_of(word),), 32)
            if isinstance(node, ir.Op) and node.name == "le" and node.args[0] == ir.Const(0, 32) \
                    and isinstance(node.args[1], ir.Load) and node.args[1].bits == 32:
                count += 1
                return ir.Op("ult", (top_of(node.args[1]), ir.Const(0x80, 8)), 1)
            return None

        for statement in block.statements + ([block.end] if block.end is not None else []):
            ir.map_statement(statement, change)
            if isinstance(statement, ir.SetReg):
                value, index = statement.value, statement.index
                key = whole.get(value.index) if isinstance(value, ir.Reg) else \
                    ("load", id(statement)) if isinstance(value, ir.Load) and value.bits == 32 else None
                top = is_top_mask(value, whole)
                whole.pop(index, None)
                tops.pop(index, None)
                for other, load in list(fresh.items()):
                    if any(isinstance(node, ir.Reg) and node.index == index for node in ir.walk(load.address)):
                        del fresh[other]    # (its address's register set again: a load there reads another value)
                if key is not None:
                    whole[index] = key
                if isinstance(value, ir.Load) and value.bits == 32 and key is not None:
                    fresh[key] = value
                if top is not None:
                    tops[index] = top
            elif isinstance(statement, (ir.Call, ir.Effect)) or not isinstance(statement, (ir.SetTemp, ir.Store,
                                                                                         ir.SetFlag, ir.SetStack)):
                whole.clear()    # (what a call leaves in the registers is none of the block's values)
                tops.clear()
            if not isinstance(statement, (ir.SetReg, ir.SetTemp, ir.SetFlag, ir.SetStack)):
                fresh.clear()    # (a store, a call or an effect may change what a load reads)
    if not count:
        stop(f"{function.name} takes no 32-bit value apart so")
    REWRITTEN[function.name] = count
    return True


def printed(writer, node):
    """C for the byte on top of a native record's 32-bit value read from its pointer or a register of its record's
    (zext or trunc of trunc(byte_swap(value), 8)): page_list->page; None for anything else."""
    while isinstance(node, ir.Op) and node.name in ("zext", "fits") and node.bits >= 8:
        node = node.args[0]
    if isinstance(node, ir.Op) and node.name == "helper:byte_swap" and isinstance(node.args[0], ir.Op) \
            and node.args[0].name == "and" and node.args[0].args[1] == ir.Const(TOP, 32):
        value = node.args[0].args[0]    # (the top byte brought down whole, where the pass found no holder: the same)
    elif isinstance(node, ir.Op) and node.name == "trunc" and node.bits == 8 and isinstance(node.args[0], ir.Op) \
            and node.args[0].name == "helper:byte_swap":
        value = node.args[0].args[0]
    else:
        return None
    found = writer.word_kept(value) if isinstance(value, ir.Reg) else writer.word_record(value)
    if found is None:
        return None
    members = writer.word_members(found[1])
    pointer = found[0]
    return f"{pointer[1:]}.{members[2]}" if pointer.startswith("&") else f"{pointer}->{members[2]}"


def base_name(writer, node):
    """The name typed_bases takes for a register a field is read through that is a pointer to such records (a list
    the function walks: page_list): the pointer's own, as for any pointer the C keeps; None for any other register,
    or with the option empty (register_read's name, which stops at such a pointer read as a number)."""
    if not (memory.WORD_RECORD_READS or memory.WORD_RECORD_ARRAYS) or node.index in writer.context:
        return None
    name = writer.vars.use_name(node)
    kind = writer.local_pointers.get(name) if name is not None else None
    return f"address_of({name})" if kind is not None and writer.word_members(kind) is not None else None


def loaded(writer, node):
    """(the record's pointer, its kind) where 'node' is the 32-bit load of a native record's value of one 32-bit value
    that the pass put where the value is taken apart (its link read in place: page_list->packed), as word_kept gives a
    register's; None for anything else."""
    found = writer.word_record(node) if isinstance(node, ir.Load) else None
    if found is None:
        return None
    return found
