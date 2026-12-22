"""The sound program's tables of links (memory.ROM_LINK_TABLES for the Z80, from game_profile.SOUND_LINK_TABLES):
tables of 16-bit addresses of its data that the C reads as arrays of pointers, pcm_pitch_tables[semitone][bend], as
the game's (decompile.py). The runtime makes each one's array when it hooks the program to the board
(runtime/src/sound_cpu.c), from the table's words, as many as its line of sound_symbols.txt says (ADDRESS table
NAME[COUNT] u16 TARGET): sound_link_tables and sound_link_table_counts in tables.c. A table the code reads past its
links (game_profile.SOUND_LINK_REACH: name -> how many entries its 8-bit index reaches) has that many made, each from
the word there as the Z80 reads it: a place of the program's data, or of the RAM it shares (fm_patches[0x7F], whose
word F80D is sequence player 15's bytes 0D on), or none."""
import re

from decompiler import cprint
from decompiler import memory
from decompiler import pointers
from v60 import ir

MOVES = {}                    # (function, kind) -> "signed" or "unsigned": game_profile.SOUND_LINK_MOVES
REACH = {}                    # name -> the entries its 8-bit index reaches: game_profile.SOUND_LINK_REACH
USED = set()                  # ... the pairs a move took


def set_up(emitter, known):
    """Makes the tables of memory.ROM_LINK_TABLES the emitter's tables of links: each one's kind from its line of
    sound_symbols.txt, a u16 table with a count and a target that is a record or an elements kind of the program
    ROM's; a table of game_profile.SOUND_LINK_REACH has as many as its index reaches. Stops the decompile at a table
    that is none, and at a reach of no table of links or not past its links up to 256."""
    import game_profile
    global MOVES, REACH
    REACH = dict(getattr(game_profile, "SOUND_LINK_REACH", {}))
    MOVES = dict(getattr(game_profile, "SOUND_LINK_MOVES", {}))
    if any(way not in ("signed", "unsigned") for way in MOVES.values()):
        raise SystemExit("SOUND_LINK_MOVES: a move is \"signed\" or \"unsigned\"")
    USED.clear()
    if MOVES and not memory.ROM_LINK_TABLES:
        raise SystemExit("SOUND_LINK_MOVES: there are no tables of links (SOUND_LINK_TABLES)")
    emitter.link_moves = moved if MOVES else None
    pointers.LINK_TABLES = {}
    pointers.LINK_TABLE_KINDS = {}
    emitter.link_tables = {}
    emitter.link_counts = {}
    emitter.link_addresses = {}
    for name in sorted(memory.ROM_LINK_TABLES):
        if not memory.LOADED_TABLES:
            raise SystemExit("SOUND_LINK_TABLES: the runtime makes them from the loaded tables (SOUND_LOADED_TABLES)")
        address = next((address for address, (other, _kind) in known.record_tables.items() if other == name), None)
        elements = known.record_tables[address][1] if address is not None else None
        target = known.targets.get((elements, 0)) if elements in known.arrays else None
        if target is None or target[1] != 16:
            raise SystemExit(f"SOUND_LINK_TABLES: {name} is no table of 16-bit links (ADDRESS table NAME[COUNT] KIND, "
                             "elements KIND u16 TARGET)")
        if address not in known.counts:
            raise SystemExit(f"SOUND_LINK_TABLES: {name} has no count of its links (NAME[COUNT])")
        kind = pointers.link_kind(target[0])
        if kind[0] not in pointers.ROM_STRUCTS or kind[1] or len(kind) != 2:
            raise SystemExit(f"SOUND_LINK_TABLES: {name}'s links lead to no record of the program ROM's")
        pointers.LINK_TABLES[name] = emitter.pointer_ctype(kind[0])
        emitter.link_tables[name] = kind[0]
        emitter.link_counts[name] = known.counts[address]
        emitter.link_addresses[address] = name
    for name, count in sorted(REACH.items()):
        if name not in emitter.link_counts:
            raise SystemExit(f"SOUND_LINK_REACH: {name} is no table of links (SOUND_LINK_TABLES)")
        if not (isinstance(count, int) and emitter.link_counts[name] < count <= 0x100):
            raise SystemExit(f"SOUND_LINK_REACH: {name} reaches {count!r} entries, not past its "
                             f"{emitter.link_counts[name]} links up to the 256 of an 8-bit index")
    # (the elements kinds that only tables of links have: a pointer that walks one of those tables)
    emitter.link_elements = {
        kind: emitter.link_tables[name] for name, kind in known.record_tables.values() if name in emitter.link_tables
        and all(other in emitter.link_tables for other, its in known.record_tables.values() if its == kind)}


def constant_element(emitter, node):
    """(C, structure) of an element of a table of links read at a constant address past its first entry
    (part_templates[1], whose index the constants folded into the address), or None."""
    if not isinstance(node, ir.Load) or node.bits != pointers.POINTER_BITS or not isinstance(node.address, ir.Const):
        return None
    for address, name in getattr(emitter, "link_addresses", {}).items():
        index, odd = divmod(node.address.value - address, pointers.POINTER_BITS // 8)
        if not odd and 0 < index < emitter.link_counts[name]:
            return f"{name}[{index}]", emitter.link_tables[name]
    return None


def counts(emitter, loaded):
    """{name: how many links it holds} of the tables 'loaded' ((address, name)) that hold links."""
    held = getattr(emitter, "link_counts", {})
    return {name: REACH.get(name, held[name]) for _, name in loaded if name in held}


def registry(emitter, loaded):
    """The lines tables.c adds after memory.table_registry's ('loaded' its tables, (address, name)): how many links
    each of sound_link_tables holds, in its order."""
    links = [name for _, name in loaded if name in getattr(emitter, "link_counts", {})]
    if not links:
        return []
    held = (["/* how many links each of them holds (sound_symbols.txt: NAME[COUNT]), or as many entries as the code's",
             "   index reaches past them (SOUND_LINK_REACH) */"] if REACH
            else ["/* how many links each of them holds (sound_symbols.txt: NAME[COUNT]) */"])
    return ([""] + held + ["const size_t sound_link_table_counts[] =", "{"]
            + [f"\t{REACH.get(name, emitter.link_counts[name])},    /* {name}"
               + (f": its {emitter.link_counts[name]} links and past them */" if name in REACH else " */")
               for name in links] + ["};"])


def moved(writer, text, struct, terms, offset):
    """C for the link 'text' (a pointer to values of the elements kind 'struct') moved by the sum of 'terms' and
    'offset' bytes, where the terms are one 16-bit number added a whole number of times the size of a value, the
    Z80's add hl,de twice for words (the run + 2 x the bend), three times for a drum kit's notes of 3 bytes:
    text + (int16_t)number (times so many values), by the profile's word (game_profile.SOUND_LINK_MOVES:
    (function, kind) -> "signed") that the number is a signed one, the move going back as well as on, or
    text + number with "unsigned", the move only on; that the place it reaches is in the data the link leads into
    is the data's. None for any other move, or one of a pair the profile does not name. With no 'text', terms[0] is
    the whole sum, a pointer the C keeps to such values moved so (the voice's pitch moved again by its tune)."""
    if text is None:
        found = kept_pointer(writer, terms[0], struct)
        if found is None:
            return None
        text, terms = found
    size = pointers.STRUCTS.get(struct)
    if offset or size is None or not terms or len(terms) % size or any(term != terms[0] for term in terms) \
            or terms[0].bits != pointers.POINTER_BITS:
        return None
    pair = (writer.function.name, struct)
    if pair not in MOVES:
        return None
    USED.add(pair)
    number = writer.printer.wrap(writer.printer.any(terms[0]), cprint.UNARY)
    times = len(terms) // size
    if MOVES[pair] == "signed":
        return f"{text} + (int16_t){number}" + (f" * {times}" if times > 1 else "")
    return f"{text} + {number}" + (f" * {times}u" if times > 1 else "")


def kept_pointer(writer, node, struct):
    """(C of the pointer, the other terms) where the 16-bit sum 'node' is one register that holds a pointer the C keeps
    to values of 'struct' (FunctionWriter.kept_node) plus other terms, no constant among them; else None."""
    terms = []

    def gather(part):
        if isinstance(part, ir.Op) and part.name == "add" and part.bits == pointers.POINTER_BITS:
            gather(part.args[0])
            gather(part.args[1])
        else:
            terms.append(part)
    gather(node)
    held = [(term, writer.kept_node(term)) for term in terms]
    held = [(term, kept[0]) for term, kept in held if kept is not None and kept[1] == struct]
    if len(held) != 1 or any(isinstance(term, ir.Const) for term in terms):
        return None
    return held[0][1], [term for term in terms if term is not held[0][0]]


# the tables the sound layer reads in the program's place (game_profile.SOUND_LAYER_TABLES: z80/events.py)
LAYER_TABLES = frozenset()


def check_used(emitter, texts):
    """Stops the decompile at a table of SOUND_LINK_TABLES no function reads ('texts': entry -> the C of each), and at
    a pair of SOUND_LINK_MOVES no move took. A read is the table indexed, NAME[, in the code (a comment that names it
    is none)."""
    codes = [re.sub(r"/\*.*?\*/", "", text, flags=re.S) for text in texts.values()]
    for name in sorted(set(emitter.link_tables) - LAYER_TABLES):
        if not any(re.search(rf"\b{name}\[", code) for code in codes):
            raise SystemExit(f"SOUND_LINK_TABLES: no function reads {name}")
    left = sorted(set(MOVES) - USED)
    if left:
        raise SystemExit("SOUND_LINK_MOVES: no link of these moves by a 16-bit number of its values: "
                         + ", ".join(f"{function} ({kind})" for function, kind in left))


# the driver's reader of a table's 16-bit entry (SegaSonic's and OutRunners' read_table_word): push bc; ld c,a;
# ld b,0; add hl,bc; add hl,bc; ld c,(hl); inc hl; ld h,(hl); ld l,c; pop bc; ret
TABLE_READER = bytes.fromhex("C5 4F 06 00 09 09 4E 23 66 69 C1 C9")


WRITTEN_IN = set()    # the readers every call of which inline_reads wrote in its caller (their entries)


def inline_reads(built, program, known):
    """Writes the calls of game_profile.SOUND_TABLE_READERS' functions (name -> the tables) whose table, the HL the
    caller sets to a constant before the call in the same block, is one of the function's tables as what the function
    does, in the caller, so that the caller reads the table by its name (read_table_word: instruments[program], a link
    of a table of links, SOUND_LINK_TABLES; engine_pitches[revs]). The function is the driver's reader (TABLE_READER:
    HL the 16-bit entry A of the table at HL, BC kept, A as it was, the carry the second add's): in its place the
    caller gets its time (its block's z80_block: the caller's block ends after the call, so the time passes in the same
    order) and HL = the word at HL + 2 A. 'built' entry -> Function, 'program' the loaded program, 'known'
    sound_symbols.txt's names. A reader with no call left is noted in WRITTEN_IN: it takes what it reads, and hands
    back what its "result" lines say, as a function nothing calls (decompile_sound.open_entries). Stops at a function
    that is not that reader, and at a table of the profile no call reads."""
    import game_profile
    from . import lift
    readers = dict(getattr(game_profile, "SOUND_TABLE_READERS", {}))
    WRITTEN_IN.clear()
    tables = {name: address for address, (name, _kind) in list(known.record_tables.items()) + list(known.tables.items())}
    jumps = {}
    if getattr(game_profile, "SOUND_INDEX_SWITCHES", False):
        # (and its jump tables, whose entry the JP (HL) after the call jumps to: memory.INDEX_SWITCHES)
        jumps = {symbol.name: address for address, symbol in program.symbols.items() if symbol.kind == "jumps"}
        tables.update(jumps)
    for reader, wanted in sorted(readers.items()):
        entry = next((entry for entry, name in program.names.items() if name == reader), None)
        body = built[entry] if entry in built else None
        if body is None or len(body.blocks) != 1 \
                or bytes(program.mem.r8(entry + at) for at in range(len(TABLE_READER))) != TABLE_READER:
            raise SystemExit(f"SOUND_TABLE_READERS: {reader} is not the driver's reader of a table's 16-bit entry "
                             "(push bc; ld c,a; ld b,0; add hl,bc; add hl,bc; ld c,(hl); inc hl; ld h,(hl); ld l,c; "
                             "pop bc; ret)")
        unknown = sorted(name for name in wanted if name not in tables)
        if unknown:
            raise SystemExit(f"SOUND_TABLE_READERS: {reader}: no table {', '.join(unknown)} in sound_symbols.txt")
        addresses = {tables[name]: name for name in wanted}
        time = next(iter(body.blocks.values())).statements[0]
        if not isinstance(time, ir.Effect) or time.name != "z80_block":
            raise SystemExit(f"SOUND_TABLE_READERS: {reader}'s block does not start with its time")
        inlined = set()
        for function in built.values():
            for block in function.blocks.values():
                for at, statement in enumerate(block.statements):
                    if not isinstance(statement, ir.Call) or statement.target != entry:
                        continue
                    table = next((earlier.value for earlier in reversed(block.statements[:at])
                                  if isinstance(earlier, ir.SetReg) and earlier.index == lift.HL), None)
                    if not isinstance(table, ir.Const) or table.value not in addresses:
                        continue
                    done = read_at(time, statement.origin)
                    for each in done:
                        each.origin = statement.origin
                    block.statements[at:at + 1] = done
                    inlined.add(addresses[table.value])
                    if addresses[table.value] in jumps:
                        jump_through(function, block, addresses[table.value], table.value)
                    break    # (a block ends after its call)
        left = sorted(set(wanted) - inlined)
        if left:
            raise SystemExit(f"SOUND_TABLE_READERS: no call of {reader} reads {', '.join(left)}")
        if not any(isinstance(statement, ir.Call) and statement.target == entry
                   for function in built.values() for block in function.blocks.values()
                   for statement in block.statements):
            WRITTEN_IN.add(entry)    # (every call written in: the C keeps it whole, as a function nothing calls)


def jump_through(function, block, table, base):
    """The JP (HL) right after a read of the jump table 'table' (at 'base') jumps through the read itself, the word
    at base + A + A (A what the read had: the jump's block, which only the read's leads to, holds nothing but its time),
    so that the switch goes on A (emit.switch_index); HL still gets the word, for what the cases read of it."""
    from . import lift
    following = function.blocks.get(block.end.target) if isinstance(block.end, ir.Goto) else None
    if following is None or not isinstance(following.end, ir.Switch) or following.end.address != ir.Reg(lift.HL, 16) \
            or any(not (isinstance(statement, ir.Effect) and statement.name == "z80_block")
                   for statement in following.statements) \
            or sum(block.end.target in other.successors() for other in function.blocks.values()) != 1:
        raise SystemExit(f"SOUND_INDEX_SWITCHES: {function.entry:04X}: {table} read with no jump through it right "
                         "after (JP (HL), the block's only way in)")
    index = ir.zext(ir.Reg(lift.A, 8), 16)
    following.end.address = ir.Load(ir.op("add", (ir.op("add", (ir.Const(base, 16), index), 16), index), 16), 16)


def read_at(time, origin):
    """What the driver's table reader does, for its call at 'origin': its time ('time', its z80_block), then HL + A
    twice (the carry of the second add the flag's), then HL = the 16-bit word there, the Z80's order."""
    import copy
    from . import lift
    hl, index = ir.Reg(lift.HL, 16), ir.Temp(f"table_entry_{origin:04X}", 16)
    statements = [copy.deepcopy(time), ir.SetTemp(index, ir.zext(ir.Reg(lift.A, 8), 16))]
    for step in (1, 2):
        total = ir.Temp(f"table_place_{step}_{origin:04X}", 16)
        statements += [ir.SetTemp(total, ir.op("add", (hl, index), 16)),
                       ir.SetFlag("cy", ir.op("carry_add", (hl, index, ir.Const(0, 1)), 1)),
                       ir.SetReg(lift.HL, total)]
    return statements + [ir.SetReg(lift.HL, ir.Load(hl, 16))]
