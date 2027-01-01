"""
Name:        plain_noise_report.py
Description: noise_report.py's meter for a game whose C has nothing of its board's: counts what is left of the CPU, of the
             board and of the decompiler in the C (src/, src/sound/) and compares it with the counts last saved
Version:     0.1.0
Created:     17-10-2026
Modified:    01-01-2027
Author:      Sebastian Toyos

noise_report.py runs it for a game whose profile says NOISE_REPORT = "plain_noise_report" (The Simpsons').

Every kind of leftover the C can still have, counted in one pass over the generated C, so a round of work
shows what it took away and nothing comes back unseen: gotos, functions and locals named after an address
or a register, values the decompiler works out once named by a number, the registers the C keeps as globals,
fields, memory and tables of the ROM named after their place, memory reached through computed addresses, results written back
again before an early return (a function writes them once, at its end, where its ways out can meet), jumps
out of a table, ROM addresses printed as numbers, functions without a comment, data read through its ROM
address instead of a table or structure with a name, tables the C names over the ROM (src/ram.h), functions
the board puts its own in place of. The counts are compared with tools/noise_baseline.txt; a count that went up makes the run fail.

Two measures of how much of the C is clean, function by function and line by line: with nothing at all
of the above (clean), and with nothing but what the C has to keep to do what the original does
(faithful): the registers the C keeps as globals, where a value goes from one function to another
through them (the scratch ones are locals wherever it does not), several fields read or written in
one access, as the original's one instruction does (AS/AT, a table read at another width), and a part
of a value changed in place, the rest of it kept, as a byte or halfword instruction on a wider value does
(x = (x & ~0xFFu) | ..., or a pointer moved within its 64 KB page, (p & ~0xFFFFu) | (uint16_t)(p + d)).
A partial write that puts a part of one value into another ((y & ~0xFFu) | x) is a leftover in both
measures (mixed_partial_writes). Memory reached through an address the code works out is faithful only in
the routines the game's profile lists as working on memory by its address, whatever is there
(game_profile.MEMORY_ROUTINES: a memory test, a checksum, a copy), each with why. The README explains
each of those.

Apart from those (the reference project's meter, outrunners-decomp), what keeps the game's state and its data tied
to the board (MODEL, in the game's C): the structures it reaches by casting an address of the memory, the variables
the headers keep at a fixed address, addresses of the memory, of code and of tables used as values, places worked
out within a page or by the memory's order, memory moved or filled through its address, the screen's places, pointers
turned into addresses and back; and how much of the game's C has none of them. Three kinds count functions, for the
parts of the round: the ones that use an address or a bank of the ROM (rom_functions), the ones that reach the tiles
by a cell's number or go round the drawing layer (tile_functions) and the CPU's arithmetic still called (cpu_helpers).
Names made up of an address count where a comment gives one, or a structure declares one no code reads, and, where
the game's profile says so (DATA_COMMENTS), the headers' data without a comment; where it says so (SOUND_MODEL), the
same model of the sound program's C (src/sound), in kinds of its own. What belongs to one game (its places, the names
of its screen's calls) is game_profile's NOISE_ settings. tools/check_noise_report.py shows each kind counting.

Usage: python tools/noise_report.py [--save] [--src DIR] [--files] [--list KIND]
  --list   the places a kind counts, one a line (file:line: function: what), for the sessions that take them out
  --save   write the counts as the new baseline (after a round that took something away)
  --src    count another copy of the C (tools/decompile.py --out DIR) against the same baseline
  --files  also the data read through its ROM address and the tables named after theirs, file by file
"""
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import game_profile  # noqa: E402  (the game's: its root)
ROOT = game_profile.ROOT
# function -> why it works on memory by its address (the faithful measure takes its mem_access as the original's)
MEMORY_ROUTINES = getattr(game_profile, "MEMORY_ROUTINES", {})
# the names of the main CPU's registers, which its C names its values after until a line names them (rN by
# default, the V60's; the profile's NOISE_REGISTERS for another CPU: the 68000's d0-d7 and a0-a6)
CPU_REGISTER = getattr(game_profile, "NOISE_REGISTERS", r"r\d+")
# a bool is a control variable of gotos.py's, but where the pass "flags" writes what is only true or false as one
CONTROL = "\tbool " if "flags" not in getattr(game_profile, "PLAINER", ()) else None
# whether a switch counts as one on code addresses by its cases, the code's address written as a number (case
# 0x048F62u:), whatever its variable is called: the profile's CODE_SWITCH_CASES (TMNT's, whose switches on the handler a
# table holds name their cases after the functions they run); by default, by its variable (jump_target)
CODE_CASE = re.compile(r"\bcase 0x0[0-9A-F]{5}u?:") if getattr(game_profile, "CODE_SWITCH_CASES", False) else None
BASELINE = ROOT / "tools" / "noise_baseline.txt"
# ---- the board's memory model: what the game's profile says (NOISE_ settings; a game that says nothing counts what
# every game writes the same way)
# the places of the memory the game keeps variables at: [(first, end)]
RAM_PLACES = getattr(game_profile, "NOISE_RAM_PLACES", getattr(game_profile, "RAM_STRUCTURE", ()))
# names of places of the memory the runtime's headers give (MEMORY_SPRITES), counted as addresses used as values
PLACE_NAMES = getattr(game_profile, "NOISE_PLACE_NAMES", ())
# the variables that hold a place (a regex of their names): a number given to one, compared with it or added to it is
# an address; a number anywhere else is taken for a value (a sound command, a wait)
ADDRESS_VARIABLES = getattr(game_profile, "NOISE_ADDRESS_VARIABLES", "")
TILE_CALLS = getattr(game_profile, "NOISE_TILE_CALLS", ())          # the screen's calls that take a tile's cell by number
CELL_NAMES = getattr(game_profile, "NOISE_CELL_NAMES", ())          # the names a cell's number is worked out with
VIDEO_PORTS = getattr(game_profile, "NOISE_VIDEO_PORTS", "")        # the video chips' registers (a regex of names)
SPRITE_STRUCTS = getattr(game_profile, "NOISE_SPRITE_STRUCTS", ())  # the structures of the sprites' memory
BLOCK_CALLS = getattr(game_profile, "NOISE_BLOCK_CALLS", ())        # the calls that move or fill memory by its address
CONVERSION_CALLS = getattr(game_profile, "NOISE_CONVERSION_CALLS", ())  # the game's own calls from a number to a pointer
BANK_NAMES = getattr(game_profile, "NOISE_BANK_NAMES", ())          # what says which bank of the ROM is chosen
CPU_HELPERS = getattr(game_profile, "NOISE_CPU_HELPERS", "")        # the calls that do a CPU instruction's work (a regex)
LOADER_FILES = getattr(game_profile, "NOISE_LOADER_FILES", ())      # files of src/ that are the loader's, not the game's
DATA_COMMENTS = getattr(game_profile, "DATA_COMMENTS", False)
SOUND_MODEL = getattr(game_profile, "SOUND_MODEL", False)
SOUND_RAM_AREA = getattr(game_profile, "SOUND_RAM_AREA", (0, 0))
# the calls that reach the original's memory by its places, or pick a variable by one
ACCESS_CALLS = getattr(game_profile, "NOISE_ACCESS_CALLS", ())
TABLE_CALLS = getattr(game_profile, "NOISE_TABLE_CALLS", ())          # reads of the program's data by where it is in it
ROW_STEP = getattr(game_profile, "NOISE_ROW_STEP", "")                # a regex: a cell's number moved by a row
SPRITE_OWN_FIELDS = getattr(game_profile, "NOISE_SPRITE_OWN_FIELDS", ())  # fields of SPRITE_STRUCTS that are no picture
COORDINATE_CALLS = getattr(game_profile, "NOISE_COORDINATE_CALLS", ())    # calls of BOARD_PLACES that take a coordinate
SOUND_BUS_CALLS = getattr(game_profile, "NOISE_SOUND_BUS_CALLS", ())      # the sound's calls that stand for a register
_REPLACED = getattr(game_profile, "SOUND_REPLACED_FILE", None)
UNBUILT = (f"sound/{_REPLACED[0]}.c",) if _REPLACED else ()              # files of src/ the game does not build
UNNAMED_ADDRESSES = getattr(game_profile, "DECOMPILE_REPORTS", ROOT / "build" / "decompile") / "unnamed_addresses.txt"


def built(path, source):
    """Whether a file of 'source' is part of the program: not the board's functions kept for reading (board/,
    board_calls.py) nor what UNBUILT names."""
    relative = path.relative_to(source)
    return relative.parts[0] != "board" and relative.as_posix() not in UNBUILT

FUNCTION = re.compile(r"^(?:static )?\w[\w ]*?(?: \*|\b)(\w+)\((.*)\)$")
# the C with the records as pointers (decompiler/open_ram.py): an address put into a pointer or taken from one,
# OBJECT(x) and ADDRESS(x), passes the value along as x does
CONVERSION = re.compile(r"\b(?:ADDRESS|[A-Z][A-Z_]*)\((\*?[a-z_]\w*)\)(?!->)")
CONVERTED = re.compile(r"^(\*?\w+ = |return )[A-Z][A-Z_]*\(([a-z_]\w*\(.*\))\);$")    # (and one of what a call gives)
# a result written back through its pointer from the function's variable for it, whole or the part the
# function writes: *p_x = x; *p_x = (*p_x & 0xFFFF0000u) | x; *p_x = (*p_x & 0xFFFF0000u) | (x & 0xFFFFu);
# the Z80's registers, which the sound program's C (src/sound/) names its values after until a line names them
Z80_REGISTER = r"(?:a|b|c|d|e|h|l|af|bc|de|hl|ix|iy|ixh|ixl|iyh|iyl)(?:_\d+)?"
# (the value as it is, or converted to a record's address or pointer: ADDRESS(object), OBJECT(place))
COPY_BACK = re.compile(r"^\t+\*p_(\w+) = (?:\w+|[A-Z][A-Z_]*\(\w+\)|\(\*p_\1 & 0x[0-9A-F]+u?\) \| (?:\w+|\(\w+ & 0x[0-9A-F]+u?\)));$")
# kind -> (what it is, pattern counted in the code lines; None: counted below)
KINDS = {
    "goto": ("goto statements", re.compile(r"\bgoto\b")),
    "control_variables": ("functions with bool control variables", None),
    "sub_functions": ("functions named after their address (sub_XXXXXX, func_XXXXXX; the sound program's sound_XXXX)", None),
    "unk_names": ("memory named after its address (unk_XXXXXX)", re.compile(r"(?<!->)(?<!\.)\bunk_[0-9A-F]{4,6}\b")),
    "rom_names": ("tables of the program ROM named after their address (rom_XXXXXX)",
                  re.compile(r"(?<!->)(?<!\.)\brom_[0-9A-F]{6}\b")),
    "unk_fields": ("fields of a structure named after their offset (->unk_XX)",
                   re.compile(r"(?:->|\.)unk_[0-9A-F]{2,4}\b")),
    "register_names": ("parameters and locals named after a register (r1, p_r4, r0_2; the Z80's a, hl)", None),
    "temp_names": ("values the decompiler works out once, named by a number (t1)", None),
    "stack_names": ("stack slots named after their offset (stack_4)", None),
    "flag_variables": ("locals that hold a flag of the CPU (zero, negative, overflow, carry, extend, half_carry)", None),
    "flag_helpers": ("flags worked out as the CPU sets them (m68k_carry_add16...)",
                     re.compile(r"\b(?:m68k|m68000|v60|z80|konami)_(?:carry|overflow)_(?:add|sub)\d+\(")),
    "lost_stack": ("code no path reaches that keeps a stack the C does not have (lost_stack)",
                   re.compile(r"\blost_stack\(")),
    "code_switches": ("switches on the address of the code a table holds, not on the index the table is read with "
                      "(jump_target)", re.compile(r"\bjump_target = ")),


    "context_registers": ("uses of the registers the C keeps as globals, still named after them (src/game.h: r20, "
                          "and leftover_y, what a routine leaves in Y for a later one)", None),
    "var_fields": ("object fields without a name (var_XX)", re.compile(r"\bvar_[0-9A-F]{2}\b")),
    "mem_access": ("memory reached through a computed address or the original's places (mem_read/mem_write, byte_at, "
                   "put_byte, memory_at; the profile's NOISE_ACCESS_CALLS)",
                   re.compile(r"\b(?:mem_(?:read|write)\d+|(?:byte|word)_at|put_(?:byte|word)|memory_at|memory_byte"
                              + "".join(f"|{name}" for name in ACCESS_CALLS) + r")\(")),
    "wide_access": ("several fields read or written at once (AS/AT, ACROSS16), a table read at another width (TABLE16)",
                    re.compile(r"\b(?:A[ST]|ACROSS|TABLE)\d+\(")),
    "copy_backs": ("results written back again before an early return (*p_x = x; return;)", None),
    "invalid_jump": ("jumps through a table with an index it does not have", re.compile(r"\binvalid_jump\(")),
    "unknown_code": ("calls to code the analysis does not know", re.compile(r"\bunknown_code\(")),
    "raw_rom_addresses": ("ROM addresses printed as numbers (build/decompile/unnamed_addresses.txt)", None),
    "uncommented": ("functions without a comment above them", None),
    "rom_reads": ("data read through an address (DATA8/16/32, data_at(), ROM8/16/32, rom(), SOUND_ROM8/16, "
                  "sound_data_at)",
                  re.compile(r"\b(?:DATA(?:8|16|32)S?|data_at|ROM(?:8|16|32)S?|SOUND_ROM(?:8|16)|rom|sound_data_at)\(")),
    "rom_table_reads": ("reads of a table the C names over an address (src/ram.h: rom(...); src/sound/sound.h: "
                        "sound_data_at(...))", None),
    "board_replaced": ("functions the board puts its own in place of (BOARD_ORIGINAL, runtime/replaced.txt)", None),
    "address_names": ("functions, data and tables named after their address by the tools, not by what they are "
                      "(animations_02D8A6, unreached_0046A2; the profile's ADDRESS_NAMES)", None),
    "made_up_names": ("names made up of an address or an offset that a comment of the C still gives, or that a structure "
                      "declares and no code reads", None),
    "ram_structures": ("structures reached by casting an address of the memory (OBJECT(x)->field, and the helpers of "
                       "ram.h that do: owner_of(object))", None),
    "ram_variables": ("variables and arrays the headers keep at a fixed address (RAM16(NAME_ADDRESS), or a field of "
                      "struct work_ram laid over the memory)", None),
    "ram_addresses": ("addresses of the memory used as values (NAME_ADDRESS, MEMORY_SPRITES, a number given to a "
                      "variable that holds a place)", None),
    "code_addresses": ("functions kept as their address (game.h's NAME_ADDRESS, call_code)", None),
    "table_addresses": ("tables and records of the program's data reached through an address (SPAWN(x), DATA_OF, "
                        "LIST_OF, a table's NAME_ADDRESS)", None),
    "page_links": ("places worked out within a page of the board's memory (IN_PAGE, LINKED, PAGE_ADD)", None),
    "place_steps": ("records and elements reached by the memory's order (AFTER, ELEMENT, ACROSS16, OBJECT_NUMBER(n))",
                    None),
    "ram_blocks": ("memory moved or filled through its address, or over a run of fields by their order (fill_bytes, "
                   "CLEAR_FIELDS)", None),
    "board_places": ("reads and writes of the screen and the cabinet by a place, by what is there (the profile's "
                     "BOARD_PLACES: put_tile, set_palette_colour...)", None),
    "pointer_conversions": ("pointers turned back into the address the original holds, or a record found by where one "
                            "is (ADDRESS(x), set_owner(object, x), data_place, DATA_AT)", None),
    "rom_functions": ("functions that use an address or a bank of the ROM", None),
    "tile_functions": ("functions that reach the tiles by a cell's number and not by column and row, or go round the "
                       "drawing layer (sprite words in the memory, a video chip's register)", None),
    "cpu_helpers": ("calls that do the work of a CPU instruction (konami_divx, bcd_add8)", None),
}
# the names made of an address: a name ending in the six hex digits of a place in the program, or those and _ADDRESS
# (the game's profile turns the kind on with ADDRESS_NAMES: the V60 games' C has none)
ADDRESS_NAME = re.compile(r"\b[a-z][a-z0-9_]*?_[0-9A-F]{6}(?:_ADDRESS)?\b")
if getattr(game_profile, "ADDRESS_NAMES", False):
    KINDS["address_names"] = (KINDS["address_names"][0], ADDRESS_NAME)
INFORMATION = {
    "functions": "functions",
    "lines": "lines of C",
    "casts": "casts",
    "offset_switches": "switches on a number doubled for its table's entries (switch ((int8_t)(state << 1))), not on "
                       "the number",
    "shift_chains": "shifts by a constant of what one the same way shifted ((x << 1) << 1)",
    "copies": "a variable of a function set to another of its variables, or to the address of a table, as it is (x = y;)",
    "partial_writes": "partial writes of a variable or a field ((x & ~0xFFFFu) | ..., (x & 0xFF00u) | ..., "
                      "LOW_BYTE(x) = ...)",
    "mixed_partial_writes": "of those, the ones that put a part of one value into another ((y & ~0xFFu) | x)",
    "block_operations": "stretches of memory copied or filled by the CPU's block instructions (copy_bytes, fill_bytes, "
                        "fill_words)",
    "board_registers": "reads and writes of a device of the board, through the bus (io_read8...)",
    "address_uses": "places of the program's data as numbers (NAME_ADDRESS), where the C could have a pointer",
    "addresses_taken": "places of the work RAM as numbers (ADDRESS(...)), for the state that keeps them or a check",
    "only_calls": "functions that only call another with their own arguments, as they come: a second name of the other",
    "clean_functions": "functions with nothing of the above in them (the partial writes too), per thousand",
    "clean_lines": "lines of code in the functions with nothing of the above, per thousand",
    "faithful_functions": "functions with nothing of the above but the faithful leftovers (the globals' registers, "
                          "fields at once, parts changed in place, the memory routines' addresses), per thousand",
    "faithful_lines": "lines of code in those functions with nothing but those, per thousand",
}
# the kinds that keep the game's state and data tied to the board, in the game's C
MODEL = ("ram_structures", "ram_variables", "ram_addresses", "code_addresses", "table_addresses", "page_links",
         "place_steps", "ram_blocks", "board_places", "pointer_conversions", "mem_access")
# the same of the sound program's C (src/sound), in its own memory
SOUND_KINDS = {
    "sound_bus": "the sound board's memory and chips reached through the Z80's bus (z80_read8, z80_write8)",
    "sound_structures": "structures of the sound RAM reached by casting its address (CHANNEL(x)->field)",
    "sound_variables": "variables and arrays sound.h keeps at a fixed address of the sound RAM (SOUND_RAM8(NAME_ADDRESS))",
    "sound_ram_addresses": "addresses of the sound RAM used as values (NAME_ADDRESS, CHANNEL_ADDRESS(n), 0xF001u)",
    "sound_table_addresses": "tables and records of the sound program's ROM reached through their address (SAMPLE(x))",
    "sound_page_links": "places worked out within a page of the sound RAM (IN_PAGE)",
    "sound_pointer_conversions": "pointers turned back into the address the original holds, or made from one",
    "sound_places": "pointers of the sound program made of a number: a cast to one, a call that gives the one of a number, "
                    "a table's bytes by their pointer (NAME_data), an address beside a table's name (tables.c)",
    "sound_layouts": "structures of the sound program as the original's bytes are (#pragma pack, fields in an order for each "
                     "computer, a size it has to have)",
    "sound_time": "calls that keep the Z80's time in the sound program's C (z80_block, z80_cycles)",
}
if DATA_COMMENTS:
    KINDS["uncommented_data"] = ("structures, members and tables of the headers without a comment (one that only says "
                                 "where they are is none)", None)
if SOUND_MODEL:
    KINDS.update({kind: (what, None) for kind, what in SOUND_KINDS.items()})
OFFSET_SWITCH = re.compile(r"\bswitch \(\(int(?:8|16)_t\).*<< \d+u?\)*$")
ONLY_CALL = re.compile(r"\t(?:return )?\w+\((.*)\);")
SHIFT_CHAIN = re.compile(r"(<<|>>) \d+u?\) \1 \d")


def shift_chain(line):
    """Whether a line shifts what one the same way shifted: not where the first one is negated, -(x >> 8) >> 1, which is
    another value."""
    for found in SHIFT_CHAIN.finditer(line):
        depth = 0
        for at in range(line.index(")", found.start()), -1, -1):    # (back to the parenthesis it closes)
            depth += 1 if line[at] == ")" else -1 if line[at] == "(" else 0
            if depth == 0:
                break
        if depth != 0 or line[at - 1:at] not in ("-", "~", "!"):
            return True
    return False
# the kinds the original's own doing leaves in the C (see the module's notes), with the registers kept as globals
FAITHFUL = ("wide_access",)
COPY = re.compile(r"^\t+(\w+) = (\w+);$")
# whether the parameters and locals named after a register or a flag that only pass a value along (declared, copied
# from or to their pointer, given to calls, set by calls, handed back, kept in part while the code sets the other
# byte) are counted apart from the ones the code uses: the profile's NOISE_PASSED_VALUES (the Konami CPU's handlers,
# reached through step tables with no length, hand D, U, X and the carry on to each other: what the register held
# between routines, which the C cannot drop)
PASSED_VALUES = getattr(game_profile, "NOISE_PASSED_VALUES", False)
if PASSED_VALUES:
    KINDS["passed_registers"] = ("of those named after a register, the ones that only pass a value along (faithful)",
                                 None)
    KINDS["passed_flags"] = ("of the flags' variables, the ones that only pass a flag along (faithful)", None)
    FAITHFUL = FAITHFUL + ("passed_registers", "passed_flags")
FLAG_NAME = r"(?:zero|negative|overflow|carry|extend|half_carry)(?:_\d+)?"
# a stack slot named after its offset: stack_4; with the profile's NOISE_PLAIN_STACK_SLOTS also the plain stack the
# emitter gives a function's first one when the name is free (decompiler/emit.py renumbered), which is just as unnamed
STACK_SLOT = r"\bstack(?:_[0-9A-F]+)? = " if getattr(game_profile, "NOISE_PLAIN_STACK_SLOTS", False) \
    else r"\bstack_[0-9A-F]+ = "


def only_passed(name, body):
    """True if the code ('body', the function's lines) only passes the value of variable 'name' along: declared,
    copied from or to its pointer, given to calls (as itself or &name), set by a call, handed back, or kept in part
    while the code sets its other byte ((name & 0xFFu) | ...)."""
    plain = name[2:] if name.startswith("p_") else name
    word = re.compile(rf"(?<![\w.>])\*?&?{re.escape(name)}\b(?!\()")
    argument = re.compile(rf"\w\((?:[^;]*?(?:\(|, ))?&?{re.escape(name)}(?:,|\))")
    operated = re.compile(rf"[-+*/&|^<>=!]\s*{re.escape(name)}\b|\b{re.escape(name)}\s*[-+*/|^<>!]"
                          rf"|\({re.escape(name)}\)->|\b{re.escape(name)}->|\[{re.escape(name)}\]?")
    kept = re.compile(rf"\(\(?(?:uint\d+_t\))?{re.escape(name)} & 0xFFu?\) \| ")
    for line in body:
        text = CONVERTED.sub(r"\1\2;", CONVERSION.sub(r"\1", line.strip()))
        if re.match(r"(?:const )?(?:uint\d+_t|int\d+_t|bool|struct \w+) \*?\w", text) or not word.search(text):
            continue
        if re.fullmatch(rf"{plain} = (?:\(uint\d+_t\))?\*p_{plain};|\*?\w+ = {re.escape(name)};|return {re.escape(name)};"
                        rf"|{re.escape(name)} = (?:\(uint\d+_t\))?\*?[a-z_]\w*(?:\(.*\))?;", text):
            continue    # (a copy to or from another variable or pointer, handed back, set by a call)
        if name.startswith("p_") and re.fullmatch(rf"\*{re.escape(name)} = [^;]*;|\w+ = [^;]*\*{re.escape(name)}\b[^;]*;",
                                                  text) and text.count(name) == 1:
            continue    # (what a pointer to a result is: what the function hands back through it, named apart)
        rest = kept.sub("", text)
        if argument.search(rest) and not operated.search(rest.replace(f"&{name}", "")):
            continue
        if rest != text and not word.search(rest):
            continue
        return False
    return True


def count(paths, hits=None):
    """The counts of KINDS and INFORMATION in 'paths' (what count() sees of them; the rest is counted apart).
    'hits', a list: where each is, [kind, path, line from 0, function, what]."""
    counts = {kind: 0 for kind in list(KINDS) + list(INFORMATION)}
    name, index, path = "", 0, None

    def note(kind, number=1, what=None):
        counts[kind] += number
        if hits is not None and number > 0:
            hits.extend([kind, path, index, name, what] for _ in range(number))

    for path in paths:
        lines = path.read_text(encoding="ascii", errors="replace").splitlines()
        counts["lines"] += len(lines)
        in_function = False
        switch_counted = True
        z80 = "sound" in path.parts    # (the sound program's C: its registers have names of their own)
        for index, line in enumerate(lines):
            if line.startswith(("/*", "   ", " *")):
                continue    # (comments)
            found = FUNCTION.match(line)
            if found and index + 1 < len(lines) and lines[index + 1] == "{":
                in_function = True
                name = found.group(1)
                first_hit = len(hits) if hits is not None else 0
                counts["functions"] += 1
                if not lines[index - 1].endswith("*/"):
                    note("uncommented")
                if re.fullmatch(r"(?:sub|func)_[0-9A-F]{6}|sound_[0-9A-F]{4}", found.group(1)):
                    note("sub_functions")
                if found.group(1) == "BOARD_ORIGINAL":
                    note("board_replaced")
                named = re.findall(rf"(?<!\w)((?:p_)?{CPU_REGISTER}(?:_\d+)?)(?=[,)]|$)", found.group(2))
                for register in named:
                    note("register_names", what=register)
                # (the function's names after a register or a flag and its lines, for PASSED_VALUES at its end)
                current = {"register_names": list(named), "flag_variables": [], "body": [],
                           "arguments": [name for name in re.findall(r"(\w+)\)?(?=,|$)", found.group(2)) if name != "void"],
                           "variables": set(re.findall(r"(\w+)(?=,|\)*$)", found.group(2)))}
                if z80:
                    for register in re.findall(rf"(?<!\w)(?:p_)?{Z80_REGISTER}(?=[,)]|$)", found.group(2)):
                        note("register_names", what=register)
                continue
            if not in_function:
                continue
            if line == "}":
                called = ONLY_CALL.fullmatch(current["body"][1]) if len(current["body"]) == 2 else None
                note("only_calls", bool(called is not None and called[1] == ", ".join(current["arguments"])),
                     called.group(0).strip() if called is not None else None)
                in_function = False    # (what follows a function's end, a table of data, is no code of it)
                if PASSED_VALUES and not z80:
                    for kind, passed in (("register_names", "passed_registers"), ("flag_variables", "passed_flags")):
                        for variable in current[kind]:
                            if only_passed(variable, current["body"]):
                                counts[kind] -= 1
                                counts[passed] += 1
                                for hit in (hits or [])[first_hit:]:    # (its place goes to the other kind)
                                    if hit[0] == kind and hit[4] == variable:
                                        hit[0] = passed
                                        break
                continue
            current["body"].append(line)
            if re.match(r"^\t(?:uint\d+_t|int\d+_t|struct \w+) \*?\w+ = ", line):
                current["variables"] |= set(re.findall(r"(\w+) = ", line))
            copied = COPY.match(line)
            if copied and copied[1] in current["variables"] \
                    and (copied[2] in current["variables"] or copied[2].endswith("_ADDRESS")):
                note("copies")
            for kind, (_, pattern) in KINDS.items():
                if pattern is not None and not (kind == "code_switches" and CODE_CASE is not None):
                    for found in pattern.finditer(line):
                        note(kind, what=found.group(0))
            if CODE_CASE is not None:
                if line.lstrip().startswith("switch ("):
                    switch_counted = False
                elif CODE_CASE.search(line) and not switch_counted:
                    note("code_switches")    # (a switch, by its first case)
                    switch_counted = True
            if re.match(r"^\t(?:uint\d+_t|int\d+_t|struct \w+) \*?\w+ = ", line):
                declared = re.findall(rf"\b({CPU_REGISTER}(?:_\d+)?) = ", line)
                for register in declared:
                    note("register_names", what=register)
                flags = re.findall(rf"\b({FLAG_NAME}) = ", line)
                for flag in flags:
                    note("flag_variables", what=flag)
                current["register_names"] += declared
                current["flag_variables"] += flags
                if z80:
                    note("register_names", len(re.findall(rf"\b{Z80_REGISTER} = ", line)))
                note("temp_names", len(re.findall(r"\bt\d+ = ", line)))
                note("stack_names", len(re.findall(STACK_SLOT, line)))
            if CONTROL and line.startswith(CONTROL):
                note("control_variables")
            if COPY_BACK.match(line) and not COPY_BACK.match(lines[index - 1]):
                # a run of results written back: counted when a return follows it (a way out before the
                # end, which writes them again), not at the end of the function, where they are written once
                end = index
                while end < len(lines) and COPY_BACK.match(lines[end]):
                    end += 1
                if end < len(lines) and lines[end].strip().startswith("return"):
                    note("copy_backs", end - index)
            note("casts", len(re.findall(r"\((?:u?int\d+_t)\)", line)))
            note("offset_switches", bool(OFFSET_SWITCH.search(line)))
            note("shift_chains", shift_chain(line))
            note("partial_writes", len(PARTIAL_WRITE.findall(line)) + len(BYTE_WRITE.findall(line)))
            if PARTIAL_WRITE.search(line) and not in_place(line):
                note("mixed_partial_writes")
            if not z80:
                for found in BOARD_PLACE.finditer(line):
                    note("board_places", what=found.group(0))
            note("block_operations", len(BLOCK_OPERATION.findall(line)))
            note("board_registers", len(re.findall(r"\bio_(?:read|write)\d+\(", line)))
            note("address_uses", len(re.findall(r"\w_ADDRESS\b", line)))
            note("addresses_taken", len(re.findall(r"\bADDRESS\(", line)))
    return counts


BOARD_PLACE = re.compile(r"\b(?:" + "|".join(sorted(name for names in getattr(game_profile, "BOARD_PLACES", {}).values()
                                                     for name in names.values() if name not in COORDINATE_CALLS)
                                             or ["(?!)"]) + r")\(")
BLOCK_OPERATION = re.compile(r"\b(?:copy_bytes|fill_bytes|fill_words)\(")
# (a byte of 16 bits kept: the low one or the high one)
PARTIAL_WRITE = re.compile(r"& (?:~0xF+u?|0xFF00u?|0xFFu?)\) \|(?!\|)")
# one byte of a variable written by its name, always in place
BYTE_WRITE = re.compile(r"\b(?:HIGH|LOW)_BYTE\(")
# one partial write: the value whose other parts it keeps, (VALUE & ~0xFFu) |
PARTIAL_OCCURRENCE = re.compile(r"\(((?:[^()]|\([^()]*\))+?) & (?:~0xF+u?|0xFF00u?|0xFFu?)\) \|(?!\|)")


def in_place(line):
    """True if every partial write on 'line' changes a part of a value and keeps the rest of that same
    value: the variable it assigns ("x = (x & ~0xFFu) | ..."), or a part worked out from the value itself
    ("(p & ~0xFFFFu) | (uint16_t)(p + d)")."""
    target = re.match(r"^\s*(\*?[\w>().\-\[\]]+?) = ", line)
    found = False
    for match in PARTIAL_OCCURRENCE.finditer(line):
        found = True
        kept = match.group(1).strip()
        while kept.startswith("(") and kept.endswith(")") and kept[1:-1].count("(") == kept[1:-1].count(")"):
            kept = kept[1:-1]
        rest = line[match.end():]
        if target and kept == target.group(1):
            continue
        if re.match(r"\s*\(uint\d+_t\)\(\(?" + re.escape(kept) + r"\b", rest):
            continue
        return False
    return found


def clean_measure(paths, extra, registers=None, faithful=False):
    """(functions with no leftover, functions, lines of code with none, lines of code in functions): a
    leftover is any kind of KINDS on the line, a table over an address ('extra'), a register the C keeps
    as a global ('registers'), a partial write, a bool control variable, a result written back before an
    early return; a parameter named after a register leaves its function unclean. With 'faithful', the
    FAITHFUL kinds, the registers kept as globals, the partial writes in place and the memory routines'
    memory reached by address (MEMORY_ROUTINES) are no leftovers."""
    patterns = [CODE_CASE if kind == "code_switches" and CODE_CASE is not None else pattern
                for kind, (_, pattern) in KINDS.items()
                if pattern is not None and not (faithful and kind in FAITHFUL)] + list(extra) \
        + ([registers] if registers is not None and not faithful else [])
    by_address = KINDS["mem_access"][1]
    routine_patterns = [pattern for pattern in patterns if pattern is not by_address]
    clean_functions = functions = clean_lines = lines = 0
    for path in paths:
        text = path.read_text(encoding="ascii", errors="replace").splitlines()
        z80 = "sound" in path.parts
        inside, dirty, checked = False, False, patterns
        for index, line in enumerate(text):
            if line.startswith(("/*", "   ", " *")):
                continue
            found = FUNCTION.match(line)
            if found and index + 1 < len(text) and text[index + 1] == "{":
                inside = True
                checked = routine_patterns if faithful and found.group(1) in MEMORY_ROUTINES else patterns
                dirty = bool(re.findall(rf"(?<!\w)(?:p_)?{CPU_REGISTER}(?:_\d+)?(?=[,)]|$)", found.group(2))) or \
                    (z80 and bool(re.findall(rf"(?<!\w)(?:p_)?{Z80_REGISTER}(?=[,)]|$)", found.group(2))))
                continue
            if not inside:
                continue
            if line == "}":
                functions += 1
                clean_functions += not dirty
                inside = False
                continue
            if line.strip() in ("", "{", "}"):
                continue
            lines += 1
            leftover = any(pattern.search(line) for pattern in checked) or CONTROL and line.startswith(CONTROL) \
                or bool(PARTIAL_WRITE.search(line)) and not (faithful and in_place(line)) \
                or bool(BYTE_WRITE.search(line)) and not faithful
            if not leftover and COPY_BACK.match(line):
                end = index
                while end < len(text) and COPY_BACK.match(text[end]):
                    end += 1
                leftover = end < len(text) and text[end].strip().startswith("return")
            if leftover:
                dirty = True
            else:
                clean_lines += 1
    return clean_functions, functions, clean_lines, lines


# ---- the board's memory model: the reference's kinds, as this C writes them

# what a helper of the headers (a macro or an inline function) or a line of the C does with the memory
DIRECT = {
    "ram_structures": re.compile(r"\*\s*\)\s*(?:ram|ram_at|memory_at)\s*\("),
    "table_addresses": re.compile(r"\b(?:data_record|data_list|data_record_of|data_list_of|data_record_beside|DATA_OF|"
                                  r"LIST_OF|DATA_LIST|DATA_BESIDE" + "".join(f"|{name}" for name in TABLE_CALLS)
                                  + r")\b\s*\("),
    "pointer_conversions": re.compile(r"\b(?:ADDRESS|memory_place|data_place|data_record_at|DATA_AT|address_of|pointer_to|"
                                      + "".join(f"{name}|" for name in CONVERSION_CALLS)
                                      + r"rom_pointer|record_at)\s*\(|\(uintptr_t\)"),
    "place_steps": re.compile(r"\b(?:AFTER|ELEMENT|ACROSS16)\s*\("),
    "page_links": re.compile(r"\b(?:IN_PAGE|LINKED|PAGE_ADD)\s*\("),
    "sound_structures": re.compile(r"\*\s*\)\s*sound_ram_at\b\s*\("),
    "sound_table_addresses": re.compile(r"\*\s*\)\s*sound_data_at\b\s*\("),
}


def stripped(text):
    """'text' without its comments, its lines where they were."""
    return re.sub(r"/\*.*?\*/", lambda found: "\n" * found.group(0).count("\n"), text, flags=re.S)


def read(path):
    return path.read_text(encoding="ascii", errors="replace")


IDENTIFIER = re.compile(r"\b[A-Za-z_]\w*")
CALLED = re.compile(r"\b([A-Za-z_]\w*)\s*\(")
def named(line, names):
    """The names of the set 'names' on 'line', each as many times as it is there."""
    return [word for word in IDENTIFIER.findall(line) if word in names] if names else []


def words(names):
    return re.compile(r"\b(?:" + "|".join(sorted(names)) + r")\b") if names else None


def calls(names):
    return re.compile(r"\b(" + "|".join(sorted(names)) + r")\s*\(") if names else None


def functions_of(lines):
    """(name, parameters, the header's line from 0, [(line from 0, line)] of the body) of each function."""
    index = 0
    while index < len(lines):
        found = FUNCTION.match(lines[index])
        if found and index + 1 < len(lines) and lines[index + 1] == "{":
            end = index + 2
            while end < len(lines) and lines[end] != "}":
                end += 1
            yield found.group(1), found.group(2), index, [(at, lines[at]) for at in range(index + 2, end)]
            index = end
        index += 1


# a helper that reaches the original's places by one of ACCESS_CALLS counts at each of its calls (the calls of those
# themselves are count()'s, by mem_access's pattern)
if ACCESS_CALLS:
    DIRECT["mem_access"] = re.compile(r"\b(?:" + "|".join(ACCESS_CALLS) + r")\s*\(")


def helpers(headers):
    """{name: the kinds of DIRECT its body has, its own or through another helper} of the macros with parameters and
    inline functions of 'headers' (their texts)."""
    bodies = {}
    for text in headers:
        joined = stripped(text).replace("\\\n", " ")
        bodies.update(re.findall(r"^#define (\w+)\([^)\n]*\)[ \t]+(.*)$", joined, re.M))
        bodies.update(re.findall(r"^static inline [^\n(]*?\b(\w+)\([^\n]*\)\n\{\n(.*?)\n\}", joined, re.M | re.S))
    found = {name: {kind for kind, pattern in DIRECT.items() if pattern.search(body)} for name, body in bodies.items()}
    changed = True
    while changed:
        changed = False
        for name, body in bodies.items():
            for other in re.findall(r"\b(\w+)\s*\(", body):
                if other != name and other in found and not found[other] <= found[name]:
                    found[name] |= found[other]
                    changed = True
    return {name: kinds for name, kinds in found.items() if kinds}


def address_names(text, inside):
    """(the NAME_ADDRESS names, with or without a parameter, whose value is inside(), the others) of a header."""
    ours, others = set(), set()
    for name, value in re.findall(r"^#define (\w+_ADDRESS)(?:\(\w+\))?[ \t]+\(?0x([0-9A-F]+)u?", text, re.M):
        (ours if inside(int(value, 16)) else others).add(name)
    return ours, others


def state_header(source):
    """The header of the game's state: state.h where the C is a game of its own (decompiler/complete.py), ram.h before that"""
    return source / ("state.h" if (source / "state.h").exists() else "ram.h")


def work_ram_fields(header):
    """[(line from 0, name)] of the variables of struct work_ram (one byte order's), where ram.h lays it over the
    memory; none where 'ram' is no place of the memory's."""
    if not re.search(r"^#define ram \(\*\(struct work_ram \*\)(?:memory_at|ram)\b", header, re.M):
        return []
    lines = header.split("\n")
    start = next(at for at, line in enumerate(lines) if line == "struct work_ram" and lines[at + 1] == "{")
    fields, skipped = [], []    # (skipped: the #if's that are open, True inside the other byte order's half)
    for at in range(start + 2, len(lines)):
        line = lines[at]
        if line == "};":
            break
        if line.startswith("#if"):
            skipped.append(False)
        elif line.startswith("#else"):
            skipped[-1] = True
        elif line.startswith("#endif"):
            skipped.pop()
        elif not any(skipped):
            found = re.match(r"^\s+(?:const )?(?:struct \w+|u?int\d+_t|bool)\s+\*?(\w+)(?:\[[^]]*\])*;", line)
            if found and not found.group(1).startswith("pad_"):
                fields.append((at, found.group(1)))
    return fields


def fixed_variables(header, macro, function):
    """[(line from 0, name)] of the variables and arrays 'header' keeps at their address: NAME RAM16(NAME_ADDRESS)
    (macro: RAM, SOUND_RAM), a structure cast over function(NAME_ADDRESS)."""
    return [(header.count("\n", 0, found.start()), found.group(1)) for found in re.finditer(
        rf"^#define (\w+)(?:\(\w+\))? (?:{macro}(?:8|16|32)S?|\(\((?:const )?(?:struct )?\w+ \*\){function})"
        rf"\(\1_ADDRESS\b", header, re.M)]


def sprite_writes(parameters, body):
    """{line from 0} where a function writes through a pointer to a structure of the sprites' memory."""
    if not SPRITE_STRUCTS:
        return set()
    declared = re.compile(r"struct (?:" + "|".join(SPRITE_STRUCTS) + r") \*\s*(\w+)")
    pointers = set(declared.findall(parameters))
    for _, line in body:
        pointers |= set(declared.findall(line))
    if not pointers:
        return set()
    named = "|".join(sorted(pointers))
    stored = re.compile(rf"(?:\b(?:{named})(?:->|\[[^]]*\]\.)|\bAFTER\(\s*(?:{named})\b[^()]*\)->)[\w.]+(?:\[[^]]*\])?"
                        rf"\s*(?:[-+&|^]?=(?!=)|\+\+|--)|\*(?:{named})\s*(?:\+\+|--)?\s*=(?!=)")
    def picture(match):
        field = re.search(r"(?:->|\]\.)(\w+)", match.group(0))
        return field is None or field.group(1) not in SPRITE_OWN_FIELDS

    # (a pointer that is declared and given a place is no write through it)
    return {at for at, line in body if any(picture(match) for match in stored.finditer(declared.sub("", line)))}


def memory_model(source, sources, table_use):
    """[kind, path, line from 0, function, what] of the model's kinds, rom_functions, tile_functions and cpu_helpers
    in the game's C under 'source' ('sources': its .c files; 'table_use': the pattern of the tables named over an
    address)."""
    hits = []
    ram_h, game_h = state_header(source), source / "game.h"
    if not ram_h.exists():
        return hits
    header = read(ram_h)
    code_header = read(game_h) if game_h.exists() else ""

    def inside(value):
        return any(first <= value < end for first, end in RAM_PLACES)

    for at, name in fixed_variables(header, "RAM", "ram") + work_ram_fields(header):
        hits.append(["ram_variables", ram_h, at, "", name])
    helper_kinds = helpers([header, code_header])
    ram_names, table_names = address_names(header, inside)
    code_names = set(re.findall(r"^#define (\w+_ADDRESS)\b", code_header, re.M))
    ram_names |= set(PLACE_NAMES)
    used = {"ram_addresses": ram_names - code_names, "table_addresses": table_names - code_names,
            "code_addresses": code_names | {"call_code"}}
    casts = {name for name, kinds in helper_kinds.items() if kinds & {"ram_structures", "table_addresses"}}
    casts |= {"byte_at", "word_at", "put_byte", "put_word", "memory_at", "ram_at"}
    blocks = calls(BLOCK_CALLS)
    number = r"0x([0-9A-F]+)u?\b"
    # a number that is an address: handed to what reaches memory by it, or given to (compared with) a variable the
    # profile says holds a place
    handed = re.compile(r"\b([A-Za-z_]\w*)\(\s*" + number)
    held = re.compile(rf"\b(?:{ADDRESS_VARIABLES})(?:_\d+)?\)?\s*(?:[-+]?=|==|!=|<=|>=|<|>|[-+])\s*\(?{number}"
                      rf"|\b{number}\s*(?:==|!=|<=|>=|<|>)\s*(?:\(u?int\d+_t\))?(?:{ADDRESS_VARIABLES})(?:_\d+)?\b") \
        if ADDRESS_VARIABLES else None
    cpu = re.compile(rf"\b(?:{CPU_HELPERS})\(") if CPU_HELPERS else None
    tile_call, cell_name = calls(TILE_CALLS), words(CELL_NAMES)
    video = re.compile(rf"\bio_write\d+\(\s*(?:{VIDEO_PORTS})\b") if VIDEO_PORTS else None
    bank = words(BANK_NAMES)
    row_step = re.compile(ROW_STEP) if ROW_STEP else None
    # (a switch on a variable that holds a place: its cases are places)
    selector = re.compile(rf"(?<![>.])\b(?:{ADDRESS_VARIABLES})(?:_\d+)?\b(?!->|\.)") if ADDRESS_VARIABLES else None
    reads = KINDS["rom_reads"][1]
    for path in sources:
        relative = path.relative_to(source)
        if "sound" in relative.parts or relative.as_posix() in LOADER_FILES:    # (sources: the built ones)
            continue
        for name, parameters, first, body in functions_of(stripped(read(path)).split("\n")):
            rom, tiles = {}, {}    # (reason: the first line that has it)
            sprites = sprite_writes(parameters, body)
            switched = False
            for at, line in body:
                found = []
                if selector and "switch (" in line:
                    switched = bool(selector.search(line.split("switch (", 1)[1]))
                if switched:
                    found += [("ram_addresses", "0x" + value) for value in re.findall(r"\bcase 0x([0-9A-F]+)u?:", line)
                              if inside(int(value, 16))]
                for called in CALLED.findall(line):
                    found += [(kind, called) for kind in sorted(helper_kinds.get(called, ()))
                              if not (kind == "mem_access" and called in ACCESS_CALLS)]
                for kind, pattern in DIRECT.items():
                    if kind == "mem_access":
                        continue
                    found += [(kind, what) for match in pattern.finditer(line)
                              for what in [match.group(0).rstrip("( ")] if kind not in helper_kinds.get(what, ())]
                for kind, names in used.items():
                    found += [(kind, word) for word in named(line, names)]
                if blocks:
                    found += [("ram_blocks", called) for called in blocks.findall(line)]
                if "0x" in line:
                    spans = set()
                    for match in handed.finditer(line):
                        called = match.group(1)
                        if (called in casts or re.match(r"(?:mem|io)_(?:read|write)\d+$", called)) \
                                and inside(int(match.group(2), 16)):
                            spans.add(match.span(2))
                            found.append(("ram_addresses", "0x" + match.group(2)))
                    for match in held.finditer(line) if held else ():
                        group = 1 if match.group(1) is not None else 2
                        if inside(int(match.group(group), 16)) and match.span(group) not in spans:
                            spans.add(match.span(group))
                            found.append(("ram_addresses", "0x" + match.group(group)))
                if cpu:
                    found += [("cpu_helpers", match.group(0)[:-1]) for match in cpu.finditer(line)]
                hits += [[kind, path, at, name, what] for kind, what in found if not kind.startswith("sound_")]
                for kind, what in found:
                    if kind in ("table_addresses", "code_addresses") or what.startswith("data_place"):
                        rom.setdefault(what, at)
                for pattern in (reads, table_use, bank):
                    if pattern is not None:
                        for match in pattern.finditer(line):
                            rom.setdefault(match.group(0).rstrip("( "), at)
                for pattern, reason in ((tile_call, "a cell's number: {}"), (cell_name, "a cell's number: {}"),
                                        (row_step, "a cell's number: {}"), (video, "a video register: {}")):
                    if pattern is not None:
                        for match in pattern.finditer(line):
                            tiles.setdefault(reason.format(match.group(0).rstrip("( ")), at)
                if at in sprites:
                    tiles.setdefault("sprite words written in the memory", at)
            for kind, reasons in (("rom_functions", rom), ("tile_functions", tiles)):
                if reasons:
                    hits.append([kind, path, first, name, ", ".join(sorted(reasons))])
    return hits


def sound_model(source):
    """[kind, path, line from 0, function, what] of SOUND_KINDS in the sound program's C (src/sound)."""
    hits = []
    header_path = source / "sound" / "sound.h"
    if not header_path.exists():
        return hits
    header = read(header_path)
    first, end = SOUND_RAM_AREA

    def inside(value):
        return first <= value < end

    for at, name in fixed_variables(header, "SOUND_RAM", "sound_ram_at"):
        hits.append(["sound_variables", header_path, at, "", name])
    helper_kinds = {name: {kind for kind in kinds if kind.startswith("sound_") or kind == "page_links"}
                    for name, kinds in helpers([header]).items()}
    helper_kinds = {name: kinds for name, kinds in helper_kinds.items() if kinds}
    ram_names, others = address_names(header, inside)
    table_names = {name for name in others if name[0].islower()}    # (the ports' names are capitals: FM_ADDRESS)
    # (a register of the board's that sound.h has: what nothing builds has its own)
    ports = {name for name, value in re.findall(r"^#define ([A-Z]\w+) 0x([0-9A-F]{4})u$", header, re.M)
             if any(start <= int(value, 16) < stop for start, stop, _ in getattr(game_profile, "SOUND_HARDWARE", ()))}
    used = {"sound_ram_addresses": ram_names, "sound_table_addresses": table_names, "sound_bus": ports}
    patterns = {"sound_bus": re.compile(r"\b(?:z80_(?:read|write)(?:8|16)" + "".join(f"|{n}" for n in SOUND_BUS_CALLS)
                                        + r")\("),
                "sound_table_addresses": re.compile(r"\bSOUND_ROM(?:8|16)\s*\("),
                "sound_page_links": DIRECT["page_links"],
                "sound_pointer_conversions": DIRECT["pointer_conversions"],
                "sound_structures": DIRECT["sound_structures"],
                "sound_time": re.compile(r"\bz80_(?:block|cycles)\(")}
    # what a pointer may be made of a number by: a cast (the types of functions too) and what the runtime declares for it
    kinds = "|".join([r"(?:const\s+)?(?:struct\s+)?\w+\s*\*+", *re.findall(r"^typedef [^\n(]*\(\*(\w+)\)", header, re.M)])
    given = [name for path in sorted((source.parent / "runtime/include/sound").glob("*.h"))
             for name in re.findall(r"^(?:const )?(?:struct )?\w+ \*+(\w+)\((?!void)[^)*]*\);", read(path), re.M)]
    patterns["sound_places"] = re.compile(rf"\(\s*(?:{kinds})\s*\)(?=\s*[\w(&])|\b\w+_data\b"
                                          + (r"|\b(?:" + "|".join(given) + r")\(" if given else ""))
    for at, line in enumerate(stripped(header).split("\n")):
        found = re.search(r"#pragma pack\(push|\bGAME_BIG_ENDIAN\b|_Static_assert\(sizeof", line)
        if found:
            hits.append(["sound_layouts", header_path, at, "", found.group(0)])
    tables = source / "sound" / "tables.c"
    for at, line in enumerate(stripped(read(tables)).split("\n") if tables.exists() else ()):
        found = re.match(r'\t\{ "(\w+)",.*\b0x[0-9A-Fa-f]{3,}u?\b', line)
        if found:
            hits.append(["sound_places", tables, at, "", found.group(1)])
    # (a number is an address where it is handed to what reaches the memory: another is a value, 0xF000u | release)
    handed = re.compile(r"\b(?:" + "|".join([r"z80_(?:read|write)(?:8|16)", "move_block", "sound_ram_at"]
                                            + sorted(name for name, kinds in helper_kinds.items()
                                                     if "sound_structures" in kinds)) + r")\(([^;()]*)")
    for path in sorted(path for path in (source / "sound").glob("*.c") if built(path, source)):
        for name, _, _, body in functions_of(stripped(read(path)).split("\n")):
            for at, line in body:
                found = []
                for called in CALLED.findall(line):
                    found += [("sound_page_links" if kind == "page_links" else kind, called)
                              for kind in sorted(helper_kinds.get(called, ()))]
                for kind, pattern in patterns.items():
                    found += [(kind, match.group(0).rstrip("( ")) for match in pattern.finditer(line)]
                for kind, names in used.items():
                    found += [(kind, word) for word in named(line, names)]
                found += [("sound_ram_addresses", "0x" + value) for arguments in handed.findall(line)
                          for value in re.findall(r"\b0x([0-9A-F]{4})u?\b", arguments) if inside(int(value, 16))]
                hits += [[kind, path, at, name, what] for kind, what in found]
    return hits


def made_up_names(source):
    """[made_up_names, path, line, "", name]: names made of an address or an offset in the C's comments, and fields so
    named that a header declares and no code reads."""
    hits, code_words = [], set()
    made_up = re.compile(r"\b(?:unk|rom|sub|func|var|field)_[0-9A-F]{2,6}\b")
    for path in sorted(source.rglob("*.[ch]")):
        if not built(path, source):
            continue
        text = read(path)
        for comment in re.finditer(r"/\*.*?\*/", text, re.S):
            hits += [["made_up_names", path, text.count("\n", 0, comment.start() + found.start()), "", found.group(0)]
                     for found in made_up.finditer(comment.group(0))]
        if path.suffix == ".c":
            code_words.update(re.findall(r"\w+", stripped(text)))
    for header in (state_header(source), source / "sound" / "sound.h"):
        if header.exists():
            text = read(header)
            hits += [["made_up_names", header, text.count("\n", 0, found.start(1)), "", found.group(1)]
                     for found in re.finditer(r"^\s+\w+ (unk_[0-9A-F]{2,4})(?:\[[^]]*\])?;", text, re.M)
                     if found.group(1) not in code_words]
    return hits


# ---- the headers' data without a comment (the reference's data_comments.scan, with one difference: a comment that
# only says where the datum is, /* 1840 */, /* 05FD5C: bank 2F */, is none)

PLACE_COMMENT = re.compile(r"/\*\s*[0-9A-F]{4,6}(?::\s[^*]*)?\s*\*/")
OPENS = re.compile(r"(?:extern )?(struct|union)(?: (\w+))?$")


def one_byte_order(text):
    """'text' with the #else halves of its GAME_BIG_ENDIAN conditionals blanked."""
    lines, open_ifs = text.split("\n"), []
    for at, line in enumerate(lines):
        if line.startswith("#if"):
            open_ifs.append(["GAME_BIG_ENDIAN" in line, False])    # (#if GAME_BIG_ENDIAN, #if !GAME_BIG_ENDIAN)
        elif line.startswith("#else") and open_ifs and open_ifs[-1][0]:
            open_ifs[-1][1] = True
            lines[at] = ""
        elif line.startswith("#endif") and open_ifs:
            open_ifs.pop()
        elif any(skipping for _, skipping in open_ifs):
            lines[at] = ""
    return "\n".join(lines)


def declared_data(text):
    """[(kind, path, line from 0)] of the structures, members and variables a header declares."""
    lines = text.split("\n")
    data, stack, comment, macro = [], [], False, False
    for number, line in enumerate(lines):
        if comment:
            comment = "*/" not in line
            continue
        code = re.sub(r"/\*.*?(?:\*/|$)", "", line).strip()
        comment = "/*" in re.sub(r"/\*.*?\*/", "", line)
        if macro or code.startswith("#"):
            macro = line.endswith("\\")
            continue
        if code.endswith("{"):
            opened, at = code[:-1].strip(), number
            if not opened:
                at = number - 1
                opened = re.sub(r"/\*.*?\*/", "", lines[at]).strip()
            record = OPENS.match(opened)
            stack.append((at, record is not None, record.group(2) if record else None, []))
            continue
        if code.startswith("}"):
            at, record, name, found = stack.pop()
            if not record:
                continue
            declared = re.search(r"(\w+)(?:\[[^]]*\])*;$", code) if code != "};" else None
            if not stack:
                if name is not None:
                    data.append(("struct", name, at))
                    data += [(kind, f"{name}.{path}", line_) for kind, path, line_ in found]
            elif declared is None:    # (without a name: its members are the outer one's)
                stack[-1][3].extend(found)
            else:
                stack[-1][3].append(("family", declared.group(1), at))
                stack[-1][3].extend((kind, f"{declared.group(1)}.{path}", line_) for kind, path, line_ in found)
            continue
        declared = re.search(r"(\w+)(?:\[[^]]*\])*;$", code)
        if not code.endswith(";") or not declared:
            continue
        name = declared.group(1)
        if stack:
            if stack[-1][1]:
                stack[-1][3].append(("pad" if re.match(r"(?:pad|unused)_[0-9A-F]*$", name) else "member", name, number))
        elif code.startswith("extern ") and not re.search(r"\w\(", code):
            data.append(("variable", name, number))
    return data


# the name a loaded table's #define gives and the pointer it reads: without them, what is left is its type
ALIAS = re.compile(r"\b\w+(?= \(\()|\b\w+_data(?=\))")


def in_commented_run(lines, number):
    """Whether the loaded table declared at a line goes on with a run of its own type, one under another with no blank line,
    that has a comment over its first: the comment is of them all (the instruments of the sound's effects)."""
    def declared(at):
        """What a loaded table's two lines say but its name (None: it is not one)"""
        found = at >= 0 and re.match(r"extern const void \*(\w+)_data;$", lines[at])
        return ALIAS.sub("", lines[at + 1]) if found and lines[at + 1].startswith(f"#define {found.group(1)} ") else None

    kind, at = declared(number), number
    while kind and declared(at - 2) == kind:
        at -= 2
    return at != number and lines[at - 1].rstrip().endswith("*/")


def uncommented_data(source):
    """[uncommented_data, path, line, "", path of the datum] of the headers' data without a comment."""
    hits = []
    for header in (state_header(source), source / "game.h", source / "sound" / "sound.h"):
        if not header.exists():
            continue
        text = one_byte_order(PLACE_COMMENT.sub("", read(header)))
        lines = text.split("\n")
        explained = {}
        for kind, path, number in declared_data(text):
            above = number > 0 and lines[number - 1].rstrip().endswith("*/") \
                and next((lines[at].lstrip().startswith("/*") for at in range(number - 1, -1, -1)
                          if "/*" in lines[at]), False)
            if kind == "struct":
                explained[path] = above
            if kind == "pad":
                if not explained.get(path.split(".")[0]):
                    hits.append(["uncommented_data", header, number, "", path])
            elif not above and (kind in ("struct", "family") or "/*" not in lines[number]) \
                    and not (kind == "variable" and in_commented_run(lines, number)):
                hits.append(["uncommented_data", header, number, "", path])
    return hits


def model_measure(source, sources, hits, kinds, sound):
    """(functions with none of 'kinds' in them, functions, lines of code with none, lines of code in functions) of the
    game's C, or with 'sound' of the sound program's."""
    touched_lines = {(hit[1], hit[2]) for hit in hits if hit[0] in kinds}
    free_functions = functions = free_lines = lines = 0
    for path in sources:
        relative = path.relative_to(source)
        if ("sound" in relative.parts) != sound or relative.as_posix() in LOADER_FILES:
            continue
        for _, _, _, body in functions_of(stripped(read(path)).split("\n")):
            code = [at for at, line in body if line.strip() not in ("", "{", "}")]
            touched = [at for at in code if (path, at) in touched_lines]
            functions += 1
            free_functions += not touched
            lines += len(code)
            free_lines += len(code) - len(touched)
    return free_functions, functions, free_lines, lines


def list_kind(source, hits, kind):
    """The places of a kind, one a line: file:line: function: what."""
    if kind == "raw_rom_addresses" and UNNAMED_ADDRESSES.exists():    # (no place of the C: the decompiler's list)
        for number, line in enumerate(UNNAMED_ADDRESSES.read_text().splitlines(), 1):
            if line and not line.startswith("#"):
                print(f"{UNNAMED_ADDRESSES.name}:{number}: {line}")
    for found, path, at, function, what in sorted(hits, key=lambda hit: (hit[1].as_posix(), hit[2])):
        if found == kind:
            if what is None:
                what = read(path).split("\n")[at].strip()
            print(f"{path.relative_to(source).as_posix()}:{at + 1}: {function + ': ' if function else ''}{what}")


def main():
    arguments = sys.argv[1:]
    source = getattr(game_profile, "SOURCE", ROOT / "src")
    if "--src" in arguments:
        source = Path(arguments[arguments.index("--src") + 1]).resolve()
    sources = sorted(path for path in source.rglob("*.c") if built(path, source))
    hits = []
    counts = count(sources, hits)
    # the tables src/ram.h and src/sound/sound.h define over an address ("#define NAME ((const uint16_t
    # *)rom(NAME_ADDRESS))"): every use of one reads by the address, which the game has to read by name
    tables = []
    for header, function in ((state_header(source), "rom"), (source / "sound" / "sound.h", "sound_data_at")):
        if header.exists():
            tables += re.findall(r"^#define (\w+) \(\(const (?:struct )?\w+ \*\)\(?" + function + r"\(",
                                 header.read_text(encoding="ascii"), re.M)
    table_use = re.compile(r"\b(?:" + "|".join(tables) + r")\b") if tables else None
    if table_use:
        for path in sources:
            for at, line in enumerate(read(path).split("\n")):
                for found in table_use.findall(line):
                    counts["rom_table_reads"] += 1
                    hits.append(["rom_table_reads", path, at, "", found])
    # the registers the whole program shares, globals of the C ("extern uint32_t r20, ..." in src/game.h and
    # src/sound/sound.h): the ones still named after the register (r20; leftover_y, what a routine left in Y)
    registers = set()
    for header in (source / "game.h", source / "sound" / "sound.h"):
        if header.exists():
            for declaration in re.findall(r"^extern \w+ ([^;]*);", header.read_text(encoding="ascii"), re.M):
                registers |= {name.strip() for name in declaration.split(",")
                              if re.fullmatch(rf"r\d+|leftover_{CPU_REGISTER}", name.strip())}
    register_use = re.compile(r"\b(?:" + "|".join(sorted(registers)) + r")\b") if registers else None
    if register_use:
        for path in sources:
            for at, line in enumerate(read(path).split("\n")):
                for found in register_use.findall(line):
                    counts["context_registers"] += 1
                    hits.append(["context_registers", path, at, "", found])
    if UNNAMED_ADDRESSES.exists():
        counts["raw_rom_addresses"] = sum(1 for line in UNNAMED_ADDRESSES.read_text().splitlines()
                                          if line and not line.startswith("#"))
    # the model of the board's memory, the sound program's, and the names and comments of the data
    found = memory_model(source, sources, table_use) + made_up_names(source)
    if DATA_COMMENTS:
        found += uncommented_data(source)
    if SOUND_MODEL:
        found += sound_model(source)
    for hit in found:
        if hit[0] in counts and hit[0] != "board_places":    # (count() has those)
            counts[hit[0]] += 1
            hits.append(hit)
    measure = clean_measure(sources, [table_use] if table_use is not None else [], register_use)
    faithful = clean_measure(sources, [table_use] if table_use is not None else [], register_use, faithful=True)
    counts["faithful_functions"], counts["faithful_lines"] = faithful[0] * 1000 // max(faithful[1], 1), \
        faithful[2] * 1000 // max(faithful[3], 1)
    counts["clean_functions"], counts["clean_lines"] = measure[0] * 1000 // max(measure[1], 1), \
        measure[2] * 1000 // max(measure[3], 1)
    saved = {}
    if BASELINE.exists():
        for line in BASELINE.read_text().splitlines():
            if line and not line.startswith("#"):
                kind, value = line.split()[:2]
                saved[kind] = int(value)
    rose = []
    print(f"{'':20s} {'now':>7s} {'saved':>7s}")
    for kind, (what, _) in list(KINDS.items()) + [(kind, (what, None)) for kind, what in INFORMATION.items()]:
        before = saved.get(kind)
        change = "" if before is None or before == counts[kind] else f"{counts[kind] - before:+d}"
        print(f"{kind:20s} {counts[kind]:7d} {'' if before is None else before:>7} {change:>6s}  {what}")
        if kind in KINDS and before is not None and counts[kind] > before:
            rose.append(kind)
    print(f"\nclean: {measure[0]} of {measure[1]} functions ({measure[0] * 100 / max(measure[1], 1):.1f}%), "
          f"{measure[2]} of {measure[3]} lines of code ({measure[2] * 100 / max(measure[3], 1):.1f}%)")
    print(f"faithful: {faithful[0]} of {faithful[1]} functions ({faithful[0] * 100 / max(faithful[1], 1):.1f}%), "
          f"{faithful[2]} of {faithful[3]} lines of code ({faithful[2] * 100 / max(faithful[3], 1):.1f}%) "
          "with nothing but the globals' registers, fields at once, parts changed in place and the memory "
          "routines' addresses")
    free = model_measure(source, sources, hits, MODEL, sound=False)
    print(f"out of the board's memory model: {free[0]} of {free[1]} functions of the game "
          f"({free[0] * 100 / max(free[1], 1):.1f}%), {free[2]} of {free[3]} lines of code "
          f"({free[2] * 100 / max(free[3], 1):.1f}%) with none of its {', '.join(MODEL[:1] + MODEL[2:])}")
    if SOUND_MODEL and (source / "sound").is_dir():
        kinds = tuple(kind for kind in SOUND_KINDS if kind != "sound_time")
        free = model_measure(source, sources, hits, kinds, sound=True)
        print(f"out of the sound board's memory model: {free[0]} of {free[1]} functions of the sound program "
              f"({free[0] * 100 / max(free[1], 1):.1f}%), {free[2]} of {free[3]} lines of code "
              f"({free[2] * 100 / max(free[3], 1):.1f}%) with none of its "
              f"{', '.join(kind for kind in kinds if kind != 'sound_variables')}")
    if "--list" in arguments:
        at = arguments.index("--list") + 1
        kind = arguments[at] if at < len(arguments) else ""
        if kind not in counts:
            raise SystemExit("--list: a kind of " + ", ".join(KINDS) + ", " + ", ".join(INFORMATION))
        print()
        list_kind(source, hits, kind)
    if "--files" in arguments:
        print()
        print(f"{'rom_reads':>9s} {'rom_names':>9s}")
        for path in sources:
            found = count([path])
            if found["rom_reads"] or found["rom_names"]:
                print(f"{found['rom_reads']:9d} {found['rom_names']:9d}  {path.relative_to(source).as_posix()}")
    if "--save" in arguments and "--src" not in arguments:
        BASELINE.write_text("# KIND COUNT: tools/noise_report.py --save writes it\n" +
                            "".join(f"{kind} {value}\n" for kind, value in counts.items()), encoding="ascii")
        print(f"saved in {BASELINE.relative_to(ROOT)}")
    if rose:
        print("went up: " + ", ".join(rose))
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
