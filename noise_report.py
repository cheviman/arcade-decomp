"""
Name:        noise_report.py
Description: counts what is left of the CPU and of the decompiler in the C (src/, src/sound/) and compares it
             with the counts last saved
Version:     0.1.0
Created:     17-10-2026
Modified:    16-12-2026
Author:      Sebastian Toyos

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
measures (mixed_partial_writes). Where the game's profile says so (PARTIAL_WRITE_HALVES), partial_writes counts too
a register's two halves the C keeps as one value: two variables joined into one (lo | (uint32_t)hi << 16) and a
value's halves swapped in place ((x << 16) | (x >> 16)). Memory reached through an address the code works out is faithful only in
the routines the game's profile lists as working on memory by its address, whatever is there
(game_profile.MEMORY_ROUTINES: a memory test, a checksum, a copy), each with why. The README explains
each of those.

Apart from those, what keeps the game's state in the board's memory model (MODEL, in the game's C): the
structures it reaches by casting an address of the work RAM, the variables src/ram.h keeps at a fixed
address, addresses of the work RAM, of code and of tables used as values, places worked out within a page,
memory moved, filled or searched through its address; and how much of the game's C has none of them. Names made up of an address or an offset count where a
comment still gives one, or a structure declares one no code reads.

Where the game's profile says so (SOUND_MODEL), the same of the sound program's C (src/sound), in kinds of its own
(SOUND_KINDS): the sound board's memory reached through the Z80's bus at an address the code works out, the
structures it reaches by casting an address of the shared RAM, the variables src/sound/sound.h keeps at a fixed
address, addresses of the shared RAM and of the program ROM's tables used as values, places worked out within a page;
and how much of the sound program's C has none of them. The bus's accesses of a routine the game's profile lists as
written (game_profile.SOUND_BUS_ROUTINES, each with why: one nothing calls, the C reading what it reads where its
callers would) are none, while nothing in the sound program's C calls it.

Usage: python tools/noise_report.py [--save] [--src DIR] [--files]
  --save   write the counts as the new baseline (after a round that took something away)
  --src    count another copy of the C (tools/decompile.py --out DIR) against the same baseline
  --files  also the data read through its ROM address and the tables named after theirs, file by file
"""
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import game_profile  # noqa: E402  (the game's: its root)
from decompiler import memory  # noqa: E402  (the game's work RAM, which its profile sets)
ROOT = game_profile.ROOT
# function -> why it works on memory by its address (the faithful measure takes its mem_access as the original's)
MEMORY_ROUTINES = getattr(game_profile, "MEMORY_ROUTINES", {})
# function of the sound program -> why its accesses through the Z80's bus are as written (nothing calls it); refused
# where something calls it, or it is in no file of src/sound, or it reaches nothing through the bus
SOUND_BUS_ROUTINES = getattr(game_profile, "SOUND_BUS_ROUTINES", {})
# (step 9, r9b) function of the game's C -> why its places of the memory model are the original's own (code nothing
# calls that works out an address no record has): the MODEL kinds leave its body out while nothing in the game's C calls
# it; refused where something calls it, or it is in no file of src, or its body has nothing of the model
UNUSED_MODEL_ROUTINES = getattr(game_profile, "UNUSED_MODEL_ROUTINES", {})
# (step 9, v9j) function of the game's C -> (field, value, records, why): a function that only case 'value' of a switch
# on an object's 'field' calls (draw_object's case 1: draw_object_entry) where the game's C never puts that value into the
# field: each store there a constant other than it, or the field of a record of the program's data of 'records', whose
# values the profile's census gives (the profile's word, as ROM_BYTE_COUNTS' "data"). The MODEL kinds leave its body
# out, as UNUSED_MODEL_ROUTINES'; refused where something else names it, where the case or the switch is another's,
# where a store puts the value there, changes the field in place or gives it anything else, or where its body has
# nothing of the model
UNREACHED_CASE_ROUTINES = getattr(game_profile, "UNREACHED_CASE_ROUTINES", {})
# partial_writes' definition: off, the partial writes of a variable ((x & ~0xFFFFu) | ...); on, a register's two
# halves kept as one value too (HALVES)
PARTIAL_WRITE_HALVES = getattr(game_profile, "PARTIAL_WRITE_HALVES", False)
# (step 9) a place of src, a folder ("arcade/") or a file ("projection.c"), -> why the measures leave its C out and
# name it apart: code that stays the original's on purpose (OutRunners' arcade/, the test of the board's RAM chips:
# not translated) or that is there only for the comparison with the reference (projection.c). Refused where no file of
# src is there. Empty: none
MEASURES_APART = getattr(game_profile, "MEASURES_APART", {})
# (step 9, r9f) function of the game's C -> (variables, why): where the original builds a value a bit or a byte at a
# time (a serial line's bits shifted in, a CRC's register with the message under it, a generator's halves), the partial
# writes of those variables there, in place ((x & ~0xFFu) | ..., and with PARTIAL_WRITE_HALVES a value's halves
# swapped), are its arithmetic, not a register's leftover: partial_writes leaves them out and counts them apart
# (built_value_writes), and the clean measure takes their lines as clean. Refused where the function is in no file of
# the game's C, where a variable listed has no partial write there, or where the function has a partial write of
# another kind (of a variable not listed, one that puts another value's part in, two variables joined). Empty: none
BUILT_VALUE_ROUTINES = getattr(game_profile, "BUILT_VALUE_ROUTINES", {})
# (step 9, r9g) function of the game's C -> (variables, why): where the original's own narrow arithmetic carries out
# of the part it writes for values the program reaches (an add.h whose carry the kept half does not take), the
# partial writes of those variables there, in place, are that arithmetic, which a plain write would change:
# partial_writes leaves them out and counts them apart (narrow_carry_writes), and the clean measure takes their lines
# as clean. Refused as BUILT_VALUE_ROUTINES is. Empty: none
NARROW_CARRY_ROUTINES = getattr(game_profile, "NARROW_CARRY_ROUTINES", {})
# (step 9, r9h) function of the game's C -> (variables, why): partial writes whose kept part (or whose carry out of
# the part written) the game's values never reach, by the program's data and its own bounds (a course's widths and
# lengths, the settings' choices), where no rule of the decompile proves it: the plain write would give the same
# values, but the proof is a bound of the game's play, so the C keeps the original's write. partial_writes leaves
# them out and counts them apart (unreached_part_writes), and the clean measure takes their lines as clean. Refused
# as BUILT_VALUE_ROUTINES is, and where a function is in another of these lists too. Empty: none
UNREACHED_PART_ROUTINES = getattr(game_profile, "UNREACHED_PART_ROUTINES", {})
BASELINE = ROOT / "tools" / "noise_baseline.txt"
UNNAMED_ADDRESSES = ROOT / "build" / "decompile" / "unnamed_addresses.txt"

FUNCTION = re.compile(r"^(?:static )?\w[\w *]*?\b(\w+)\((.*)\)$")
# a result written back through its pointer from the function's variable for it, whole or the part the
# function writes: *p_x = x; *p_x = (*p_x & 0xFFFF0000u) | x; *p_x = (*p_x & 0xFFFF0000u) | (x & 0xFFFFu);
# the Z80's registers, which the sound program's C (src/sound/) names its values after until a line names them
Z80_REGISTER = r"(?:a|b|c|d|e|h|l|af|bc|de|hl|ix|iy|ixh|ixl|iyh|iyl)(?:_\d+)?"
COPY_BACK = re.compile(r"^\t+\*p_(\w+) = (?:\w+|\(\*p_\1 & 0x[0-9A-F]+u\) \| (?:\w+|\(\w+ & 0x[0-9A-F]+u\)));$")
# kind -> (what it is, pattern counted in the code lines; None: counted below)
KINDS = {
    "goto": ("goto statements", re.compile(r"\bgoto\b")),
    "control_variables": ("functions with bool control variables", None),
    "sub_functions": ("functions named after their address (sub_XXXXXX, the sound program's sound_XXXX)", None),
    "unk_names": ("memory named after its address (unk_XXXXXX, and as its address unk_XXXXXX_ADDRESS; a member "
                  "of the state's structure so named, game->unk_XXXXXX)",
                  re.compile(r"(?:(?<!->)(?<!\.)\bunk_[0-9A-F]{4,6}|(?:(?<=->)|(?<=\.))unk_[0-9A-F]{6})"
                             r"(?:_ADDRESS)?\b")),
    "rom_names": ("tables of the program ROM named after their address (rom_XXXXXX)",
                  re.compile(r"(?<!->)(?<!\.)\brom_[0-9A-F]{6}(?:_ADDRESS)?\b")),
    "unk_fields": ("fields of a structure named after their offset (->unk_XX)",
                   re.compile(r"(?:->|\.)unk_[0-9A-F]{2,4}\b")),
    "made_up_names": ("names made up of an address or an offset that a comment of the C still gives, or that "
                      "a structure declares and no code reads (unk_30;)", None),
    "register_names": ("parameters and locals named after a register (r1, p_r4, r0_2; the Z80's a, hl)", None),
    "temp_names": ("values the decompiler works out once, named by a number (t1)", None),
    "stack_names": ("stack slots named after their offset (stack_4)", None),


    "context_registers": ("uses of the registers the C keeps as globals, still named after them (src/game.h)", None),
    "var_fields": ("object fields without a name (var_XX)", re.compile(r"\bvar_[0-9A-F]{2}\b")),
    "mem_access": ("memory reached through a computed address (mem_read/mem_write)",
                   re.compile(r"\bmem_(?:read|write)\d+\(")),
    "wide_access": ("several fields read or written at once (AS/AT), a table read at another width (TABLE16)",
                    re.compile(r"\b(?:A[ST]|TABLE)\d+\(")),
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
    "ram_structures": ("structures reached by casting an address of the work RAM (OBJECT(x)->field)", None),
    "ram_variables": ("variables and arrays src/ram.h keeps at a fixed address of the work RAM (RAM16(NAME_ADDRESS))",
                      None),
    "ram_addresses": ("addresses of the work RAM used as values (NAME_ADDRESS, SCREEN_1, PLAYER_BLOCK(n))", None),
    "code_addresses": ("functions kept as their address (src/game.h's NAME_ADDRESS, call_code)", None),
    "table_addresses": ("tables reached through an address (casts over data_at(), a table's NAME_ADDRESS)", None),
    "page_links": ("places worked out within a page of the board's memory (LINKED, PAGE_ADD, IN_PAGE)", None),
    "ram_blocks": ("memory moved, filled or searched through its address, as the V60's string instructions do "
                   "(move_halfwords, move_string, set_bytes, search_bytes, copy_table)", None),
    "board_places": ("places of the board's plain memories (the video RAM, the sprite RAM, the sound program's) "
                     "the C reaches by their address: board(), board_byte(), BOARD16(...), a structure or elements "
                     "over one (SPRITE_WORDS(x)), a value of an array of them by its address's low half "
                     "(ARRAY_LINK), and that low half of a pointer into one (LINK_OF), a NAME_ADDRESS there, the "
                     "memories' constants (VIDEO_RAM, TEXT_LAYER: memory.BOARD_PLACE_NAMES) and their addresses "
                     "printed as numbers (the address of a place of memory.BOARD_AREAS', "
                     "address_of(&video->text_layer[...])); a variable ram.h keeps at its address there counts "
                     "once, where ram.h defines it", None),
    "pointer_conversions": ("pointers the C keeps turned back into the address the original holds where the C "
                            "still needs it, or made from one (address_of(current_object), pointer_to(address), "
                            "rom_pointer(address); a record of a table a number of bytes into it that is not whole "
                            "records, record_at(table, bytes); a pointer to a structure of the state's given as a "
                            "record of the program ROM's it is kin of, (const struct sprite_text_record *)text: "
                            "memory.ROM_STRUCT_KIN)", None),
}
# the kinds that keep the game's state in the board's memory model, counted in the game's C (not the sound
# program's, whose memory is the sound board's)
MODEL = ("ram_structures", "ram_variables", "ram_addresses", "code_addresses", "table_addresses", "page_links",
         "ram_blocks", "pointer_conversions", "board_places")
# the kinds that keep the sound program's state in the sound board's memory model, counted in its C (src/sound)
# where the game's profile says so; off, the report is the one before
SOUND_MODEL = getattr(game_profile, "SOUND_MODEL", False)
SOUND_KINDS = {
    "sound_bus": "the sound board's memory reached through the Z80's bus at an address the code works out "
                 "(z80_read8, z80_write8; a register by its number, sound_device_read8, is none)",
    "sound_structures": "structures of the shared RAM reached by casting its address (SEQUENCE_PLAYER(x)->field)",
    "sound_variables": "variables and arrays src/sound/sound.h keeps at a fixed address of the shared RAM "
                       "(SOUND_RAM8(NAME_ADDRESS)), once, where it defines them",
    "sound_ram_addresses": "addresses of the shared RAM used as values (NAME_ADDRESS, VOICE_ADDRESS(n), 0xE100u, a place in the state: SOUND_PLACE, SOUND_BYTE, SOUND_PAIR)",
    "sound_table_addresses": "tables of the sound program's ROM reached through their address (instruments_ADDRESS)",
    "sound_page_links": "places worked out within a page of the shared RAM (IN_PAGE)",
    "sound_pointer_conversions": "pointers the C keeps turned back into the address the original holds, or made "
                                 "from one (address_of(voice), pointer_to(address), rom_pointer(address))",
}
if getattr(game_profile, "SOUND_EVENT_DEVICES", ()):    # (the chips are a sound layer's: z80/events.py)
    SOUND_KINDS["sound_chips"] = "the sound chips' registers and the ports the sound program writes itself " \
                                 "(sound_device_write8, port_out; the ROM's window, SOUND_PROGRAM_PORTS, is none)"
    SOUND_KINDS["sound_time"] = "calls that keep the Z80's time in the sound program's C (z80_block, z80_cycles)"
# (the board's ports and copies, and reads of the state's bytes by their place: game_profile.SOUND_BOARD_MEASURES)
SOUND_BOARD_MEASURES = getattr(game_profile, "SOUND_BOARD_MEASURES", False)
if SOUND_BOARD_MEASURES:
    SOUND_KINDS["sound_ports"] = "the Z80's I/O ports and block copies by address in the sound program's C " \
                                 "(port_in, port_out, move_block)"
    SOUND_KINDS["sound_byte_walks"] = "the state's bytes reached by their place, where the original walks past its " \
                                      "records (walk_byte or walk_read/walk_write, sound_image_*, clear_channel, " \
                                      "SOUND_BYTE, SOUND_PLACE)"
    SOUND_KINDS["sound_layout"] = "the state laid out as the board's: unions, pack(1), pads, a voice or a player " \
                                  "reached as bytes or cast to another kind of voice (sound.h's lines too)"
if SOUND_MODEL:
    KINDS.update({kind: (what, None) for kind, what in SOUND_KINDS.items()})
INFORMATION = {
    "functions": "functions",
    "lines": "lines of C",
    "casts": "casts",
    "partial_writes": "partial writes of a variable ((x & ~0xFFFFu) | ...)" + (
        ", and a register's two halves kept as one value (lo | (uint32_t)hi << 16 of two variables, (x << 16) | "
        "(x >> 16))" if PARTIAL_WRITE_HALVES else ""),
    "mixed_partial_writes": "of those, the ones that put a part of one value into another ((y & ~0xFFu) | x)",
    "board_registers": "reads and writes of a device of the board through the bus, at an address the code works "
                       "out (io_read8...), and a register's address taken (device_address)",
    "clean_functions": "functions with nothing of the above in them (the partial writes too), per thousand",
    "clean_lines": "lines of code in the functions with nothing of the above, per thousand",
    "faithful_functions": "functions with nothing of the above but the faithful leftovers (the globals' registers, "
                          "fields at once, parts changed in place, the memory routines' addresses), per thousand",
    "faithful_lines": "lines of code in those functions with nothing but those, per thousand",
}
if BUILT_VALUE_ROUTINES:    # (step 9, r9f)
    INFORMATION["built_value_writes"] = "partial writes of a value the original builds a bit or a byte at a time " \
                                        "(game_profile.BUILT_VALUE_ROUTINES), apart from partial_writes"
if NARROW_CARRY_ROUTINES:    # (step 9, r9g)
    INFORMATION["narrow_carry_writes"] = "partial writes where the original's narrow arithmetic carries out of the " \
                                         "part it writes (game_profile.NARROW_CARRY_ROUTINES), apart from partial_writes"
if UNREACHED_PART_ROUTINES:    # (step 9, r9h)
    INFORMATION["unreached_part_writes"] = "partial writes whose kept part the game's values never reach " \
                                           "(game_profile.UNREACHED_PART_ROUTINES), apart from partial_writes"
# the kinds the original's own doing leaves in the C (see the module's notes), with the registers kept as globals
FAITHFUL = ("wide_access",)


def is_apart(path, source):
    """True where the file is in a place of MEASURES_APART."""
    relative = path.relative_to(source).as_posix()
    return any(relative == place or relative.startswith(place.rstrip("/") + "/") for place in MEASURES_APART)


def apart_places(source):
    """[(place, files, lines, why)] of MEASURES_APART; refused where a place holds no file of source."""
    found = []
    for place, why in MEASURES_APART.items():
        files = [path for path in sorted(source.rglob("*.[ch]"))
                 if path.relative_to(source).as_posix() == place
                 or path.relative_to(source).as_posix().startswith(place.rstrip("/") + "/")]
        if not files:
            raise SystemExit(f"MEASURES_APART: no file of {source.name} is at {place}")
        found.append((place, len(files), sum(len(path.read_text(encoding="ascii", errors="replace").splitlines())
                                             for path in files), why))
    return found


def count(paths, apart=frozenset(), carried=frozenset(), unreached=frozenset()):
    """The counts of KINDS and INFORMATION in 'paths'; the partial writes of the lines of 'apart' ((path, index), from
    built_value_lines) as built_value_writes, of 'carried' (NARROW_CARRY_ROUTINES', step 9 r9g) as narrow_carry_writes."""
    counts = {kind: 0 for kind in list(KINDS) + list(INFORMATION)}
    for path in paths:
        lines = path.read_text(encoding="ascii", errors="replace").splitlines()
        counts["lines"] += len(lines)
        in_function = False
        z80 = "sound" in path.parts    # (the sound program's C: its registers have names of their own)
        for index, line in enumerate(lines):
            if line.startswith(("/*", "   ", " *")):
                continue    # (comments)
            found = FUNCTION.match(line)
            if found and index + 1 < len(lines) and lines[index + 1] == "{":
                in_function = True
                counts["functions"] += 1
                if not lines[index - 1].endswith("*/"):
                    counts["uncommented"] += 1
                if re.fullmatch(r"sub_[0-9A-F]{6}|sound_[0-9A-F]{4}", found.group(1)):
                    counts["sub_functions"] += 1
                if found.group(1) == "BOARD_ORIGINAL":
                    counts["board_replaced"] += 1
                counts["register_names"] += len(re.findall(r"(?<!\w)(?:p_)?r\d+(?:_\d+)?(?=[,)]|$)", found.group(2)))
                if z80:
                    counts["register_names"] += len(re.findall(rf"(?<!\w)(?:p_)?{Z80_REGISTER}(?=[,)]|$)",
                                                               found.group(2)))
                continue
            if not in_function:
                continue
            if line == "}":
                in_function = False    # (what follows a function's end, a table of data, is no code of it)
                continue
            for kind, (_, pattern) in KINDS.items():
                if pattern is not None:
                    counts[kind] += len(pattern.findall(line))
            if re.match(r"^\t(?:uint\d+_t|int\d+_t) ", line):
                counts["register_names"] += len(re.findall(r"\br\d+(?:_\d+)? = ", line))
                if z80:
                    counts["register_names"] += len(re.findall(rf"\b{Z80_REGISTER} = ", line))
                counts["temp_names"] += len(re.findall(r"\bt\d+ = ", line))
                counts["stack_names"] += len(re.findall(r"\bstack_[0-9A-F]+ = ", line))
            if line.startswith("\tbool "):
                counts["control_variables"] += 1
            if COPY_BACK.match(line) and not COPY_BACK.match(lines[index - 1]):
                # a run of results written back: counted when a return follows it (a way out before the
                # end, which writes them again), not at the end of the function, where they are written once
                end = index
                while end < len(lines) and COPY_BACK.match(lines[end]):
                    end += 1
                # (step 9, r9b: but the function's last return, right before its closing brace, is its end too:
                # *p_byte = byte; return playlist; there writes them once)
                if end < len(lines) and lines[end].strip().startswith("return") \
                        and not (end + 1 < len(lines) and lines[end + 1] == "}"):
                    counts["copy_backs"] += end - index
            counts["casts"] += len(re.findall(r"\((?:u?int\d+_t)\)", line))
            partial = "unreached_part_writes" if (path, index) in unreached \
                else "narrow_carry_writes" if (path, index) in carried \
                else "built_value_writes" if (path, index) in apart else "partial_writes"    # (step 9, r9f; r9g)
            counts[partial] += len(re.findall(r"& ~0xF+u\) \|", line))
            if PARTIAL_WRITE_HALVES:
                counts[partial] += len(HALVES.findall(line))
            if PARTIAL_WRITE.search(line) and not in_place(line):
                counts["mixed_partial_writes"] += 1
            counts["board_registers"] += len(re.findall(r"\b(?:io_(?:read|write)\d+|device_address)\(", line))
    return counts


PARTIAL_WRITE = re.compile(r"& ~0xF+u\) \|")
# a register's two halves kept as one value (PARTIAL_WRITE_HALVES): two variables joined, a value's halves swapped
HALVES = re.compile(r"(?:^|(?<=[\s(=]))\w+ \| \(\(uint32_t\)\w+ << 16u?\)(?![\w\[.-])"
                    r"|\((\w+) << 16u?\) \| \(\1 >> 16u?\)")
# one partial write: the value whose other parts it keeps, (VALUE & ~0xFFu) |
PARTIAL_OCCURRENCE = re.compile(r"\(((?:[^()]|\([^()]*\))+?) & ~0xF+u\) \|")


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


def built_value_lines(sources, routines=None, option="BUILT_VALUE_ROUTINES"):
    """(step 9, r9f) The lines ((path, index) of 'sources') whose partial writes BUILT_VALUE_ROUTINES counts apart,
    checked: each function listed is a function of the game's C (not src/sound), each variable listed is written in
    part there, and every partial write there is one of a listed variable in place (in_place), or with
    PARTIAL_WRITE_HALVES a listed variable's halves swapped. Exits with the reason otherwise."""
    routines = BUILT_VALUE_ROUTINES if routines is None else routines    # (step 9, r9g: NARROW_CARRY_ROUTINES too)
    if not routines:
        return frozenset()
    apart, written = set(), {name: set() for name in routines}
    found = set()
    for path in sources:
        if "sound" in path.parts:
            continue
        text = path.read_text(encoding="ascii", errors="replace").splitlines()
        name = None
        for index, line in enumerate(text):
            if line.startswith(("/*", "   ", " *")):
                continue
            match = FUNCTION.match(line)
            if match and index + 1 < len(text) and text[index + 1] == "{":
                name = match.group(1) if match.group(1) in routines else None
                found |= {name} - {None}
                continue
            if line == "}" or name is None:
                name = None if line == "}" else name
                continue
            variables = routines[name][0]
            kinds = [(match.group(1).strip(), "kept") for match in PARTIAL_OCCURRENCE.finditer(line)]
            if PARTIAL_WRITE_HALVES:
                kinds += [(match.group(1), "halves") for match in HALVES.finditer(line)]
            if not kinds:
                continue
            for kept, kind in kinds:
                while kept is not None and kept.startswith("(") and kept.endswith(")") \
                        and kept[1:-1].count("(") == kept[1:-1].count(")"):
                    kept = kept[1:-1]
                why = "two values joined" if kept is None else f"{kept} is not listed" if kept not in variables \
                    else "another value's part put in" if kind == "kept" and not in_place(line) else None
                if why:
                    sys.exit(f"{option}: {name} has a partial write of another kind at "
                             f"{path.name}:{index + 1} ({why})")
                written[name].add(kept)
            apart.add((path, index))
    for name, (variables, _why) in sorted(routines.items()):
        if name not in found:
            sys.exit(f"{option}: {name} is no function of the game's C")
        for variable in variables:
            if variable not in written[name]:
                sys.exit(f"{option}: {name} writes no part of {variable}")
    return frozenset(apart)


def clean_measure(paths, extra, registers=None, faithful=False, apart=frozenset()):
    """(functions with no leftover, functions, lines of code with none, lines of code in functions): a
    leftover is any kind of KINDS on the line, a table over an address ('extra'), a register the C keeps
    as a global ('registers'), a partial write, a bool control variable, a result written back before an
    early return; a parameter named after a register leaves its function unclean. With 'faithful', the
    FAITHFUL kinds, the registers kept as globals, the partial writes in place and the memory routines'
    memory reached by address (MEMORY_ROUTINES) are no leftovers."""
    patterns = [pattern for kind, (_, pattern) in KINDS.items()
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
                dirty = bool(re.findall(r"(?<!\w)(?:p_)?r\d+(?:_\d+)?(?=[,)]|$)", found.group(2))) or \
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
            leftover = any(pattern.search(line) for pattern in checked) or line.startswith("\tbool ") \
                or bool(PARTIAL_WRITE.search(line)) and not (faithful and in_place(line)) \
                and (path, index) not in apart    # (step 9, r9f: BUILT_VALUE_ROUTINES' lines, 'apart')
            if not leftover and COPY_BACK.match(line):
                end = index
                while end < len(text) and COPY_BACK.match(text[end]):
                    end += 1
                # (step 9's join of r9b: the function's last return, right before its closing brace, is its end, as
                # count's copy_backs read it)
                leftover = end < len(text) and text[end].strip().startswith("return") \
                    and not (end + 1 < len(text) and text[end + 1] == "}")
            if leftover:
                dirty = True
            else:
                clean_lines += 1
    return clean_functions, functions, clean_lines, lines


def memory_model(source):
    """(the MODEL counts, {kind: pattern counted in the code}) of the game's C under 'source': what keeps
    the game's state in the board's memory model, the way src/ram.h and src/game.h define it. Variables
    and arrays count where ram.h puts them at their address (their uses read like any C variable's); the
    rest counts where the code uses it."""
    counts = {kind: 0 for kind in MODEL}
    ram_h, game_h = source / "ram.h", source / "game.h"
    if not ram_h.exists():
        return counts, {}
    header = ram_h.read_text(encoding="ascii")
    start, end = memory.WORK_RAM
    casts = {}
    for name, function in re.findall(r"^#define (\w+)\(address\) \(\((?:const )?(?:struct )?\w+ \*\)(\w+)\(address\)\)",
                                     header, re.M):
        casts.setdefault(function, set()).add(name)
    variables = re.findall(r"^#define (\w+) (?:RAM(?:8|16|32)S?|\(\((?:const )?(?:struct )?\w+ \*\)ram)\(\1_ADDRESS\)",
                           header, re.M)
    counts["ram_variables"] = len(variables)
    ram_names, table_names = {"WORK_RAM", "PLAYER_BLOCK"}, set()
    board_names = set(memory.BOARD_PLACE_NAMES)
    for name, value in re.findall(r"^#define (\w+) 0x([0-9A-F]+)u", header, re.M):
        if start <= int(value, 16) < end:
            ram_names.add(name)
        elif memory.plain_hardware(int(value, 16)):
            board_names.add(name)
        elif name.endswith("_ADDRESS"):
            table_names.add(name)
    # (a variable of the board's memories ram.h keeps at its address: once, where ram.h defines it)
    counts["board_places"] = len(re.findall(r"^#define (\w+) (?:BOARD(?:8|16|32)S?|\(\((?:const )?(?:struct )?\w+ \*\)"
                                            r"board(?:_byte)?)\(\1_ADDRESS\)", header, re.M))
    code_names = set(re.findall(r"^#define (\w+_ADDRESS) 0x", game_h.read_text(encoding="ascii"), re.M)) \
        if game_h.exists() else set()

    def words(names, call=""):
        return re.compile(r"\b(?:" + "|".join(sorted(names)) + r")\b" + call) if names else None
    # (the address of a constant place of the board's areas, printed as a number where the C keeps one: no pointer
    # turned back, a board's place by its address, address_of(&video->text_layer[TEXT_CELL(27, 26)]))
    owners = sorted({area[0] for area in memory.BOARD_AREAS.values()})
    area_address = r"address_of\(&(?:" + "|".join(owners) + r")->" if owners else None
    patterns = {
        "ram_structures": words(casts.get("ram", ()), r"\("),
        "ram_addresses": words(ram_names),
        "code_addresses": words(code_names | {"call_code"}),
        "table_addresses": words(casts.get("data_at", set()) | table_names),
        "page_links": re.compile(r"\b(?:LINKED|PAGE_ADD|IN_PAGE)\("),
        "board_places": re.compile(r"\b(?:board|board_byte|BOARD(?:8|16|32)S?|ARRAY_LINK|LINK_OF"
                                   + "".join("|" + name for name in sorted(casts.get("board", set())
                                                                           | casts.get("board_byte", set())))
                                   + r")\(" + (r"|\b(?:" + "|".join(sorted(board_names)) + r")\b" if board_names else "")
                                   + (r"|\b" + area_address if area_address else "")),
        "pointer_conversions": re.compile(r"\b(?:address_of|pointer_to|pointer_if_any|rom_pointer|record_at)\("
                                          + (r"(?!&(?:" + "|".join(owners) + r")->)" if owners else "")
                                          + (r"|\((?:const )?struct (?:" + "|".join(sorted(memory.ROM_STRUCT_KIN))
                                             + r") \*\)" if memory.ROM_STRUCT_KIN else "")),
        "ram_blocks": re.compile(r"\b(?:move_(?:string|bytes|halfwords|bytes_backward|halfwords_backward|bits_down|bits_up)"
                                 r"|set_(?:bytes|halfwords)|search_(?:bytes|bits_up)|copy_table(?:_backward)?)\("),
    }
    patterns = {kind: pattern for kind, pattern in patterns.items() if pattern is not None}
    numbers = re.compile(r"\b0x([0-9A-F]+)u\b")
    unused = unused_model_routines(source, patterns) | unreached_case_routines(source, patterns)
    for path in sorted(source.rglob("*.c")):
        if "sound" in path.relative_to(source).parts or is_apart(path, source):
            continue
        code = re.sub(r"/\*.*?\*/", "", path.read_text(encoding="ascii", errors="replace"), flags=re.S)
        if unused:    # (UNUSED_MODEL_ROUTINES' bodies: the original's own)
            code = "\n".join(without_routines(code.splitlines(), unused)[0])
        for kind, pattern in patterns.items():
            counts[kind] += len(pattern.findall(code))
        # and the work RAM's addresses the C prints as numbers (the tasks' stacks, places in the blocks)
        counts["ram_addresses"] += sum(start <= int(value, 16) < end for value in numbers.findall(code))
        # and the board's memories' (a place in the video RAM)
        # (but projection.c's: the board's side, where the devices' windows have their addresses)
        if path.name != "projection.c":
            counts["board_places"] += sum(memory.plain_hardware(int(value, 16)) for value in numbers.findall(code))
    return counts, patterns


def without_routines(text, names):
    """'text' (a C file's lines) with the bodies of the functions 'names' blanked, and {name: its body's lines}."""
    kept, bodies, inside = [], {}, None
    for index, line in enumerate(text):
        found = FUNCTION.match(line)
        if inside is None and found and found.group(1) in names and index + 1 < len(text) and text[index + 1] == "{":
            inside = found.group(1)
            bodies[inside] = []
        elif inside is not None:
            bodies[inside].append(line)
            if line == "}":
                inside = None
            kept.append("")
            continue
        kept.append(line)
    return kept, bodies


def unused_model_routines(source, patterns):
    """UNUSED_MODEL_ROUTINES, checked: each a function of the game's C (src, not src/sound) that nothing in the game's C
    calls and whose body has something of the memory model's 'patterns'; exits with what is wrong otherwise."""
    if not UNUSED_MODEL_ROUTINES:
        return frozenset()
    bodies, calls = {}, {name: [] for name in UNUSED_MODEL_ROUTINES}
    for path in sorted(source.rglob("*.c")):
        if "sound" in path.relative_to(source).parts or is_apart(path, source):
            continue
        text = re.sub(r"/\*.*?\*/", "", path.read_text(encoding="ascii", errors="replace"), flags=re.S).splitlines()
        rest, found = without_routines(text, UNUSED_MODEL_ROUTINES)
        bodies.update(found)
        for name in UNUSED_MODEL_ROUTINES:
            pattern = re.compile(rf"\b{name}\b")
            calls[name] += [path.name for line in rest if pattern.search(line) and not FUNCTION.match(line)]
            calls[name] += [path.name for other, body in found.items() if other != name
                            for line in body if pattern.search(line)]
    for name in sorted(UNUSED_MODEL_ROUTINES):
        if name not in bodies:
            sys.exit(f"UNUSED_MODEL_ROUTINES: {name} is no function of the game's C")
        if calls[name]:
            sys.exit(f"UNUSED_MODEL_ROUTINES: {name} is called or named ({', '.join(sorted(set(calls[name])))})")
        if not any(pattern.search(line) for line in bodies[name] for pattern in patterns.values()):
            sys.exit(f"UNUSED_MODEL_ROUTINES: {name} has nothing of the memory model")
    return frozenset(UNUSED_MODEL_ROUTINES)


def unreached_case_routines(source, patterns):
    """UNREACHED_CASE_ROUTINES, checked: each a function of the game's C (src, not src/sound) that the game's C names
    once, in case 'value' of a switch on 'field', where every store into the field is a constant other than 'value'
    or the field of a record of 'records', and whose body has something of the memory model's 'patterns'; exits with
    what is wrong otherwise."""
    if not UNREACHED_CASE_ROUTINES:
        return frozenset()
    names = UNREACHED_CASE_ROUTINES
    bodies, places, stores = {}, {name: [] for name in names}, {}
    fields = sorted({entry[0] for entry in names.values()})
    for path in sorted(source.rglob("*.c")):
        if "sound" in path.relative_to(source).parts or is_apart(path, source):
            continue
        text = re.sub(r"/\*.*?\*/", lambda found: re.sub(r"[^\n]", " ", found.group(0)),
                      path.read_text(encoding="ascii", errors="replace"), flags=re.S)    # (the lines kept)
        lines = text.splitlines()
        rest, found = without_routines(lines, names)
        bodies.update(found)
        for name in names:
            named = re.compile(rf"\b{name}\b")
            places[name] += [(path.name, index, rest) for index, line in enumerate(rest)
                             if named.search(line) and not FUNCTION.match(line)]
        for field in fields:
            assigned = re.compile(rf"(?:->|\.){field}\b\s*([-+*/|&^]?)=(?!=)\s*(.*?);")
            stepped = re.compile(rf"(?:->|\.){field}\s*(?:\+\+|--)|(?:\+\+|--)\s*\w+(?:->|\.){field}\b")
            for index, line in enumerate(lines):
                where = f"{path.name}:{index + 1}"
                if (store := assigned.search(line)) is not None:
                    stores.setdefault(field, []).append((where, store.group(1), store.group(2), lines))
                elif stepped.search(line):
                    stores.setdefault(field, []).append((where, "++", "", lines))
    for name in sorted(names):
        field, value, records, _why = names[name]
        if name not in bodies:
            sys.exit(f"UNREACHED_CASE_ROUTINES: {name} is no function of the game's C")
        if len(places[name]) != 1:
            files = ", ".join(sorted({file for file, _index, _lines in places[name]}))
            sys.exit(f"UNREACHED_CASE_ROUTINES: {name} is named {len(places[name])} times ({files}), not once")
        file, index, lines = places[name][0]
        case, subject = None, None
        for line in reversed(lines[:index]):    # (the nearest case label above it, then the switch it is of)
            if case is None:
                label = re.match(r"^\s*(?:case (\w+)|default):", line)
                if label:
                    case = label.group(1) or "default"
            elif (switch := re.match(r"^\s*switch \((.*)\)$", line)) is not None:
                subject = switch.group(1)
                break
        if case is None or subject is None or not re.fullmatch(r"(?:0x[0-9A-Fa-f]+|\d+)[uU]?", case) \
                or int(case.rstrip("uU"), 0) != value or not re.search(rf"\b{field}\b", subject):
            sys.exit(f"UNREACHED_CASE_ROUTINES: {name} is named outside case {value} of a switch on {field} "
                     f"({file}:{index + 1})")
        kinds = "|".join(map(re.escape, records))
        for where, operator, stored, file_lines in stores.get(field, ()):
            if operator:
                sys.exit(f"UNREACHED_CASE_ROUTINES: {field} is changed in place ({where})")
            if re.fullmatch(r"(?:0x[0-9A-Fa-f]+|\d+)[uU]?", stored):
                if int(stored.rstrip("uU"), 0) == value:
                    sys.exit(f"UNREACHED_CASE_ROUTINES: the C stores {value} into {field} ({where})")
                continue
            member = re.fullmatch(rf"(\w+)->{field}", stored)
            declared = member is not None and records and any(
                re.match(rf"^\s*(?:const )?struct (?:{kinds}) \*", line)
                and re.search(rf"(?:^|[ ,])\*{member.group(1)}\b", line) for line in file_lines)
            if not declared:
                sys.exit(f"UNREACHED_CASE_ROUTINES: {field} gets a value that is no constant nor a member of a record "
                         f"of {', '.join(records)} ({where}: {stored})")
        if not any(pattern.search(line) for line in bodies[name] for pattern in patterns.values()):
            sys.exit(f"UNREACHED_CASE_ROUTINES: {name} has nothing of the memory model")
    return frozenset(names)


def sound_bus_routines(source, bus):
    """SOUND_BUS_ROUTINES, checked: each a function of src/sound that reaches the bus ('bus') and that nothing in the
    sound program's C calls; exits with what is wrong otherwise."""
    bodies, calls = {}, {name: [] for name in SOUND_BUS_ROUTINES}
    for path in sorted((source / "sound").glob("*.c")):
        text = re.sub(r"/\*.*?\*/", "", path.read_text(encoding="ascii", errors="replace"), flags=re.S).splitlines()
        rest, found = without_routines(text, SOUND_BUS_ROUTINES)
        bodies.update(found)
        for name in SOUND_BUS_ROUTINES:
            pattern = re.compile(rf"\b{name}\(")
            calls[name] += [path.name for line in rest if pattern.search(line) and not FUNCTION.match(line)]
            calls[name] += [path.name for other, body in found.items() if other != name
                            for line in body if pattern.search(line)]
    for name in SOUND_BUS_ROUTINES:
        if name not in bodies:
            sys.exit(f"SOUND_BUS_ROUTINES: {name} is no function of src/sound")
        if calls[name]:
            sys.exit(f"SOUND_BUS_ROUTINES: {name} is called ({', '.join(sorted(set(calls[name])))})")
        if not any(bus.search(line) for line in bodies[name]):
            sys.exit(f"SOUND_BUS_ROUTINES: {name} reaches nothing through the Z80's bus")
    return frozenset(SOUND_BUS_ROUTINES)


def sound_model(source):
    """(the SOUND_KINDS counts, [patterns counted in the code], the shared RAM's numbers) of the sound program's C
    under 'source' (src/sound), the way its sound.h defines them: variables count where sound.h puts them at their
    address, the rest where the code uses it. The shared RAM is E000-FFFF of the Z80's map; a number there that the
    code masks with (x & 0xFF00u) is no address."""
    counts = {kind: 0 for kind in SOUND_KINDS}
    header_path = source / "sound" / "sound.h"
    if not header_path.exists():
        return counts, [], None
    header = header_path.read_text(encoding="ascii")
    casts = re.findall(r"^#define (\w+)\(address\) \(\((?:const )?(?:struct )?\w+ \*\)sound_ram_at\(address\)\)",
                       header, re.M)
    counts["sound_variables"] = len(re.findall(r"^#define (\w+) (?:SOUND_RAM(?:8|16)S?|\(\((?:const )?(?:struct )?\w+ "
                                               r"\*\)sound_ram_at)\(\1_ADDRESS\)", header, re.M))
    ram_names, table_names = set(), set()
    for name, value in re.findall(r"^#define (\w+_ADDRESS)(?:\(\w+\))? \(?0x([0-9A-F]+)u", header, re.M):
        if int(value, 16) >= 0xE000:
            ram_names.add(name)
        elif name[0].islower():
            table_names.add(name)    # (the ports' names are capitals: FM_ADDRESS)

    def words(names, call=""):
        return re.compile(r"\b(?:" + "|".join(sorted(names)) + r")\b" + call) if names else None
    patterns = {
        "sound_bus": re.compile(r"\bz80_(?:read|write)(?:8|16)\("),
        "sound_structures": words(casts, r"\("),
        # (and a byte of the state by its place, the same position by another name: support.h's SOUND_PLACE and the two
        # that read it)
        "sound_ram_addresses": words(ram_names | {"SOUND_BYTE", "SOUND_PLACE", "SOUND_PAIR"}),
        "sound_table_addresses": words(table_names),
        "sound_page_links": re.compile(r"\b(?:LINKED|PAGE_ADD|IN_PAGE)\("),
        "sound_pointer_conversions": re.compile(r"\b(?:address_of|pointer_to|pointer_if_any|rom_pointer|record_at|record_in_page"
                                                r"|sound_place)\("),
    }
    patterns = {kind: pattern for kind, pattern in patterns.items() if pattern is not None}
    if SOUND_BOARD_MEASURES:
        patterns["sound_ports"] = re.compile(r"\b(?:port_in|port_out|move_block)\(")
        patterns["sound_byte_walks"] = re.compile(r"\b(?:walk_byte|walk_read|walk_write|sound_image_read|"
                                                  r"sound_image_write|clear_channel|SOUND_BYTE|SOUND_PLACE)\b")
        patterns["sound_layout"] = re.compile(r"\bunion\b|#pragma pack\(push|\bpad_[0-9A-Fa-f]+\b|"
                                              r"\(struct (?:sample_|fm_)?voice \*\)|offsetof\(struct (?:sample_|fm_)?voice\b|"
                                              r"\((?:const )?uint8_t \*\)\s*&?(?:sound->)?\w*(?:voice|player)\w*")
        counts["sound_layout"] += len(patterns["sound_layout"].findall(re.sub(r"/\*.*?\*/", "", header, flags=re.S)))
    if "sound_chips" in SOUND_KINDS:    # (counted apart: they are no part of the memory's model)
        kept = "|".join(re.findall(rf"^#define (\w+) +0x(?:{'|'.join(f'{port:02X}' for port in game_profile.SOUND_PROGRAM_PORTS)})u",
                                   header, re.M)) or "NONE"
        apart = {"sound_chips": re.compile(rf"\bsound_device_(?:read|write)8\(|\bport_out\((?!(?:{kept})\b)"),
                 "sound_time": re.compile(r"\bz80_(?:block|cycles)\(")}
        for path in sorted((source / "sound").glob("*.c")):
            code = re.sub(r"/\*.*?\*/", "", path.read_text(encoding="ascii", errors="replace"), flags=re.S)
            for kind, pattern in apart.items():
                counts[kind] += len(pattern.findall(code))
    numbers = re.compile(r"(?<!& )\b0x([0-9A-F]{4})u\b")
    written = sound_bus_routines(source, patterns["sound_bus"])
    for path in sorted((source / "sound").glob("*.c")):
        code = re.sub(r"/\*.*?\*/", "", path.read_text(encoding="ascii", errors="replace"), flags=re.S)
        for kind, pattern in patterns.items():
            if kind == "sound_bus":
                counts[kind] += len(pattern.findall("\n".join(without_routines(code.splitlines(), written)[0])))
            else:
                counts[kind] += len(pattern.findall(code))
        counts["sound_ram_addresses"] += sum(int(value, 16) >= 0xE000 for value in numbers.findall(code))
    return counts, list(patterns.values()), numbers


def sound_model_measure(source, patterns, numbers):
    """(functions of the sound program's C with none of its memory model's 'patterns' and shared RAM's numbers,
    functions, lines of code with none, lines of code in functions); the bus's accesses of SOUND_BUS_ROUTINES are
    none."""
    free_functions = functions = free_lines = lines = 0
    bus = re.compile(r"\bz80_(?:read|write)(?:8|16)\(")
    others = [pattern for pattern in patterns if pattern.pattern != bus.pattern]
    for path in sorted((source / "sound").glob("*.c")):
        text = path.read_text(encoding="ascii", errors="replace").splitlines()
        inside, touched = False, False
        for index, line in enumerate(text):
            if line.startswith(("/*", "   ", " *")):
                continue
            found = FUNCTION.match(line)
            if found and index + 1 < len(text) and text[index + 1] == "{":
                inside, touched = True, False
                checked = others if found.group(1) in SOUND_BUS_ROUTINES else patterns
                continue
            if not inside:
                continue
            if line == "}":
                functions += 1
                free_functions += not touched
                inside = False
                continue
            if line.strip() in ("", "{", "}"):
                continue
            lines += 1
            if any(pattern.search(line) for pattern in checked) \
                    or any(int(value, 16) >= 0xE000 for value in numbers.findall(line)):
                touched = True
            else:
                free_lines += 1
    return free_functions, functions, free_lines, lines


def model_measure(source, patterns):
    """(functions of the game's C with none of the memory model's 'patterns', functions, lines of code with
    none, lines of code in functions)."""
    free_functions = functions = free_lines = lines = 0
    start, end = memory.WORK_RAM
    numbers = re.compile(r"\b0x([0-9A-F]+)u\b")
    unused, left_out = frozenset(UNUSED_MODEL_ROUTINES) | frozenset(UNREACHED_CASE_ROUTINES), False
    for path in sorted(source.rglob("*.c")):
        if "sound" in path.relative_to(source).parts or is_apart(path, source):
            continue
        text = path.read_text(encoding="ascii", errors="replace").splitlines()
        inside, touched = False, False
        for index, line in enumerate(text):
            if line.startswith(("/*", "   ", " *")):
                continue
            if FUNCTION.match(line) and index + 1 < len(text) and text[index + 1] == "{":
                inside, touched = True, False
                left_out = FUNCTION.match(line).group(1) in unused    # (UNUSED_MODEL_ROUTINES', UNREACHED_CASE_ROUTINES')
                continue
            if not inside:
                continue
            if line == "}":
                functions += 1
                free_functions += not touched
                inside = False
                continue
            if line.strip() in ("", "{", "}"):
                continue
            lines += 1
            if not left_out and (any(pattern.search(line) for pattern in patterns.values())
                                 or any(start <= int(value, 16) < end for value in numbers.findall(line))):
                touched = True
            else:
                free_lines += 1
    return free_functions, functions, free_lines, lines


def main():
    arguments = sys.argv[1:]
    source = ROOT / "src"
    if "--src" in arguments:
        source = Path(arguments[arguments.index("--src") + 1]).resolve()
    sources = sorted(path for path in source.rglob("*.c") if not is_apart(path, source))    # (MEASURES_APART left out)
    apart_found = apart_places(source)
    built = built_value_lines(sources)    # (step 9, r9f: BUILT_VALUE_ROUTINES' lines)
    for name in sorted(set(BUILT_VALUE_ROUTINES) & set(NARROW_CARRY_ROUTINES)):    # (step 9, r9g: one reason a line)
        sys.exit(f"NARROW_CARRY_ROUTINES: {name} is in BUILT_VALUE_ROUTINES too")
    carried = built_value_lines(sources, NARROW_CARRY_ROUTINES, "NARROW_CARRY_ROUTINES")    # (step 9, r9g)
    for name in sorted(set(UNREACHED_PART_ROUTINES) & (set(BUILT_VALUE_ROUTINES) | set(NARROW_CARRY_ROUTINES))):
        sys.exit(f"UNREACHED_PART_ROUTINES: {name} is in BUILT_VALUE_ROUTINES or NARROW_CARRY_ROUTINES too")    # (r9h)
    unreached = built_value_lines(sources, UNREACHED_PART_ROUTINES, "UNREACHED_PART_ROUTINES")    # (step 9, r9h)
    counts = count(sources, built, carried, unreached)
    # the tables src/ram.h and src/sound/sound.h define over an address ("#define NAME ((const uint16_t
    # *)rom(NAME_ADDRESS))"): every use of one reads by the address, which the game has to read by name
    tables = []
    for header, function in ((source / "ram.h", "rom"), (source / "sound" / "sound.h", "sound_data_at")):
        if header.exists():
            tables += re.findall(r"^#define (\w+) \(\(const (?:struct )?\w+ \*\)\(?" + function + r"\(",
                                 header.read_text(encoding="ascii"), re.M)
    table_use = re.compile(r"\b(?:" + "|".join(tables) + r")\b") if tables else None
    if table_use:
        counts["rom_table_reads"] = sum(len(table_use.findall(path.read_text(encoding="ascii", errors="replace")))
                                        for path in sources)
    # the registers the whole program shares, globals of the C ("extern uint32_t r20, ..." in src/game.h and
    # src/sound/sound.h): the ones still named after the register
    registers = set()
    for header in (source / "game.h", source / "sound" / "sound.h"):
        if header.exists():
            for declaration in re.findall(r"^extern \w+ ([^;]*);", header.read_text(encoding="ascii"), re.M):
                registers |= {name.strip() for name in declaration.split(",") if re.fullmatch(r"r\d+", name.strip())}
    register_use = re.compile(r"\b(?:" + "|".join(sorted(registers)) + r")\b") if registers else None
    if register_use:
        counts["context_registers"] = sum(len(register_use.findall(path.read_text(encoding="ascii", errors="replace")))
                                          for path in sources)
    if UNNAMED_ADDRESSES.exists():
        counts["raw_rom_addresses"] = sum(1 for line in UNNAMED_ADDRESSES.read_text().splitlines()
                                          if line and not line.startswith("#"))
    # names made up of an address or an offset: in a comment, a description written before the thing got
    # its name; declared as a field no code reads, a name for bytes the code reaches some other way
    made_up = re.compile(r"\b(?:unk|rom|sub|var|field)_[0-9A-F]{2,6}\b")
    code_words = set()
    for path in sorted(path for path in source.rglob("*.[ch]") if not is_apart(path, source)):
        text = path.read_text(encoding="ascii", errors="replace")
        counts["made_up_names"] += sum(len(made_up.findall(comment)) for comment in re.findall(r"/\*.*?\*/", text, re.S))
        if path.suffix == ".c":
            code_words.update(re.findall(r"\w+", re.sub(r"/\*.*?\*/", "", text, flags=re.S)))
    for header in (source / "ram.h", source / "sound" / "sound.h"):
        if header.exists():
            counts["made_up_names"] += sum(name not in code_words for name in re.findall(
                r"^\s+\w+ (unk_[0-9A-F]{2,4})(?:\[[^]]*\])?;", header.read_text(encoding="ascii"), re.M))
    model, model_patterns = memory_model(source)
    counts.update(model)
    if SOUND_MODEL:
        sound, sound_patterns, sound_numbers = sound_model(source)
        counts.update(sound)
    measure = clean_measure(sources, [table_use] if table_use is not None else [], register_use,
                            apart=built | carried | unreached)    # (step 9, r9g, r9h: and their lists' lines)
    faithful = clean_measure(sources, [table_use] if table_use is not None else [], register_use, faithful=True,
                             apart=built | carried | unreached)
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
    if model_patterns:
        free = model_measure(source, model_patterns)
        print(f"out of the board's memory model: {free[0]} of {free[1]} functions of the game "
              f"({free[0] * 100 / max(free[1], 1):.1f}%), {free[2]} of {free[3]} lines of code "
              f"({free[2] * 100 / max(free[3], 1):.1f}%) with none of its {', '.join(MODEL)}")
    if SOUND_MODEL and sound_numbers is not None:
        free = sound_model_measure(source, sound_patterns, sound_numbers)
        print(f"out of the sound board's memory model: {free[0]} of {free[1]} functions of the sound program "
              f"({free[0] * 100 / max(free[1], 1):.1f}%), {free[2]} of {free[3]} lines of code "
              f"({free[2] * 100 / max(free[3], 1):.1f}%) with none of its "
              f"{', '.join(kind for kind in SOUND_KINDS if kind not in ('sound_chips', 'sound_time'))}")
        for name, why in sorted(SOUND_BUS_ROUTINES.items()):
            print(f"  the bus as written in {name}: {why}")
    for place, files, lines, why in apart_found:
        print(f"left out of the measures: {place} ({files} files, {lines} lines): {why}")
    for name, (variables, why) in sorted(BUILT_VALUE_ROUTINES.items()):    # (step 9, r9f)
        print(f"built a bit or a byte at a time in {name} ({', '.join(variables)}): {why}")
    for name, (variables, why) in sorted(NARROW_CARRY_ROUTINES.items()):    # (step 9, r9g)
        print(f"the original's narrow arithmetic carrying in {name} ({', '.join(variables)}): {why}")
    for name, (variables, why) in sorted(UNREACHED_PART_ROUTINES.items()):    # (step 9, r9h)
        print(f"a kept part the game's values never reach in {name} ({', '.join(variables)}): {why}")
    if "--files" in arguments:
        print()
        print(f"{'rom_reads':>9s} {'rom_names':>9s}")
        for path in sources:
            found = count([path])
            if found["rom_reads"] or found["rom_names"]:
                print(f"{found['rom_reads']:9d} {found['rom_names']:9d}  {path.relative_to(source).as_posix()}")
    if "--save" in arguments and source == ROOT / "src":
        BASELINE.write_text("# KIND COUNT: tools/noise_report.py --save writes it\n" +
                            "".join(f"{kind} {value}\n" for kind, value in counts.items()), encoding="ascii")
        print(f"saved in {BASELINE.relative_to(ROOT)}")
    if rose:
        print("went up: " + ", ".join(rose))
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
