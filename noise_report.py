"""
Name:        noise_report.py
Description: counts what is left of the CPU and of the decompiler in the C (src/, src/sound/) and compares it
             with the counts last saved
Version:     0.1.0
Created:     17-10-2026
Modified:    30-12-2026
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
measures (mixed_partial_writes). Memory reached through an address the code works out is faithful only in
the routines the game's profile lists as working on memory by its address, whatever is there
(game_profile.MEMORY_ROUTINES: a memory test, a checksum, a copy), each with why. The README explains
each of those.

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
UNNAMED_ADDRESSES = ROOT / "build" / "decompile" / "unnamed_addresses.txt"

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


    "context_registers": ("uses of the registers the C keeps as globals, still named after them (src/game.h)", None),
    "var_fields": ("object fields without a name (var_XX)", re.compile(r"\bvar_[0-9A-F]{2}\b")),
    "mem_access": ("memory reached through a computed address (mem_read/mem_write, byte_at/word_at, put_byte/put_word)",
                   re.compile(r"\b(?:mem_(?:read|write)\d+|(?:byte|word)_at|put_(?:byte|word))\(")),
    "wide_access": ("several fields read or written at once (AS/AT, ACROSS16), a table read at another width (TABLE16)",
                    re.compile(r"\b(?:A[ST]|ACROSS|TABLE)\d+\(")),
    "copy_backs": ("results written back again before an early return (*p_x = x; return;)", None),
    "invalid_jump": ("jumps through a table with an index it does not have", re.compile(r"\binvalid_jump\(")),
    "unknown_code": ("calls to code the analysis does not know", re.compile(r"\bunknown_code\(")),
    "raw_rom_addresses": ("ROM addresses printed as numbers (build/decompile/unnamed_addresses.txt)", None),
    "uncommented": ("functions without a comment above them", None),
    "rom_reads": ("data read through an address (DATA8/16/32, data_at(), ROM8/16/32, rom(), SOUND_ROM8/16, "
                  "sound_rom_at)",
                  re.compile(r"\b(?:DATA(?:8|16|32)S?|data_at|ROM(?:8|16|32)S?|SOUND_ROM(?:8|16)|rom|sound_rom_at)\(")),
    "rom_table_reads": ("reads of a table the C names over an address (src/ram.h: rom(...); src/sound/sound.h: "
                        "sound_rom_at(...))", None),
    "board_replaced": ("functions the board puts its own in place of (BOARD_ORIGINAL, runtime/replaced.txt)", None),
    "address_names": ("functions, data and tables named after their address by the tools, not by what they are "
                      "(animations_02D8A6, unreached_0046A2; the profile's ADDRESS_NAMES)", None),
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
    "board_places": "reads and writes of the board's memory at a place the code works out, by what is there (the profile's "
                    "BOARD_PLACES: put_tile...)",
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
OFFSET_SWITCH = re.compile(r"\bswitch \(\(int(?:8|16)_t\).*<< \d+u?\)*$")
ONLY_CALL = re.compile(r"\t(?:return )?\w+\((.*)\);")
SHIFT_CHAIN = re.compile(r"<< \d+u?\) << \d|>> \d+u?\) >> \d")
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


def count(paths):
    counts = {kind: 0 for kind in list(KINDS) + list(INFORMATION)}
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
                counts["functions"] += 1
                if not lines[index - 1].endswith("*/"):
                    counts["uncommented"] += 1
                if re.fullmatch(r"(?:sub|func)_[0-9A-F]{6}|sound_[0-9A-F]{4}", found.group(1)):
                    counts["sub_functions"] += 1
                if found.group(1) == "BOARD_ORIGINAL":
                    counts["board_replaced"] += 1
                named = re.findall(rf"(?<!\w)((?:p_)?{CPU_REGISTER}(?:_\d+)?)(?=[,)]|$)", found.group(2))
                counts["register_names"] += len(named)
                # (the function's names after a register or a flag and its lines, for PASSED_VALUES at its end)
                current = {"register_names": list(named), "flag_variables": [], "body": [],
                           "arguments": [name for name in re.findall(r"(\w+)\)?(?=,|$)", found.group(2)) if name != "void"],
                           "variables": set(re.findall(r"(\w+)(?=,|\)*$)", found.group(2)))}
                if z80:
                    counts["register_names"] += len(re.findall(rf"(?<!\w)(?:p_)?{Z80_REGISTER}(?=[,)]|$)",
                                                               found.group(2)))
                continue
            if not in_function:
                continue
            if line == "}":
                called = ONLY_CALL.fullmatch(current["body"][1]) if len(current["body"]) == 2 else None
                counts["only_calls"] += called is not None and called[1] == ", ".join(current["arguments"])
                in_function = False    # (what follows a function's end, a table of data, is no code of it)
                if PASSED_VALUES and not z80:
                    for kind, passed in (("register_names", "passed_registers"), ("flag_variables", "passed_flags")):
                        for name in current[kind]:
                            if only_passed(name, current["body"]):
                                counts[kind] -= 1
                                counts[passed] += 1
                continue
            current["body"].append(line)
            if re.match(r"^\t(?:uint\d+_t|int\d+_t|struct \w+) \*?\w+ = ", line):
                current["variables"] |= set(re.findall(r"(\w+) = ", line))
            copied = COPY.match(line)
            if copied and copied[1] in current["variables"] \
                    and (copied[2] in current["variables"] or copied[2].endswith("_ADDRESS")):
                counts["copies"] += 1
            for kind, (_, pattern) in KINDS.items():
                if pattern is not None and not (kind == "code_switches" and CODE_CASE is not None):
                    counts[kind] += len(pattern.findall(line))
            if CODE_CASE is not None:
                if line.lstrip().startswith("switch ("):
                    switch_counted = False
                elif CODE_CASE.search(line) and not switch_counted:
                    counts["code_switches"] += 1    # (a switch, by its first case)
                    switch_counted = True
            if re.match(r"^\t(?:uint\d+_t|int\d+_t|struct \w+) \*?\w+ = ", line):
                declared = re.findall(rf"\b({CPU_REGISTER}(?:_\d+)?) = ", line)
                counts["register_names"] += len(declared)
                flags = re.findall(rf"\b({FLAG_NAME}) = ", line)
                counts["flag_variables"] += len(flags)
                current["register_names"] += declared
                current["flag_variables"] += flags
                if z80:
                    counts["register_names"] += len(re.findall(rf"\b{Z80_REGISTER} = ", line))
                counts["temp_names"] += len(re.findall(r"\bt\d+ = ", line))
                counts["stack_names"] += len(re.findall(STACK_SLOT, line))
            if CONTROL and line.startswith(CONTROL):
                counts["control_variables"] += 1
            if COPY_BACK.match(line) and not COPY_BACK.match(lines[index - 1]):
                # a run of results written back: counted when a return follows it (a way out before the
                # end, which writes them again), not at the end of the function, where they are written once
                end = index
                while end < len(lines) and COPY_BACK.match(lines[end]):
                    end += 1
                if end < len(lines) and lines[end].strip().startswith("return"):
                    counts["copy_backs"] += end - index
            counts["casts"] += len(re.findall(r"\((?:u?int\d+_t)\)", line))
            counts["offset_switches"] += bool(OFFSET_SWITCH.search(line))
            counts["shift_chains"] += bool(SHIFT_CHAIN.search(line))
            counts["partial_writes"] += len(PARTIAL_WRITE.findall(line)) + len(BYTE_WRITE.findall(line))
            if PARTIAL_WRITE.search(line) and not in_place(line):
                counts["mixed_partial_writes"] += 1
            counts["board_places"] += len(BOARD_PLACE.findall(line))
            counts["block_operations"] += len(BLOCK_OPERATION.findall(line))
            counts["board_registers"] += len(re.findall(r"\bio_(?:read|write)\d+\(", line))
            counts["address_uses"] += len(re.findall(r"\w_ADDRESS\b", line))
            counts["addresses_taken"] += len(re.findall(r"\bADDRESS\(", line))
    return counts


BOARD_PLACE = re.compile(r"\b(?:" + "|".join(sorted(name for names in getattr(game_profile, "BOARD_PLACES", {}).values()
                                                     for name in names.values()) or ["(?!)"]) + r")\(")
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


def main():
    arguments = sys.argv[1:]
    source = ROOT / "src"
    if "--src" in arguments:
        source = Path(arguments[arguments.index("--src") + 1]).resolve()
    # (board/: the functions only the original's board needs, kept for reading, no part of the program: board_calls.py)
    sources = sorted(path for path in source.rglob("*.c") if path.relative_to(source).parts[0] != "board")
    counts = count(sources)
    # the tables src/ram.h and src/sound/sound.h define over an address ("#define NAME ((const uint16_t
    # *)rom(NAME_ADDRESS))"): every use of one reads by the address, which the game has to read by name
    tables = []
    for header, function in ((source / "ram.h", "rom"), (source / "sound" / "sound.h", "sound_rom_at")):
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
