# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        decompile.py
Description: decompiles a 68000 program into readable C, one C function per original function
Version:     0.6.7
Created:     29-10-2026
Modified:    26-12-2026
Author:      Sebastian Toyos

Usage: python tools/decompile.py [rom folder or .zip] [--check] [--stacks] [--checks] [--trace] [--out DIR]
                                 [--symbols FILE] [--variables FILE] [--threads N]
       (the core's decompile.py runs this when the game's profile says DECOMPILER = "m68000.decompile")
  --check     build every function's IR and report what does not lift, without writing anything
  --stacks    only follow the stack (ASSEMBLY_STACKS): which functions keep it in memory and what each leaves on it,
              which leave their caller and which look at left_caller, without writing anything (stack_report.py);
              1 when there is something the C cannot say
  --checks    a jump through a table with an index the table does not have stops the program (invalid_jump)
  --trace     every function and block reports itself when it runs (game_trace, runtime/src/game_program.c: the
              last ones are shown when the program stops)
  --out       where to write the C (src/ by default)
  --symbols   the names to use instead of symbols.txt
  --variables also list every function's local variables and the instructions that write them
  --threads   solve what the functions read and write them in N threads (decompiler/threads.py: the same C as with
              one; a Python without the GIL runs them at once)

The program goes through the decompiler the V60 and Z80 programs go through (decompiler/), with the 68000's
profile (decompiler/cpu.py): m68000/function.py splits it into functions from the static analysis (symbols.txt,
no traces) and lifts them, the passes work out what each function takes and hands back, and m68000/emit.py writes
them. It writes src/: game.h (prototypes, file by file, and the addresses of the code the program keeps as
values), ram.h (the variables, the tables, the board's registers), the functions' files (symbols.txt's file lines
lay them out; game_NN.c without them) and table.c (the code the board runs by address: the vectors' handlers,
the reset; the registry of the tables the game loads by name). Beside the build, in build/decompile/: index.txt
(where each function is, its callers and callees).

The functions the board puts its own in place of (runtime/replaced.txt, a name a line: the boot's ROM test, which
sums chips the game does not have) are written as BOARD_ORIGINAL(name), and declared both ways in game.h; a port's
console build's (console/replaced.txt, where a port has one) as CONSOLE_ORIGINAL(name), the same way.
"""
import copy
import dataclasses
import re
import textwrap
import sys
import time
from collections import Counter
from pathlib import Path

import game_profile  # noqa: E402  (the game's: its root, its ROM set, its settings)
import disassemble  # noqa: E402
from decompile import call_results, fewer_controls, fewer_write_backs, grouped_prototypes  # noqa: E402
from decompile import replaced_functions, source_files, twin, write_sources, write_variables  # noqa: E402
from decompile import write_backs  # noqa: E402
import decompile as driver  # noqa: E402  (its in_threads)
from decompile import name_params_by_use  # noqa: E402
from decompiler import carried  # noqa: E402
from decompiler import cleanup  # noqa: E402
from decompiler import conditions  # noqa: E402
from decompiler import constant_params  # noqa: E402
from decompiler import cpu  # noqa: E402
from decompiler import dataflow  # noqa: E402
from decompiler import emit as decompiler_emit  # noqa: E402
from decompiler import expressions  # noqa: E402
from decompiler import half_swaps  # noqa: E402
from decompiler import register_values  # noqa: E402
from decompiler import knownbits  # noqa: E402
from decompiler import pointers  # noqa: E402
from decompiler import threads  # noqa: E402
from decompiler import preserved  # noqa: E402
from decompiler import signatures  # noqa: E402
from decompiler import stack  # noqa: E402
from decompiler import structure  # noqa: E402
from decompiler import variables  # noqa: E402
from decompiler.gotos import GotoError  # noqa: E402
from v60 import ir  # noqa: E402

from . import analysis  # noqa: E402
from . import emit  # noqa: E402
from . import flow_cache  # noqa: E402
from . import function as functions  # noqa: E402
from . import lift  # noqa: E402
from . import stack_report  # noqa: E402

ROOT = game_profile.ROOT
# (a game of several programs says each one's names, C, reports and assets' layout; the usual places by default)
SYMBOLS = getattr(game_profile, "SYMBOLS", ROOT / "symbols.txt")
SOURCE = getattr(game_profile, "SOURCE", ROOT / "src")
REPORTS = getattr(game_profile, "DECOMPILE_REPORTS", ROOT / "build" / "decompile")
LAYOUT = getattr(game_profile, "DATA_LAYOUT", ROOT / "assets" / "data" / "layout.txt")
CREATED = getattr(game_profile, "DECOMPILED", "29-10-2026")    # when src/ was first written
IDENTIFIER = re.compile(r"[A-Za-z_][A-Za-z0-9_]*\Z")
REGISTERS = {name: index for index, name in cpu.M68000.register_names.items()}    # param and local lines
INTERRUPT_VECTORS = range(25, 32)    # the autovectors: the board's interrupts
# names the runtime the decompiled code includes already uses (game/support.h, m68000/ops.h)
TAKEN = {"frame_wait", "take_interrupts", "write_status", "return_from_exception", "stop", "reset_devices",
         "game_code", "game_code_count", "game_entry", "game_tables", "game_table_count", "invalid_jump", "breakpoint", "main",
         "mem_read8", "mem_read16", "mem_read32", "mem_write8", "mem_write16", "mem_write32", "ram", "data_at"}


def configure():
    """The 68000's profile, and the program's own: no registers it keeps for the whole program, no handler slots;
    a read of a device that does something when read (the profile's EFFECT_READ_AREAS) stays even where its value
    goes unused"""
    cpu.use(cpu.M68000)
    decompiler_emit.load_control_names(SYMBOLS)
    decompiler_emit.PLAIN_NUMBERS = frozenset(getattr(game_profile, "PLAIN_NUMBERS", ()))
    flow_cache.install()    # (dataflow.Program.solve keeps what it settles between runs: m68000/flow_cache.py)
    areas = list(getattr(game_profile, "EFFECT_READ_AREAS", ()))
    cleanup.EFFECT_READS = lambda address: any(start <= (address & 0xFFFFFF) < end for start, end in areas)
    signatures.CONTEXT = ()
    signatures.SCRATCH_CONTEXT = {}
    signatures.CONSTANT = {}
    signatures.INITIAL = {}
    dataflow.HANDLER_SLOTS = ()
    dataflow.WORKLIST = True
    # (the profile's PASSES_BY_PART, off by default: what a function reads to hand back a register, part by part)
    dataflow.PASSES_BY_PART = getattr(game_profile, "PASSES_BY_PART", False)
    # (and SHARED_SAVES: "move.l A5, -(A7)" sets the flags from what it saves, and is a save all the same)
    preserved.SHARED_SAVES = getattr(game_profile, "SHARED_SAVES", False)
    # (and UNCHANGED_PARTS: "bset #7, D7" writes D7's low byte only)
    dataflow.UNCHANGED_PARTS = getattr(game_profile, "UNCHANGED_PARTS", False)
    # (and NARROW_OUTPUTS: what a function hands back is what its callers read once everything is known)
    dataflow.NARROW_OUTPUTS = getattr(game_profile, "NARROW_OUTPUTS", False)
    # (and LEAST_OUTPUTS: nor what functions only hand back to each other, with no caller that reads it)
    dataflow.LEAST_OUTPUTS = getattr(game_profile, "LEAST_OUTPUTS", False)
    # (and FLAG_OUTCOMES: a function that answers in the zero flag hands back what it found only with one answer)
    dataflow.FLAG_OUTCOMES = getattr(game_profile, "FLAG_OUTCOMES", False)
    # (and UNREAD_RESULTS and ANSWERED_RESULTS, none by default, {address: "d0 d2 a4"}: what reading the program found of the
    # registers a function leaves; and RETURNED_RESULTS, {a function's address: the register it returns, "d4", of the
    # several it hands back, the others through pointers})
    for name in ("UNREAD_RESULTS", "ANSWERED_RESULTS"):
        setattr(dataflow, name, {address: tuple(REGISTERS[register] for register in registers.split())
                                 for address, registers in getattr(game_profile, name, {}).items()})
    decompiler_emit.RETURNED_RESULTS = {address: ("r", REGISTERS[register])
                                        for address, register in getattr(game_profile, "RETURNED_RESULTS", {}).items()}
    # (and OFFSET_TABLES: a jump through a table of how far each routine is, on the index the table is read with; and
    # PLAIN_SWITCHES: a switch on an address the C reads in one place is on it, with no variable for it)
    decompiler_emit.OFFSET_TABLES = getattr(game_profile, "OFFSET_TABLES", False)
    decompiler_emit.PLAIN_SWITCHES = getattr(game_profile, "PLAIN_SWITCHES", False)
    # (and CHOSEN_IN_ORDER: a web symbols.txt names twice takes the name of its definition first in the program)
    variables.CHOSEN_IN_ORDER = getattr(game_profile, "CHOSEN_IN_ORDER", False)
    # (and JOIN_KEPT_PARTS: a part written into a register whose rest is read afterwards is the same variable)
    variables.JOIN_KEPT_PARTS = getattr(game_profile, "JOIN_KEPT_PARTS", False)
    expressions.PARTIAL_WRITES_STAY = variables.JOIN_KEPT_PARTS    # (and stays a statement: x = (x & ~0xFFu) | y)
    # (and STRUCTURE_BIGGER_COPIES, off: (TAIL_COPY, REGION_COPY, WAY_OUT_BLOCKS) more, tried where the usual and the larger
    # copies leave a jump a block cannot write, the function growing by STRUCTURE_BIGGER_GROWTH statements at most)
    # (and NESTED_LOOP_ENTRIES, off: a loop entered at two places is split inside another loop too)
    structure.NESTED_LOOP_ENTRIES = getattr(game_profile, "NESTED_LOOP_ENTRIES", False)
    structure.BIGGER_COPIES = tuple(tuple(copies) for copies in getattr(game_profile, "STRUCTURE_BIGGER_COPIES", ()))
    structure.BIGGER_GROWTH = getattr(game_profile, "STRUCTURE_BIGGER_GROWTH", structure.LARGER_GROWTH)
    knownbits.SIGN_EXTENSIONS = True
    decompiler_emit.WIDENED_INDEXES = True
    if ASSEMBLY_STACKS:
        # (the stack of the functions the slots cannot follow in memory, through memory_sp, a global the whole
        # program shares, which starts where the reset vector puts the stack: load_program; and left_caller,
        # set where a function returns past its caller)
        profile = cpu.M68000
        added = {stack.MEMORY_SP: "memory_sp", stack.LEFT_CALLER: "left_caller"}
        cpu.use(dataclasses.replace(profile, registers=profile.registers + tuple(added),
                                    register_bits={**profile.register_bits, **{index: 32 for index in added}},
                                    register_names={**profile.register_names, **added},
                                    variable_names={**profile.variable_names, **added}))
        # (and what some functions read of their callers' stack: STACK_ARGUMENTS)
        given = {number: name for name, number in functions.STACK_ARGUMENT_REGISTERS.items()}
        profile = cpu.current
        cpu.use(dataclasses.replace(profile, registers=profile.registers + tuple(sorted(given)),
                                    register_bits={**profile.register_bits, **{index: 32 for index in given}},
                                    register_names={**profile.register_names, **given},
                                    variable_names={**profile.variable_names, **given}))
        stack.IMPLICIT_RETURN_ADDRESS = True
        signatures.CONTEXT = (stack.MEMORY_SP,)


# the profile's ASSEMBLY_STACKS, off by default (m68000/function.py): the stack of the functions the slots cannot follow
# stays in memory, and so does that of their callers when one reaches into its caller's (decompiler/stack.py)
ASSEMBLY_STACKS = functions.ASSEMBLY_STACKS


# the profile's CARRIED_REGISTERS, off by default: what the registers carry from one function to a later one that no
# call links to it (decompiler/carried.py) is in global variables, part by part, the rest in locals and parameters
CARRIED = getattr(game_profile, "CARRIED_REGISTERS", False)
# the profile's CARRIED_PUT_BACK, off by default: a function that puts back a register (its push and pop) while what it
# runs changes the global the register's carried parts are in keeps a copy of the global, put back on every way out of
# the function (decompiler/carried.py, put_back_copies). Without it carry() lists such functions and stops; with it,
# only for those a copy cannot be written for
CARRIED_PUT_BACK = getattr(game_profile, "CARRIED_PUT_BACK", False)
# the profile's CARRIED_HANDLER_READS, off by default (it does nothing without CARRIED_REGISTERS): what the interrupts'
# handlers read of the registers of the code they interrupt is live wherever an interrupt may come, so that the last
# value the code leaves there, which nothing else may read, gets to the global they read it from (Sunset Riders' D5,
# which the job that clears the screen, 05ABA4, leaves as its rows' width: 001EF2 draws with the font its low byte
# picks, 009042). The parts they read are worked out (decompiler/dataflow.py, handler_registers)
CARRIED_HANDLER_READS = getattr(game_profile, "CARRIED_HANDLER_READS", False)
# the profile's HANDLER_WRAPPERS, off by default: a vector's handler that takes parameters (Sunset Riders' TRAP #2 and
# #3, 001EA4 and 001EBC, which start the game again at 001150 with the registers as they are, while what the registers
# carry is still the functions' parameters: a round without CARRIED_REGISTERS) is in table.c through a function that
# gives it 0 for each, as the reset code gives 001150 its own. Without it such a handler stops the decompiler
HANDLER_WRAPPERS = getattr(game_profile, "HANDLER_WRAPPERS", False)
# the virtual registers that hold the carried parts: VIRTUAL_BASE + the register (past the V60's numbers the
# decompiler knows: R20 and R23 are OutRunners' context registers, R26-R33 its string moves and stack)
VIRTUAL_BASE = 40
# and those of what a function hands from routine to routine ("register a5 NAME FUNCTION": the object loop), one after
# another from here, past the virtual registers of what the frame carries
SEEDED_BASE = 56
# the profile's CARRIED_PART_GLOBALS, off by default (nothing without CARRIED_REGISTERS): each part of a register that
# the code carries (its low byte, the byte above it, its high word: decompiler/dataflow.py's PARTS) is a global of its
# own, in place of one global for the whole register, so that a write of one part keeps nothing of the others in it
# (Sunset Riders' "r46 = (r46 & ~0xFFFFu) | d6", D6's low word put in the global that holds its high word too, is
# "r82 = d6"), and a part no code carries has none. True: every carried part its own global; or {register: groups of
# its parts that share one} ({"d1": ((0, 1),)}: D1's low word, which the code reads and writes as a word, one global;
# a byte written alone there keeps the other), the parts it does not name each its own; or "auto": for each register
# the cut that leaves the C the fewest writes keeping part of a global or putting one value in two, and reads joining
# two (part_layout_cost, by what each write and read of the register does with its parts): whole, 0-15 and 16-31,
# 0-7 and 8-31, or the three parts, written in build/decompile/carried_parts.txt with what each costs
CARRIED_PART_GLOBALS = getattr(game_profile, "CARRIED_PART_GLOBALS", False)
if isinstance(CARRIED_PART_GLOBALS, str) and CARRIED_PART_GLOBALS != "auto":
    raise SystemExit(f"CARRIED_PART_GLOBALS: '{CARRIED_PART_GLOBALS}' is no layout: True, \"auto\" or {{register: groups}}")
PARTS_REPORT = "carried_parts.txt"
# their virtual registers: PART_BASE + 3 times the register + the first part of the global (D6's low byte is r82, its
# high word r84), VIRTUAL_BASE + the register where one global holds all its carried parts, and those of what a
# function hands from routine to routine one after another from SEEDED_PART_BASE
PART_BASE = 64
SEEDED_PART_BASE = PART_BASE + 3 * 15
# {virtual register: (register, group, its parts)} of the part globals (carry(), with CARRIED_PART_GLOBALS)
PART_GLOBALS = {}
PART_BITS = {(0,): "0-7", (1,): "8-15", (2,): "16-31", (0, 1): "0-15", (1, 2): "8-31", (0, 1, 2): "0-31"}


def part_groups(index, parts):
    """The globals of the carried 'parts' of register 'index' (CARRIED_PART_GLOBALS): [its parts, in order]"""
    shared = CARRIED_PART_GLOBALS.get(cpu.M68000.register_names[index], ()) \
        if isinstance(CARRIED_PART_GLOBALS, dict) else ()
    groups = []
    for group in shared:
        # (of the parts a group names, those carried: each its own where they are not next to each other)
        found = tuple(sorted(set(group) & set(parts)))
        groups += [found] if found in PART_BITS else [(part,) for part in found]
    alone = sorted(set(parts) - {part for group in groups for part in group})
    return sorted(groups + [(part,) for part in alone])


def part_layouts(parts):
    """The ways the carried 'parts' of a register can share globals: [[the groups, each of parts next to each
    other]], the one global for all of them first where there is one"""
    found = [[]]
    for part in sorted(parts):
        grown = []
        for layout in found:
            if layout and layout[-1][-1] == part - 1:
                grown.append(layout[:-1] + [layout[-1] + (part,)])
            grown.append(layout + [(part,)])
        found = grown
    return found


def part_layout_cost(layout, forms, whole=False):
    """What a 'layout' of a register's globals (part_layouts) costs the C, by what the code does with them ('forms',
    carried.Analysis.part_forms): (the writes that keep part of a global, "r82 = (r82 & ~0xFFu) | x", or put one value
    in more than one, "r76 = d4; r77 = d4;", the reads that join more than one, "(r67 & 0xFFu) | (r68 & 0xFF00u)").
    'whole': one global for the whole register, as without CARRIED_PART_GLOBALS (a write keeps part of it unless it
    writes the whole register, and no read joins)"""
    writes, reads = forms
    of = {part: number for number, group in enumerate(layout) for part in group}
    keeping = joined = 0
    for (parts, written), count in writes.items():
        if whole:
            keeping += count if len(written) < len(dataflow.PARTS) else 0
            continue
        touched = {of[part] for part in parts if part in of}
        if len(touched) > 1 or any(set(layout[number]) - written for number in touched):
            keeping += count
    if not whole:
        for parts, count in reads.items():
            if len({of[part] for part in parts if part in of}) > 1:
                joined += count
    return keeping, joined


def part_auto(analysis, carried_groups):
    """CARRIED_PART_GLOBALS "auto": {(register, group): the layout of its globals that costs the C least
    (part_layout_cost, its writes and reads together; of those that cost the same, the one of fewer globals)}, and the
    report of what each costs"""
    forms = analysis.part_forms()
    chosen = {}
    lines = ["Each carried register's globals (CARRIED_PART_GLOBALS \"auto\"): its carried parts, what its writes and "
             "reads do with them, and what each way of cutting it costs the C:",
             "the writes that keep part of a global or put one value in more than one, the reads that join more than "
             "one; the least is chosen, of those that cost the same the one of fewer globals.",
             "\"today\": one global for the whole register, as without CARRIED_PART_GLOBALS.", ""]

    def bits(parts):
        return "+".join(PART_BITS[(part,)] for part in sorted(parts)) or "-"

    def cut(layout):
        return " ".join(PART_BITS[group] for group in layout)
    for (index, group), parts in sorted(carried_groups.items(), key=lambda item: (item[0][1] is not None,
                                                                                 item[0][1] or 0, item[0][0])):
        found = forms.get((index, group), ({}, {}))
        costs = [(sum(part_layout_cost(layout, found)), len(layout), number, layout)
                 for number, layout in enumerate(part_layouts(parts))]
        _, _, _, best = min(costs)
        chosen[(index, group)] = best
        name = cpu.M68000.register_names[index] + ("" if group is None else f" ({group:06X})")
        writes, reads = found
        keeping, joined = part_layout_cost([tuple(sorted(parts))], found, whole=True)
        lines.append(f"{name}: carried {bits(parts)}; {sum(writes.values())} writes, {sum(reads.values())} reads; "
                     f"chosen: {cut(best)}")
        lines.append(f"    {'today':20} {keeping + joined:6}  ({keeping} keeping writes, {joined} joined reads)")
        for each, _, _, layout in sorted(costs, key=lambda item: item[2]):
            keeping, joined = part_layout_cost(layout, found)
            lines.append(f"    {cut(layout):20} {each:6}  ({keeping} keeping writes, {joined} joined reads)"
                         + ("   <- chosen" if layout == best else ""))
        lines.append("    writes (parts put in the global, of the parts written): " + ", ".join(
            f"{bits(parts)} of {bits(written)} {count}" for (parts, written), count
            in sorted(writes.items(), key=lambda item: -item[1])))
        lines.append("    reads (parts read of the global): " + ", ".join(
            f"{bits(parts)} {count}" for parts, count in sorted(reads.items(), key=lambda item: -item[1])))
    REPORTS.mkdir(parents=True, exist_ok=True)
    (REPORTS / PARTS_REPORT).write_text("\n".join(lines) + "\n", encoding="ascii")
    print("parts:      " + ", ".join(
        f"{cpu.M68000.register_names[index]}{'' if group is None else f' ({group:06X})'} {cut(layout)}"
        for (index, group), layout in sorted(chosen.items(), key=lambda item: (item[0][1] is not None,
                                                                              item[0][1] or 0, item[0][0])))
          + f" ({(REPORTS / PARTS_REPORT).relative_to(ROOT).as_posix()})")
    return chosen


def part_virtual(carried_groups, chosen=None):
    """{(register, group, part): its virtual register} of the carried parts (CARRIED_PART_GLOBALS), and PART_GLOBALS.
    'chosen': {(register, group): its layout} (part_auto), in place of the profile's"""
    if isinstance(CARRIED_PART_GLOBALS, dict):
        named = {name for index, name in cpu.M68000.register_names.items() if index < 15}
        for name, groups in CARRIED_PART_GLOBALS.items():
            parts = [part for group in groups for part in group]
            if name not in named or any(part not in (0, 1, 2) for part in parts) or len(parts) != len(set(parts)) \
                    or any(tuple(sorted(group)) not in PART_BITS for group in groups):
                raise SystemExit(f"CARRIED_PART_GLOBALS: {name}: {groups} is no register's parts, next to each other "
                                 "and each in one group")
    virtual = {}
    PART_GLOBALS.clear()
    seeded = SEEDED_PART_BASE
    for (index, group), parts in sorted(carried_groups.items(), key=lambda item: (item[0][1] is not None,
                                                                                 item[0][1] or 0, item[0][0])):
        layout = chosen[(index, group)] if chosen is not None else part_groups(index, parts)
        for together in layout:
            if group is None and len(layout) == 1:
                # (one global for all the register's carried parts keeps the register's number, as without the option)
                number = VIRTUAL_BASE + index
            elif group is None:
                number = PART_BASE + 3 * index + together[0]
            else:
                number, seeded = seeded, seeded + 1
            PART_GLOBALS[number] = (index, group, together)
            for part in together:
                virtual[(index, group, part)] = number
    return virtual


def part_text(number):
    """What a part global holds, for a comment by it in game.h: "d6, bits 16-31", "d4, all\""""
    index, _, parts = PART_GLOBALS[number]
    return f"{cpu.M68000.register_names[index]}, " + ("all" if parts == (0, 1, 2) else f"bits {PART_BITS[parts]}")


def part_name(name, number):
    """The name symbols.txt gives a register's global ('name', "register d6 NAME"), for the global of some of its
    parts ('number'): with the bits it holds after it where the register has more than one ("name_16_31")"""
    index, group, parts = PART_GLOBALS[number]
    if sum(other[:2] == (index, group) for other in PART_GLOBALS.values()) < 2:
        return name
    return f"{name}_{PART_BITS[parts].replace('-', '_')}"


def load_program(source):
    image = game_profile.rom.build_program(game_profile.rom.load_set(source))
    program = functions.Program(image, analysis.load_symbols(SYMBOLS))
    if ASSEMBLY_STACKS:
        signatures.INITIAL = {stack.MEMORY_SP: program.mem.r32(0)}    # (the reset vector's stack)
    return program


# the profile's HALF_SWAPS, off by default: "swap D3", a use of its low word, "swap D3" is a use of D3's high word
# (decompiler/half_swaps.py)
HALF_SWAPS = getattr(game_profile, "HALF_SWAPS", False)
# the profile's LATE_STEPS and OWN_VALUES, both off by default: a pointer's steps through a record as one at the end of the
# block, and a value a register takes read from the register (decompiler/register_values.py)
LATE_STEPS = getattr(game_profile, "LATE_STEPS", False)


# the profile's FIXED_REGISTERS, none by default: {address register: the address it holds}, of a program that sets it once
# as it starts and never again (its chips' base, kept at hand): what reads it reads the address
FIXED_REGISTERS = getattr(game_profile, "FIXED_REGISTERS", {})


def fix_registers(function):
    """The profile's FIXED_REGISTERS in 'function', in place. Stops at a write that is neither the address nor a pop"""
    values = {ir.Reg(8 + int(name[1])): ir.const(value) for name, value in FIXED_REGISTERS.items()}
    for block in function.blocks.values():
        for statement in block.statements + [block.end]:
            if isinstance(statement, ir.SetReg) and ir.Reg(statement.index) in values \
                    and statement.value != values[ir.Reg(statement.index)] \
                    and not isinstance(statement.value, (ir.Load, ir.Temp)):
                raise SystemExit(f"FIXED_REGISTERS: {function.entry:06X} writes A{statement.index - 8}: {statement.value}")
            ir.map_statement(statement, values.get)


def build_functions(program):
    builder = functions.Builder(program)
    built = {}
    failures = []
    for entry in sorted(program.entries):
        try:
            built[entry] = builder.build(entry)
            if FIXED_REGISTERS:
                fix_registers(built[entry])
            if HALF_SWAPS:
                # (any call, and any effect, may write any register: a pair does not go across one)
                half_swaps.settle(built[entry], lambda statement: range(16))
        except lift.Unsupported as problem:
            failures.append((entry, str(problem)))
    return built, failures


def interrupt_handlers(program):
    return sorted({program.handlers[vector - 1] for vector in INTERRUPT_VECTORS})


def open_entries(program, built):
    """The functions nothing reaches: no call, tail call or switch leads to them, and no vector"""
    reached = set(program.handlers)
    for function in built.values():
        for block in function.blocks.values():
            for statement in block.statements + [block.end]:
                if isinstance(statement, ir.Call):
                    reached |= {statement.target} if statement.target is not None else set(statement.choices)
                elif isinstance(statement, ir.TailCall):
                    reached.add(statement.target)
    return {entry for entry in built if entry not in reached}


def declared_results(program, open_entries):
    entries = {name: entry for entry, name in program.names.items()}
    found = {}
    for function_name, register in disassemble.load_names(SYMBOLS, REGISTERS).results:
        entry = entries.get(function_name)
        if entry is None:
            raise SystemExit(f"{SYMBOLS.name}: a result of {function_name}, which is no function")
        if entry not in open_entries:
            raise SystemExit(f"{SYMBOLS.name}: a result of {function_name}, whose callers say what it hands back")
        found.setdefault(entry, set()).add(register)
    return found


# the profile's MEMORY_STACKS, none by default: the functions whose stack is in memory though the slots could follow it
# (ASSEMBLY_STACKS): they use a place of it at two widths, or its address (a list they put together on the stack)
MEMORY_STACKS = frozenset(getattr(game_profile, "MEMORY_STACKS", ()))


def follow_stacks(built):
    """The functions' stack as slots or, with ASSEMBLY_STACKS, in memory, in place, and the returns after the calls of
    those that leave their caller: (the stack.Returns of the program, None without ASSEMBLY_STACKS; the functions
    that may leave their caller; what the C cannot say of the stack, a line each)"""
    originals = {entry: copy.deepcopy(function.blocks) for entry, function in built.items()} if ASSEMBLY_STACKS else {}
    # (the profile's SPLIT_SLOTS, none by default: the functions that push a word and use a byte of it)
    stack.SPLIT_SLOTS = frozenset(getattr(game_profile, "SPLIT_SLOTS", ()))
    for entry, function in built.items():
        stack.analyse(function, force=entry in MEMORY_STACKS)
    returns, problems = None, []
    if ASSEMBLY_STACKS:
        try:
            returns = stack.Returns(originals, {entry: function.name for entry, function in built.items()})
        except stack.StackError as problem:
            raise SystemExit(str(problem))
        problems = returns.problems(force_memory_stacks(built, originals, returns))
        for function in built.values():
            returns.mark(function)
    return returns, stack.link_caller_exits(built), problems


# the profile's CONSTANT_PARAMS, off by default: a register that holds the same constant every time a function is called is
# that constant in it, and no parameter (decompiler/constant_params.py)
CONSTANT_PARAMS = getattr(game_profile, "CONSTANT_PARAMS", False)


def analyse(program, built):
    """Stack slots, preserved registers and the data flow summaries, in place"""
    problems = follow_stacks(built)[2]
    if problems:
        raise SystemExit("\n".join(["what the C cannot say of the stack (--stacks lists the rest):"] + problems))
    flow = dataflow.Program(built, program.analysis, interrupt_handlers(program), signatures.CONTEXT)
    signatures.OPEN = open_entries(program, built)
    flow.declared = declared_results(program, signatures.OPEN)
    flow.solve()
    handler_reads = CARRIED and CARRIED_HANDLER_READS
    while sum(len(preserved.analyse(function, flow.call_writes, context=signatures.CONTEXT, interrupted=handler_reads))
              for function in built.values()):
        flow.solve()
    if CONSTANT_PARAMS:
        found = constant_params.settle(flow, built, {*signatures.OPEN, *program.handlers} & set(built))
        print(f"constants:  {found[1]} reads of registers that always hold one, in {found[0]} functions")
        flow.reset()
        flow.solve()
    changed = sum(conditions.recover(function, flow) for function in built.values())
    if handler_reads:
        # (only from here on: what comes before asks nothing of what is read, and this solves from nothing)
        flow.handler_registers = frozenset(range(15))
    if changed or handler_reads:
        flow.reset()
        flow.solve()
    flow.shrink_outputs()    # (LEAST_OUTPUTS: what handlers hand back to each other with no caller that reads it)
    flow.conditions_recovered = changed
    return flow


def force_memory_stacks(built, originals, returns):
    """A function whose stack is in memory and that leaves its caller's elsewhere than the call found it (results
    handed back on the stack, a return past its caller: 'returns', the program's stack.Returns) has callers whose
    stack is in memory as well, for it to find there what they left or to leave there what they find: those whose
    slots could follow theirs are analysed again, from their blocks as lifted ('originals'), with their stack in
    memory (ASSEMBLY_STACKS). The functions whose stack is in memory then"""
    while True:
        reaching = {entry for entry, function in built.items()
                    if getattr(function, "memory_stack", False) and not returns.neutral(entry)}
        callers = set()
        for entry, function in built.items():
            if getattr(function, "memory_stack", False):
                continue
            for block in function.blocks.values():
                for statement in block.statements + [block.end]:
                    if isinstance(statement, ir.Call):
                        targets = {statement.target} if statement.target is not None else set(statement.choices)
                    elif isinstance(statement, ir.TailCall):
                        targets = {statement.target}
                    else:
                        continue
                    if {target & 0xFFFFFF for target in targets} & reaching:
                        callers.add(entry)
        if not callers:
            return {entry for entry, function in built.items() if getattr(function, "memory_stack", False)}
        for entry in callers:
            function = built[entry]
            function.blocks = copy.deepcopy(originals[entry])
            stack.analyse(function, force=True)


def by_value(found):
    """{function: the registers it takes by value} (as emit.py's by_value): its callers work out what they pass it
    as the original does"""
    arguments = {}
    for entry, signature in found.items():
        registers = {value[1] for value in signature.params - signature.results if value[0] == "r"}
        returned = next(iter(signature.results)) if len(signature.results) == 1 else None
        if returned is not None and returned[0] == "r" and returned in signature.params:
            registers.add(returned[1])
        arguments[entry] = registers
    return arguments


PUT_BACK_REPORT = "carried_put_back.txt"
PUT_BACK_LISTED = 40    # (the most places a carried value's list names; the rest are counted)


def label_order(label):
    """A block's label where they are sorted: most are addresses, the blocks made for a jump or a call are tuples
    (("tail", 0x013032))"""
    return (1, 0, repr(label)) if isinstance(label, tuple) else (0, label, "")


def label_text(label):
    """A block's label in a report"""
    if isinstance(label, tuple):
        return " ".join(f"{part:06X}" if isinstance(part, int) and part >= 0x100 else label_text(part)
                        if isinstance(part, tuple) else str(part) for part in label)
    return f"{label:06X}"


def put_back_report(program, built, analysis, cases):
    """The lines that say, for every function that puts back a register part of which the code it runs carries
    ('cases': [(function, register)], what carry() cannot write), what there is to know to settle it: the carried
    values those functions go through, each with what makes it carried (where it is read before anything sets it),
    where it is loaded, and the functions that put it back with what they run that carries it. The classes of one
    register (a class is of one part) that share a read, a load or a place in a function are one value here"""
    register_names = cpu.current.register_names
    part_names = {0: "low byte", 1: "high byte of the low word", 2: "high word"}

    def function_name(entry):
        return f"{entry:06X} {program.names.get(entry, '?')}"

    def parts_text(parts):
        return "all of it" if len(parts) == len(part_names) else ", ".join(part_names[part] for part in sorted(parts))

    sources = analysis.carried_sources()
    reasons = {case: analysis.carried_through(built[case[0]], case[1]) for case in cases}
    # the values: the classes joined by what they share
    values = carried.Union()
    shared = {}
    for case, found in reasons.items():
        for position, (_, _, classes) in enumerate(found):
            for root in classes:
                values.join(shared.setdefault(("case", case, position), root), root)
    for root in [root for found in reasons.values() for _, _, classes in found for root in classes]:
        _, seeds, _, loads = sources[root]
        for key in [("seed", function) for function, _ in seeds] + [("load", place) for place in loads]:
            values.join(shared.setdefault(key + (sources[root][0],), root), root)
    grouped = {}
    for case, found in reasons.items():
        for what, where, classes in found:
            for root, parts in classes.items():
                group = grouped.setdefault(values.find(root), {"classes": set(), "cases": {}})
                group["classes"].add(root)
                group["cases"].setdefault(case, {}).setdefault((what, where), set()).update(parts)
    for root in sources:
        if root in values.parent and values.find(root) in grouped:
            grouped[values.find(root)]["classes"].add(root)
    ordered = sorted(grouped.values(), key=lambda group: min(group["cases"]))
    lines = [f"Functions that put back a register, part of which the code they run carries (CARRIED_REGISTERS): "
             f"{len(cases)}, carried values: {len(ordered)}.",
             "The C of such a function would need a saved copy of the global the value is kept in, which the "
             "decompiler does not write.",
             "A value is carried because some function reads it before anything sets it and no caller of that "
             "function sets it (listed",
             "first under each value): a case goes away when those reads do (a caller the analysis did not find, a "
             "call through a",
             f"register), not by naming the value. A register line of {SYMBOLS.name} names a carried value "
             "('register RN NAME') or gives",
             "what FUNCTION hands from one routine it runs to the next a global of its own ('register RN NAME "
             "FUNCTION'): here is what",
             "each would be about, the function, the register, and where the value is loaded.",
             "All the cases are of one analysis, before anything is moved: none hides or makes up another. What "
             "settles one changes",
             "what is carried, though, so the next run may list fewer cases than are left here, or others.", ""]
    for number, group in enumerate(ordered, 1):
        register = register_names.get(sources[next(iter(group["classes"]))][0])
        carried_parts, seeds, interrupt, loads = set(), {}, set(), {}
        for root in group["classes"]:
            _, class_seeds, class_interrupt, class_loads = sources[root]
            for key, parts in class_seeds.items():
                seeds.setdefault(key, set()).update(parts)
                carried_parts |= parts
            interrupt |= class_interrupt
            for key, parts in class_loads.items():
                loads.setdefault(key, set()).update(parts)
        lines.append(f"{register}, carried value {number} of {len(ordered)} ({parts_text(carried_parts)}): "
                     f"{len(group['cases'])} functions put it back")
        lines.append(f"  carried because it is read before anything sets it ({len(seeds)}):")
        for (function, explicit), parts in sorted(seeds.items())[:PUT_BACK_LISTED]:
            why = f"register {register} NAME {program.names.get(function, '?')}, {SYMBOLS.name}" if explicit \
                else "an interrupt's handler: what the code it interrupts left" \
                if function in analysis.flow.interrupt_handlers else "no caller sets it"
            lines.append(f"    {function_name(function)}  {parts_text(parts)} ({why})")
        if len(seeds) > PUT_BACK_LISTED:
            lines.append(f"    and {len(seeds) - PUT_BACK_LISTED} more")
        if interrupt:
            lines.append(f"  an interrupt's handlers read it of the code they interrupt: {parts_text(interrupt)}")
        lines.append(f"  loaded ({len(loads)}; the function, the block, the constant if it is one):")
        for (function, label, value), parts in sorted(
                loads.items(), key=lambda load: (load[0][0], label_order(load[0][1]),
                                                 -1 if load[0][2] is None else load[0][2])
        )[:PUT_BACK_LISTED]:
            constant = "" if value is None else f" = {value:06X}"
            lines.append(f"    {function_name(function)}  block {label_text(label)}{constant}  {parts_text(parts)}")
        if len(loads) > PUT_BACK_LISTED:
            lines.append(f"    and {len(loads) - PUT_BACK_LISTED} more")
        lines.append("  put back by:")
        for (entry, _), found in sorted(group["cases"].items()):
            said = []
            for (what, where), parts in found.items():
                if what == "sets":
                    label, value = where
                    said.append(f"sets it in block {label_text(label)}" + ("" if value is None else f" = {value:06X}"))
                elif what == "calls":
                    said.append(f"runs {function_name(where)}")
                else:
                    said.append("takes it from its caller")
                said[-1] += f" ({parts_text(parts)})"
            lines.append(f"    {function_name(entry)}: " + "; ".join(said))
        lines.append("")
    return lines[:-1]


def keep_put_back(program, analysis, used):
    """The copies of the carried globals the functions that put back their registers keep (CARRIED_PUT_BACK), in
    place, and their list, in PUT_BACK_REPORT; with any that cannot be written, listed as well, it stops"""
    written, refused = analysis.put_back_copies(used)

    def function_name(entry):
        return f"{entry:06X} {program.names.get(entry, '?')}"

    def value_name(number):
        index, seed = used[number]
        return cpu.current.register_names.get(index, f"r{index}") + ("" if seed is None else f" of {seed:06X}")
    lines = [f"Copies that cannot be written of the globals the registers' carried parts are in: {len(refused)}."]
    lines += [f"    {function_name(entry)} puts back {value_name(number)}: {problem}"
              for entry, number, problem in refused]
    count = len({entry for entry, _ in written})
    lines += ["", f"Copies written (CARRIED_PUT_BACK): {len(written)}, in {count} functions, each with the functions "
              "that change the global (itself, or what it calls or goes on in).",
              "The C has only those whose value something reads after the function."]
    for (entry, number), sources in sorted(written.items()):
        places = " ".join(f"{source:06X}" for source in sorted(sources)[:PUT_BACK_LISTED])
        more = f" and {len(sources) - PUT_BACK_LISTED} more" if len(sources) > PUT_BACK_LISTED else ""
        lines.append(f"    {function_name(entry)} puts back {value_name(number)}: {places}{more}")
    REPORTS.mkdir(parents=True, exist_ok=True)
    (REPORTS / PUT_BACK_REPORT).write_text("\n".join(lines) + "\n", encoding="ascii")
    report = (REPORTS / PUT_BACK_REPORT).relative_to(ROOT).as_posix()
    if refused:
        raise SystemExit("\n".join(lines[:len(refused) + 1] + [f"({report} has the ones it could write too)"]))
    print(f"put back:   {len(written)} copies of carried globals, in {count} functions ({report})")


def carry(program, built, flow, found):
    """What the registers carry from one function to a later one in the virtual registers, global variables in C
    (decompiler/carried.py), and the data flow and signatures solved again with them: (flow, signatures, {register:
    its virtual register} of those that carry something)"""
    # (the profile's CARRIED_CUTS, off by default: a parameter a function reads for itself, or a result it works out,
    # stays its own, the carried value crossing by a copy)
    carried.CUT_OWN_PORTS = getattr(game_profile, "CARRIED_CUTS", False)
    # (the profile's CARRIED_JOINS_IN_PLACE, off by default: a read of a register whose carried parts are in globals and
    # whose other bits are in a local copies the globals' parts into the local first, once, "d5 = (d5 & ~0xFFu) |
    # (r5 & 0xFFu);", and reads the local: the register is one value, and it is the join that is in place)
    carried.JOINS_IN_PLACE = getattr(game_profile, "CARRIED_JOINS_IN_PLACE", False)
    # the functions that hand what a register holds from one routine to the next ("register a5 NAME FUNCTION")
    known = disassemble.load_names(SYMBOLS, REGISTERS)
    by_name = {name: entry for entry, name in program.names.items()}
    seeds = []
    for (function_name, index) in sorted(known.carried_seeds):
        if function_name not in by_name:
            raise SystemExit(f"{SYMBOLS.name}: a register line for '{function_name}', which is no function")
        seeds.append((by_name[function_name], index))
    analysis = carried.Analysis(flow, built, found, by_value(found), range(15), seeds=seeds)
    PART_GLOBALS.clear()
    if CARRIED_PART_GLOBALS:
        # (a global for each carried part, or for the parts the profile says share one)
        groups = analysis.carried_groups()
        virtual = part_virtual(groups, part_auto(analysis, groups) if CARRIED_PART_GLOBALS == "auto" else None)
    else:
        virtual = {(index, None): VIRTUAL_BASE + index for index in range(15)}
        for number, key in enumerate(sorted(key for key in analysis.carried_groups() if key[1] is not None)):
            virtual[key] = SEEDED_BASE + number
        if max(virtual.values()) >= 64:
            raise SystemExit("more carried registers than the decompiler numbers")
    # a function that puts a register back gives its callers what they had: the virtual register too, which is a
    # global the code it calls in between may change: with CARRIED_PUT_BACK the C keeps a copy of it (keep_put_back,
    # once it is known what changes each), without it none of that may happen
    carrying = analysis.carried_parts()
    put_back = [(entry, index) for entry, function in built.items()
                for index in sorted(set(getattr(function, "preserved", ())) & set(carrying))
                if analysis.carries_through(function, index)] if not CARRIED_PUT_BACK else []
    if put_back:
        # (all of them at once, each with what its carried value is made of: the analysis is not cached, and a run
        # that stopped at the first cost a whole run for each)
        # (their list first, on its own: the report after it says more of each, and what it could not write of one
        # would lose them all)
        REPORTS.mkdir(parents=True, exist_ok=True)
        (REPORTS / PUT_BACK_REPORT).write_text("".join(
            f"{entry:06X} {program.names.get(entry, '?')} puts back {cpu.current.register_names.get(index)}\n"
            for entry, index in put_back), encoding="ascii")
        lines = put_back_report(program, built, analysis, put_back)
        (REPORTS / PUT_BACK_REPORT).write_text("\n".join(lines) + "\n", encoding="ascii")
        print("\n".join(lines))
        entry, index = put_back[0]
        raise SystemExit(f"{len(put_back)} cases of a function that puts back a register, part of which the code it "
                         f"runs carries ({(REPORTS / PUT_BACK_REPORT).relative_to(ROOT).as_posix()}), the first: "
                         f"{entry:06X} puts back {cpu.current.register_names.get(index)}, part of which the code it "
                         "runs carries")
    try:
        moved = analysis.split(built, virtual)
    except ValueError as problem:
        raise SystemExit(str(problem))
    if not moved:
        return flow, found, {}
    # (what each interrupt's handler reads of the registers of the code it interrupts: CARRIED_HANDLER_READS)
    taken = {handler: set(flow.summaries[handler].taken) for handler in flow.interrupt_handlers}
    if flow.handler_registers:
        found_parts = sorted({variable[1:] for variables in taken.values() for variable in variables})
        print("handlers:   read of the code they interrupt " + (", ".join(
            f"{cpu.current.register_names.get(index, index)} "
            + "+".join(str(part) for other, part in found_parts if other == index)
            for index in sorted({index for index, _ in found_parts})) or "nothing")
              + " (0 low byte, 1 the next one, 2 high word)")
    # ({virtual register: (register, group)}: a part global's key has its part too)
    used = {number: key[:2] for key, number in virtual.items() if number in moved}
    if CARRIED_PUT_BACK:
        # (and no function.preserved has a virtual register: a caller of one that keeps a copy would hide from it
        # that its own callers read the global, and the copy would go as one nothing reads)
        keep_put_back(program, analysis, used)
    else:
        for function in built.values():
            kept = set(getattr(function, "preserved", ()))
            function.preserved = kept | {number for number, key in used.items() if key[0] in kept}
    profile = cpu.current
    # (a value a function keeps a while in a virtual register before the global's is a local named after the global,
    # screen_x_high_2: the virtual register's number, r41, is no name)
    globals_named = {}
    for number, (index, seed) in used.items():
        name = known.registers.get(index) if seed is None else known.carried_seeds.get((program.names[seed], index))
        if name is not None:
            globals_named[number] = part_name(name, number) if number in PART_GLOBALS else name
    cpu.use(dataclasses.replace(profile, registers=profile.registers + tuple(sorted(used)),
                                register_bits={**profile.register_bits, **{number: 32 for number in used}},
                                variable_names={**profile.variable_names, **globals_named}))
    # (and memory_sp, ASSEMBLY_STACKS's, which stays a context register of its own)
    signatures.CONTEXT = tuple(sorted(set(signatures.CONTEXT) | set(used)))
    # (no part of them is live where a function ends but what its callers read: decompiler/cleanup.py context_live)
    signatures.SCRATCH_CONTEXT = {number: 0 for number in used}
    recovered = flow.conditions_recovered
    flow = dataflow.Program(built, program.analysis, interrupt_handlers(program), signatures.CONTEXT)
    # (of the virtual registers, only the parts something carries: an interrupt reads those, and a copy of a local
    # into one reads no more of the register than those)
    flow.context = frozenset(("r", carried.virtual_of(virtual, *key, part), part)
                             for key, parts in analysis.carried_groups().items() for part in parts
                             if carried.virtual_of(virtual, *key, part) in used)
    flow.declared = declared_results(program, signatures.OPEN)
    flow.solve()
    flow.shrink_outputs()
    # (what the handlers read is in the globals now: what one still read of it in a register would be 0 in its C.
    # Before the signatures, so that what starts at 0 in a function they call shows too. Parts they did not read may
    # show up here, as every carried part is live where an interrupt may come from now on: none of them matters)
    left = sorted({(handler, variable[1]) for handler, variables in taken.items()
                   for variable in flow.summaries[handler].base & variables})
    if left:
        raise SystemExit("the interrupts' handlers still read registers of the code they interrupt: " + ", ".join(
            f"{handler:06X} {cpu.current.register_names.get(index, index)}" for handler, index in left))
    flow.conditions_recovered = recovered
    return flow, signatures.compute(flow), {number: (key[0], None if key[1] is None else program.names[key[1]])
                                            for number, key in sorted(used.items())}


def report_stacks(program):
    """--stacks: what stack_report.py says of the program's stack; 1 when a function does not lift or there is
    something the C cannot say"""
    if not ASSEMBLY_STACKS:
        raise SystemExit("--stacks: the profile has no ASSEMBLY_STACKS")
    built, failures = build_functions(program)
    returns, exiting, problems = follow_stacks(built)
    print("\n".join(stack_report.lines(built, returns, exiting, problems)))
    for entry, problem in failures:
        print(f"does not lift: {entry:06X}  {problem}")
    return 1 if failures or problems else 0


def check(program):
    built, failures = build_functions(program)
    for entry, function in built.items():
        try:
            stack.analyse(function)
        except stack.StackError as problem:
            failures.append((entry, str(problem)))
            continue
        left = stack.leftovers(function)
        if left:
            failures.append((entry, f"{len(left)} statements still use SP, the first: {left[0]}"))
    ends = Counter(type(block.end).__name__ for function in built.values() for block in function.blocks.values())
    print(f"functions:  {len(built)}")
    print(f"blocks:     {sum(ends.values())}")
    print("block ends: " + ", ".join(f"{kind} {count}" for kind, count in ends.most_common()))
    print(f"problems:   {len(failures)}")
    for entry, problem in failures[:40]:
        print(f"  {entry:06X}  {problem}")
    return 1 if failures else 0


def names_file():
    """The file of the names, as the C says it: symbols.txt, or its place in the project"""
    path = Path(SYMBOLS).resolve()
    return path.relative_to(ROOT).as_posix() if path.is_relative_to(ROOT) else path.name


def folded(text):
    """A long description in as many lines as it takes, under where it begins"""
    return "\n *                 ".join(textwrap.wrap(text, 108))


def file_header(name, description):
    """The header every file of the project starts with, for a file this program writes."""
    return ("/**\n"
            f" *    Name:        {name}\n"
            f" *    Description: {folded(description)}\n"
            " *    Version:     0.1.0\n"
            f" *    Created:     {CREATED}\n"
            f" *    Modified:    {time.strftime('%d-%m-%Y')}\n"
            " *    Author:      Sebastian Toyos\n"
            " *\n"
            f" *    {game_profile.GAME}: the game's {game_profile.CPU} program decompiled into C by\n"
            f" *    tools/decompile.py, with the names of {names_file()}.\n"
            " */\n")


def game_files(entries):
    return source_files(SYMBOLS, entries, lambda entry: entry, "game_{number:02}",
                        "the game's functions, part {number:02} (in the order of their 68000 addresses)")


def code_values(program, labels=()):
    """Code addresses the program holds as values (lea, pea, movea.l #, move.l # of a function's address, and
    what the analysis saw stored in the objects' fields): NAME_ADDRESS in the C. 'labels': the addresses of
    symbols.txt's code lines (a place inside a function), which count as entries too (the profile's
    NAMED_CODE_LABEL_VALUES, off by default: none)"""
    found = set()
    entries = program.entries if not labels else set(program.entries) | set(labels)
    for instruction in program.analysis.instructions.values():
        if instruction.mnemonic not in ("lea", "pea", "movea", "move") or not instruction.operands:
            continue
        source = instruction.operands[0]
        if source.mode in ("abs_short", "abs_long", "pc_disp") and instruction.mnemonic in ("lea", "pea"):
            value = source.value & 0xFFFFFF
        elif source.mode == "immediate" and instruction.size == "l":
            value = source.value & 0xFFFFFF
        else:
            continue
        if value in entries and value >= analysis.CODE_START:
            found.add(value)
    for values in program.analysis.object_fields.values():
        found |= {value for kind, value in values if kind == analysis.CONSTANT and value in entries}
    return found


def referenced_addresses(program):
    """The program's addresses below 0x10000 its instructions name as data addresses (lea and pea of an absolute or
    PC-relative place, an absolute operand, a long immediate the code moves as an address): a number of the C with one
    of these values is an address, not a count (the profile's ADDRESS_REFERENCES). Code is left out (its addresses
    are NAME_ADDRESS), and so are the multiples of 0x100, as likely a count as an address"""
    code = program.analysis.owner
    found = set()
    for instruction in program.analysis.instructions.values():
        for position, operand in enumerate(instruction.operands):
            if operand.mode in ("abs_short", "abs_long", "pc_disp"):
                value = operand.value & 0xFFFFFF
            elif operand.mode == "immediate" and position == 0 and instruction.size == "l" \
                    and instruction.mnemonic in ("move", "movea"):
                value = operand.value & 0xFFFFFF
            else:
                continue
            if analysis.CODE_START <= value < 0x10000 and value & 0xFF and value not in code:
                found.add(value)
    return found


def write_index(out_dir, program, built, flow, names, texts, entries, files):
    callers = {entry: set() for entry in built}
    callees = {entry: set() for entry in built}
    for entry, function in built.items():
        for block in function.blocks.values():
            for statement in block.statements + [block.end]:
                targets = []
                if isinstance(statement, ir.Call):
                    targets = [statement.target] if statement.target is not None else list(statement.choices)
                elif isinstance(statement, ir.TailCall):
                    targets = [statement.target]
                for target in targets:
                    if target in built:
                        callees[entry].add(target)
                        callers[target].add(entry)
    executed = set()
    traces = sorted((ROOT / "build" / "scenarios").glob("*/executed.txt"))
    if traces:
        found, _ = disassemble.load_trace(traces, fold_mirrors=False)
        executed = {address & 0xFFFFFF for address in found}
    location = {}
    for path, _, members in files:
        for entry in members:
            location[entry] = f"{path}.c"
    lines = ["# function  name  instructions  ran-in-a-scenario  file",
             "#   calls: ...   called by: ..."]
    for entry in entries:
        body = program.bodies[entry]
        ran = sum(1 for address in body if address in executed)
        lines.append(f"{entry:06X}  {names[entry]}  {len(body)}  {ran}/{len(body)}  {location.get(entry, '')}")
        lines.append("    calls: " + " ".join(sorted(names[target] for target in callees[entry])))
        lines.append("    called by: " + " ".join(sorted(names[caller] for caller in callers[entry])))
    (out_dir / "index.txt").write_text("\n".join(lines) + "\n", encoding="ascii")


def table_registry(named, loaded):
    """The C of the registry of the tables the game loads (each table's pointer, name, address and the width
    of its elements, which the loader turns to the host's byte order)"""
    lines = [f"const void *{name}_data;" for _, name in loaded]
    lines += ["", "/* the tables the game loads from its assets: their names, addresses, pointers and the bytes of",
              "   their elements (the loader puts each element in the host's byte order) */",
              "const game_table game_tables[] =", "{"]
    for address, name in loaded:
        item = named.tables.get(address)
        size = item.bits // 8 if item is not None else 1
        if item is None and address in pointers.RECORD_TABLES and pointers.RECORDS_LOADED_WHOLE:
            size = pointers.STRUCTS[pointers.RECORD_TABLES[address][1]]    # (a record at a time)
        lines.append(f"\t{{ \"{name}\", 0x{address:06X}u, &{name}_data, {size} }},")
    lines += ["};", "", f"const size_t game_table_count = {len(loaded)};"]
    return lines


STARTED = time.time()


def took(stage):
    """How long the run has taken, up to the end of 'stage' (the log says where it is while it runs)"""
    print(f"time:       {stage}, {time.time() - STARTED:.0f} s", flush=True)


def write_c(program, out_dir, variables_path=None, trace=False):
    built, failures = build_functions(program)
    took("functions built")
    if failures:
        raise SystemExit(f"{len(failures)} functions do not lift, the first: {failures[0][0]:06X} {failures[0][1]}")
    decompiler_emit.SIGNED_TABLES = program.analysis.signed_tables()
    flow = analyse(program, built)
    found = signatures.compute(flow)
    carrying = {}
    if CARRIED:
        flow, found, carrying = carry(program, built, flow, found)
    names = dict(program.names)
    for entry, function_name in names.items():
        if not IDENTIFIER.match(function_name) or function_name in TAKEN:
            raise SystemExit(f"{entry:06X}: '{function_name}' cannot be a C function name")
    if len(set(names.values())) != len(names):
        raise SystemExit("two functions share a name")

    before = sum(len(block.statements) for function in built.values() for block in function.blocks.values())
    known = disassemble.load_names(SYMBOLS, REGISTERS)
    # a register symbols.txt types where an instruction writes it stays a variable where its one use is an
    # access's address, so that the access reads as the structure's field
    expressions.KEEP_SITES = {(spot, int(value[1:])) for (_, spot, value) in known.local_structs
                              if spot != "entry" and value.startswith("r")}
    arguments = by_value(found)
    whole = set()
    live_after = {}
    live_at_start = {}
    # (the profile's CONSTANT_TABLE_BASES, off by default: a load through a register that holds a table's address on
    # every way to it reads that table, expressions.table_bases)
    code = program.analysis.owner

    def is_table(value):
        return analysis.CODE_START <= value < emit.PROGRAM_AREA[1] and value not in code
    table_bases = getattr(game_profile, "CONSTANT_TABLE_BASES", False)
    # (the profile's CONSTANT_ADDRESS_TEMPS, off by default: the address a temporary binds, the sum of a register that
    # holds a variable's or a table's address on every way to it and the rest, reads at that address: the lift binds
    # the address of a read-modify-write once, "addq.b #1, (A6,D7.w)" on a counter by an index. expressions.table_bases)
    address_temps = getattr(game_profile, "CONSTANT_ADDRESS_TEMPS", False)

    def is_base(value):
        return is_table(value) or emit.WORK_RAM_AREA[0] <= value < emit.WORK_RAM_AREA[1]
    own_values = getattr(game_profile, "OWN_VALUES", False)
    for entry, function in built.items():
        if LATE_STEPS:
            register_values.late_steps(function, range(8, 15))
        expressions.drop_repacks(function, flow)
        after, start = cleanup.eliminate(flow, function, found[entry].results, signatures.CONTEXT, arguments)
        expressions.tidy(function, flow, after, whole)
        results_of_calls = call_results(function, found, flow)
        if expressions.propagate_constants(function, results_of_calls, signatures.CONTEXT) \
                | expressions.fold_kept_constants(function, results_of_calls, signatures.CONTEXT) \
                | (expressions.table_bases(function, results_of_calls, signatures.CONTEXT, is_table)
                   if table_bases else 0) \
                       | (expressions.table_bases(function, results_of_calls, signatures.CONTEXT, is_base, loads=False,
                                           temps=True) if address_temps else 0):
            after, start = cleanup.eliminate(flow, function, found[entry].results, signatures.CONTEXT, arguments)
            expressions.tidy(function, flow, after, whole)
        if expressions.inline_registers(function, flow, after, whole):
            expressions.simplify_function(function)
        if expressions.switch_values(function, flow):
            after, start = cleanup.eliminate(flow, function, found[entry].results, signatures.CONTEXT, arguments)
            expressions.tidy(function, flow, after, whole)
        if own_values and register_values.own_values(function):
            after, start = cleanup.eliminate(flow, function, found[entry].results, signatures.CONTEXT, arguments)
            expressions.tidy(function, flow, after, whole)
        live_after[entry] = after
        live_at_start[entry] = start
    results_of_calls = {entry: call_results(function, found, flow) for entry, function in built.items()}
    closed = set(signatures.OPEN) | set(program.handlers)
    # (a result's bits the function does not write are the caller's: only the written ones are known)
    parts = dict(dataflow.PARTS)
    written = {entry: {} for entry in built}
    for entry, summary in flow.summaries.items():
        for variable in summary.writes:
            if variable[0] == "r":
                written[entry][variable[1]] = written[entry].get(variable[1], 0) | parts[variable[2]]
    passed, handed = knownbits.across(built, found, signatures.CONTEXT, results_of_calls, closed, written=written)
    for entry, function in built.items():
        knownbits.simplify(function, found[entry], signatures.CONTEXT, results_of_calls[entry], passed.get(entry),
                           handed)
        expressions.simplify_function(function)

    check_clashes(known)
    emit.use_memory_map(known)
    # the names a "STRUCT@BASE" may give its base by: the program's data and its tables
    pointers.BASES = {symbol.name: address for address, symbol in program.symbols.items() if symbol.kind == "data"}
    pointers.BASES.update({name: address for address, (name, _) in known.tables.items()})
    entries_by_name = {name: entry for entry, name in names.items()}
    variable_addresses = {name: address for address, (name, _) in known.variables.items()}

    def hinted_kind(struct):
        # &NAME: a pointer to that variable; none: an address no structure's, whatever starts there (pointers.OFFSET)
        if struct == "none":
            return pointers.OFFSET
        return ("global", variable_addresses[struct[1:]]) if struct.startswith("&") else pointers.link_kind(struct)
    hints = {}
    for (function_name, register), struct in known.param_structs.items():
        if function_name in entries_by_name:
            hints.setdefault(entries_by_name[function_name], {})[register] = pointers.link_kind(struct)
    site_hints = {}
    for (function_name, spot, value), struct in known.local_structs.items():
        if getattr(game_profile, "STACK_POINTERS", False) and value.startswith("s") and spot != "entry":
            # (STACK_POINTERS, off by default: a pointer the function keeps on its stack takes its type from its line,
            # sN, the slot N bytes below where the stack was)
            site_hints[(spot, ("stack", -int(value[1:], 16)))] = hinted_kind(struct)
        if not value.startswith("r"):
            continue
        if spot == "entry" and function_name in entries_by_name:
            hints.setdefault(entries_by_name[function_name], {})[int(value[1:])] = hinted_kind(struct)
        elif spot != "entry":
            site_hints[(spot, int(value[1:]))] = hinted_kind(struct)
    # (what a param or local line says a register points at, the global that carries it there points at too: the
    # object loop's A5 is the animations a walk's routine reads where an enemy turns)
    for number, (index, _) in carrying.items():
        for entry_hints in hints.values():
            if index in entry_hints:
                entry_hints.setdefault(number, entry_hints[index])
        for (spot, register), kind in list(site_hints.items()):
            if register == index:
                site_hints.setdefault((spot, number), kind)
    families, global_families, scoped_targets = object_families(known, names)
    # (the profile's POINTERS_BY_USE, off by default: a parameter register a function passes on as it came in to one that
    # takes a structure there is that structure in it too, pointers.py)
    pointers.ENTRY_BY_USE = getattr(game_profile, "POINTERS_BY_USE", False)
    typing = pointers.Program(built, flow, found, results_of_calls, signatures.CONTEXT, known.targets, hints,
                              site_hints, scoped_targets, families, global_families)
    took("passes")
    fields, accesses = typing.run()
    took("pointers typed")
    joined_writes = join_long_writes(built, fields, accesses, live_after)
    through = [(hit[1], hit[2]) for found_fields in fields.values() for hit in found_fields.values()
               if hit[0] == "global"]
    data_names = {address: symbol.name for address, symbol in program.symbols.items() if symbol.kind == "data"}
    pieces = piece_names()
    data_names.update(pieces)
    emit.CODE_BYTES = set(program.analysis.owner)
    emit.PIECE_STARTS = sorted(pieces)
    from decompiler import memory
    named = emit.Memory(known, memory.accesses_of(built.values()) + through, data_names)

    always = {entry: set(summary.always) for entry, summary in flow.summaries.items()}
    emitter = emit.Emitter(built, found, names, signatures.CONTEXT, set(), named, always, program.mem.r32, trace)
    # what a register carries is the global symbols.txt's register line names for it (register d7 NAME), what one
    # function hands from routine to routine the one its line names with that function (register a5 NAME FUNCTION)
    # (with CARRIED_PART_GLOBALS, the global of some of the register's parts has the bits it holds after the name)
    emitter.register_names = {}
    said_of = {}
    for number, (index, seed) in carrying.items():
        name = known.registers.get(index) if seed is None else known.carried_seeds.get((seed, index))
        if name is not None:
            emitter.register_names[number] = part_name(name, number) if number in PART_GLOBALS else name
            said_of[emitter.register_names[number]] = name
    unused = sorted(name for index, name in known.registers.items() if (index, None) not in carrying.values())
    unused += sorted(name for (seed, index), name in known.carried_seeds.items() if (index, seed) not in carrying.values())
    if unused:
        raise SystemExit(f"{SYMBOLS.name} names what registers carry that carry nothing: " + ", ".join(unused))
    emitter.layouts = pointers.Layouts(accesses, known)
    emitter.reroll_statements = True
    emitter.writes = {entry: set(summary.writes) for entry, summary in flow.summaries.items()}
    emitter.param_pointers = {entry: set(kinds) for entry, kinds in hints.items()}
    emitter.flow = flow
    emitter.result_bits = dict(cleanup.RESULT_BITS)
    named_labels = {address: symbol.name for address, symbol in program.symbols.items() if symbol.kind == "code"} \
        if getattr(game_profile, "NAMED_CODE_LABEL_VALUES", False) else {}
    emitter.code_addresses = {address: (names[address] if address in names else named_labels[address]) + "_ADDRESS"
                              for address in code_values(program, named_labels)}
    # (the profile's ADDRESS_REFERENCES, off by default: a number below 0x10000 an instruction names as a data address
    # is that address, named by the data around it or reported as an address printed as a number)
    if getattr(game_profile, "ADDRESS_REFERENCES", False):
        emitter.referenced = referenced_addresses(program)
    emitter.data_labels = {address: name for address, name in data_names.items() if address not in named.tables}
    emitter.code_labels = {address: symbol.name for address, symbol in program.symbols.items() if symbol.kind == "code"}
    emitter.code_labels.update(known.labels)    # (label lines: places inside a function, no entry of any)
    emitter.comments = dict(known.comments)
    emitter.constants = dict(known.constants)
    emitter.windows = dict(known.windows)
    emitter.replaced = replaced_functions([(ROOT / "runtime" / "replaced.txt", "BOARD_ORIGINAL"),
                                           (ROOT / "console" / "replaced.txt", "CONSOLE_ORIGINAL")])
    unknown = sorted({function_name for function_name, _ in known.params if function_name not in entries_by_name}
                     | {function_name for function_name, _, _ in known.locals if function_name not in entries_by_name})
    if unknown:
        print(f"{SYMBOLS.name} names parameters or locals of functions that are not in the program: "
              + ", ".join(unknown[:5]))
    emitter.param_names = {(entries_by_name[function_name], register): name
                           for (function_name, register), name in known.params.items()
                           if function_name in entries_by_name}
    emitter.result_names = {(entries_by_name[function_name], register): name
                            for (function_name, register), name in known.results.items()
                            if function_name in entries_by_name}
    # the flags functions hand back, with the names symbols.txt's 'flag' lines give them, and the callers that only
    # hand them on (decompiler/emit.py inherited_flag_names, as the 053248's and the Z80's)
    unknown = sorted(function_name for function_name, _ in known.flags if function_name not in entries_by_name)
    if unknown:
        raise SystemExit(f"{SYMBOLS.name}: flag lines for what is no function: {', '.join(unknown[:5])}")
    given = {(entries_by_name[function_name], flag): name for (function_name, flag), name in known.flags.items()}
    emitter.flag_names = decompiler_emit.inherited_flag_names(built, found, flow, given, live_after)
    emitter.flag_names_given = set(given)
    emitter.local_sites = {(spot, value): name for (function_name, spot, value), name in known.locals.items()
                           if spot != "entry"}
    emitter.local_names = {(entries_by_name[function_name], spot, value): name
                           for (function_name, spot, value), name in known.locals.items()
                           if spot == "entry" and function_name in entries_by_name}

    joined = {}
    for entry, function in built.items():
        notes = (live_after[entry], fields[entry])
        if emitter.by_pointer(entry):
            joined[entry] = []
            for tail_calls, meet in ((False, False), (True, False), (False, True), (True, True)):
                way = twin(function, notes)
                structure.join_exits(way, notes, tail_calls)
                way.meet_at_exit = meet
                structure.split_loop_entries(way, notes)
                joined[entry].append(way)
            structure.split_small_exits(function, notes)
        structure.split_loop_entries(function, notes)
    if getattr(game_profile, "LOOP_COUNTERS", False):
        # (the profile's LOOP_COUNTERS: the variable a dbcc counts down is the loop's count)
        decompiler_emit.COUNTER_SITES = frozenset(address for address, instruction in program.analysis.instructions.items()
                                                  if instruction.mnemonic == "dbcc")
    writers = {entry: emit.Writer(emitter, function, live_after[entry], fields[entry], live_at_start[entry])
               for entry, function in built.items()}
    if decompiler_emit.PARAMS_BY_USE:
        name_params_by_use(emitter, writers, lambda entry: emit.Writer(emitter, built[entry], live_after[entry],
                                                                        fields[entry], live_at_start[entry]))
    took("writers made")
    texts = {}
    problems = []

    def written(entry):
        # (the function's C, or what stops it)
        try:
            return writers[entry].write(), None
        except (decompiler_emit.EmitError, GotoError) as problem:
            return None, str(problem)
        except ValueError as problem:
            # (a block's end the structure does not know, a jump with no target: listed with the others, each
            # with its function, where it was a traceback at the first after the whole analysis)
            return None, f"{type(problem).__name__}: {problem}"
    order = list(writers)
    for entry, (text, problem) in zip(order, driver.in_threads(written, order)):
        if problem is None:
            texts[entry] = text
        else:
            problems.append((entry, problem))
    took("functions written")

    def again(entries):
        # (the functions whose results another function hands back too, written again with that known)
        entries = [entry for entry in entries
                   if entry in texts and emitter.shared_results.get(emitter.names.get(entry))]
        for entry, text in zip(entries, driver.in_threads(lambda entry: writers[entry].write(), entries)):
            texts[entry] = text
    emitter.shared_results = decompiler_emit.shared_results(texts.values())
    again(list(texts))

    def fewest(entry):
        # (the way of the function that hands its results back with the fewest write-backs)
        writer, text = writers[entry], texts[entry]
        for way in joined[entry]:
            other = emit.Writer(emitter, way, live_after[entry], fields[entry], live_at_start[entry])
            try:
                other_text = other.write()
            except (decompiler_emit.EmitError, GotoError):
                continue
            if fewer_write_backs(other_text, text):
                writer, text = other, other_text
        return writer, text
    order = [entry for entry in joined if entry in texts]
    for entry, (writer, text) in zip(order, driver.in_threads(fewest, order)):
        writers[entry], texts[entry] = writer, text
    took("write-backs joined")
    split = fewer_controls(
        texts, writers,
        lambda entry, way: emit.Writer(emitter, way, live_after[entry], fields[entry], live_at_start[entry]),
        lambda entry: (live_after[entry], fields[entry]))
    took("control variables")
    emitter.shared_results = decompiler_emit.shared_results(texts.values())
    again(list(set(joined) | split))
    if problems:
        for entry, problem in problems[:30]:
            print(f"  {entry:06X}  {problem}")
        raise SystemExit(f"{len(problems)} functions could not be written")
    if variables_path is not None:
        write_variables(variables_path, writers, names, texts)
    texts = {entry: named.indexed_uses(text) for entry, text in texts.items()}

    out_dir.mkdir(parents=True, exist_ok=True)
    entries = sorted(built)
    files = game_files(entries)
    if any(Path(path).parts[0] == "sound" for path, _, _ in files):
        raise SystemExit(f"{SYMBOLS.name}: a file of the program in sound/, which is the sound program's")
    prototypes = grouped_prototypes(files, lambda entry: emitter.prototype(entry) + (
        ";\n" + emitter.definition(entry) if names[entry] in emitter.replaced else ""))
    returned_to = {}
    for target in sorted(set(functions.INTERRUPT_RETURNS.values())):
        # (what an interrupt goes back to in place of what it interrupted takes nothing: the runtime starts it)
        wrapper = emitter.wrapper(target)
        if wrapper is not None:
            declared = f"void {names[target]}_from_interrupt(void)"
            body = wrapper[wrapper.index("{\n"):]
            returned_to[target] = (declared, "\n".join(decompiler_emit.comment_lines(
                f"Runs {names[target]} where an interrupt goes back to it.")) + f"\n{declared}\n{body}")
    if returned_to:
        prototypes += ["", "/* table.c */"] + [f"{declared};" for declared, _ in returned_to.values()]
    addresses = [f"#define {name} 0x{address:06X}u"
                 for address, name in sorted({**emitter.case_addresses, **emitter.code_addresses}.items())]
    guard = game_profile.GUARD
    globals_names = [emitter.context_name(number) for number in signatures.CONTEXT]
    carried_text = ""
    if CARRIED or ASSEMBLY_STACKS:
        # what the code carries in its registers from one routine to a later one, each with what symbols.txt says of
        # it (a comment line by its name)
        carried_text = ("/* what the code leaves in its registers for later code to read, kept as the game's state "
                        "(the parts of\n   them no routine sets before it reads: decompiler/carried.py) */\n")
        for number, name in zip(signatures.CONTEXT, globals_names):
            said = known.comments.get(said_of.get(name, name))
            if said:
                carried_text += "\n".join(decompiler_emit.comment_lines(said)) + "\n"
            # (a part global, CARRIED_PART_GLOBALS, with the register and the bits it holds of it)
            part = f"    /* {part_text(number)} */" if number in PART_GLOBALS else ""
            carried_text += f"extern uint32_t {name};{part}\n"
        carried_text += "\n"
    (out_dir / "game.h").write_text(
        file_header("game.h", "prototypes of the game's functions and the addresses of the code it holds as values")
        + f"#ifndef {guard}_GAME_H\n#define {guard}_GAME_H\n\n"
        + "#include \"game/support.h\"\n#include \"ram.h\"\n\n" + carried_text +
        "/* where the code the program holds as values is (handlers it stores and compares), as the game's own\n"
        "   addresses */\n" + "\n".join(addresses) + "\n\n"
        + "\n".join(prototypes) + "\n\n#endif\n", encoding="ascii")
    labels = [f"#define {name}_ADDRESS 0x{address:06X}u" for address, name in sorted(emitter.data_labels.items())]
    if getattr(game_profile, "USED_LABELS_ONLY", False):
        # (off by default: only the labels some function's C says, NAME_ADDRESS or the NAME a macro makes it from)
        said = set(re.findall(r"\w+", "\n".join(texts.values() if isinstance(texts, dict) else texts)))
        labels = [label for label in labels if label.split()[1] in said or label.split()[1].removesuffix("_ADDRESS") in said]
    unused = sorted([f"constant {function} {value:X} {name}" for (function, value), name in emitter.constants.items()
                     if (function, value) not in emitter.constants_used]
                    + [f"window {function} {low:X} {high:X}" for function, low, high in emitter.windows
                       if (function, low, high) not in emitter.windows_used])
    if unused:
        raise SystemExit("symbols.txt names numbers the C does not use: " + ", ".join(unused))
    # (a macro of the runtime's, NAME(ARGS), is the runtime's to define)
    numbers = [f"#define {name} 0x{value:X}u" for value, name in sorted({(value, name) for (_, value), name
                                                                          in emitter.constants.items()})
               if "(" not in name]
    (out_dir / "ram.h").write_text(
        file_header("ram.h", "the game's variables, tables, board registers and structures")
        + f"#ifndef {guard}_RAM_H\n#define {guard}_RAM_H\n\n"
        + "\n".join(named.declarations()) + f"\n\n/* data in the program {names_file()} and the assets label */\n"
        + "\n".join(labels) + f"\n\n/* numbers the code uses, by name ({names_file()} constant lines) */\n"
        + "\n".join(numbers) + "\n\n/* the game's structures in work RAM */\n"
        + "\n".join(emitter.layouts.declarations()) + "\n\n#endif\n", encoding="ascii")
    write_sources(out_dir, files, texts, "game.h", header=file_header, keep=("sound",))

    reset = program.handlers[0]
    rows = [f"\t{{ 0x{address:06X}u, {names[address]} }},"
            for address in sorted(set(program.handlers)) if address in names]
    if emitter.wrapper(reset) is not None:
        raise SystemExit("the reset code takes parameters")
    wrappers = []
    for handler in sorted(set(program.handlers)):
        if functions.NO_CODE_STOPS and handler not in names:
            continue    # (an error's vector that leads to no instruction)
        wrapper = emitter.wrapper(handler)
        if wrapper is None:
            continue
        if not HANDLER_WRAPPERS:
            raise SystemExit(f"the handler at {handler:06X} takes parameters")
        # (the profile's HANDLER_WRAPPERS: the handler runs with 0 for what it takes, as code called from a slot)
        wrappers.append(wrapper)
        row = f"\t{{ 0x{handler:06X}u, {names[handler]} }},"
        rows = [f"\t{{ 0x{handler:06X}u, call_{handler:06X} }}," if other == row else other for other in rows]
    for target, (declared, wrapper) in returned_to.items():
        wrappers.append(wrapper)
    loaded = named.loaded_tables()
    context_text = ""
    if CARRIED or ASSEMBLY_STACKS:
        # the globals of what the registers carry, and the list the runtime keeps a copy of while an interrupt's
        # handler runs (the handler saves the registers and puts them back before it returns: game/support.h)
        context_text = (f"/* what the code carries in its registers (game.h) */\nuint32_t "
                        + ", ".join((f"{emitter.context_name(number)} = 0x{signatures.INITIAL[number]:X}u" if signatures.INITIAL.get(number) else f"{emitter.context_name(number)} = 0u")
                                     for number in signatures.CONTEXT) + ";\n\n" if globals_names else "")
        context_text += ("/* the same, for the runtime to put back what an interrupt's handler found there when it "
                         "returns, as the\n   handler does */\n"
                         + (f"uint32_t *const game_context[] = {{ {', '.join('&' + name for name in globals_names)} }};\n"
                            if globals_names else "uint32_t *const game_context[1] = { 0 };\n")
                         + f"const size_t game_context_count = {len(globals_names)};\n\n")
    (out_dir / "table.c").write_text(
        file_header("table.c", "the code the board runs by address (the vectors' handlers), the reset entry, and "
                    "the tables the game loads by name")
        + '#include "game.h"\n\n' + context_text + "".join(wrapper + "\n" for wrapper in wrappers) +
        "/* the handlers of the vectors (the reset, the exceptions, the interrupts), by address */\n"
        "const game_code_entry game_code[] =\n{\n" + "\n".join(rows) + "\n};\n\n"
        f"const size_t game_code_count = {len(rows)};\n\n"
        f"/* the code at the reset vector */\nvoid game_entry(void)\n{{\n\t{names[reset]}();\n}}\n\n"
        + "\n".join(table_registry(named, loaded)) + "\n", encoding="ascii")

    reports = REPORTS if out_dir.resolve() == SOURCE.resolve() else out_dir
    reports.mkdir(parents=True, exist_ok=True)
    write_index(reports, program, built, flow, names, texts, entries, files)
    # the program's addresses the C uses as numbers, which nothing names yet (the meter counts them)
    kept = {names.get(entry, ""): text for entry, text in texts.items()}
    raw = []
    for address, users in sorted(emitter.raw_addresses.items()):
        if not analysis.CODE_START <= address < emit.PROGRAM_AREA[1]:
            continue    # (the work RAM's and the board's are no data of the program)
        found_in = sorted(user for user in users if re.search(rf"\b0x0*{address:X}u", kept.get(user, "")))
        if found_in:
            raw.append(f"{address:06X}  {' '.join(found_in)}")
    (reports / "unnamed_addresses.txt").write_text(
        "# addresses of the program the C uses as values that symbols.txt and the assets do not name, and the\n"
        "# functions that use them\n" + "\n".join(raw) + "\n", encoding="ascii")
    print(f"unnamed:    {len(raw)} addresses of the program used as values")
    left = sum(len(block.statements) for function in built.values() for block in function.blocks.values())
    gotos = sum(text.count("goto ") for text in texts.values())
    took("files written")
    print(f"functions:  {len(entries)} in {out_dir}")
    print(f"statements: {left} ({before - left} dead ones removed)")
    print(f"branches:   {flow.conditions_recovered} now compare values instead of flags")
    print(f"gotos:      {gotos}, in {sum(1 for text in texts.values() if 'goto ' in text)} functions")
    print(f"tables:     {len(loaded)} the game loads by name")
    print(f"longs:      {joined_writes} written to the work RAM a half at a time, as one")
    return 0


# the statements join_long_writes() took out: kept, so that no new statement takes the id the notes knew them by
JOINED = []


def split_address(address):
    """(base, constant) of an address: a constant, or something plus a constant, or something alone"""
    if isinstance(address, ir.Const):
        return None, address.value & 0xFFFFFF
    if isinstance(address, ir.Op) and address.name == "add" and isinstance(address.args[1], ir.Const):
        return address.args[0], address.args[1].value & 0xFFFFFFFF
    return address, 0


def long_value(low, high):
    """The 32-bit value whose low half 'low' and high half 'high' are, as the lift writes a long a half at a time
    (trunc(v, 16), then trunc(v >> 16, 16); fits where the bits above are known 0), or None"""
    if isinstance(low, ir.Const) and isinstance(high, ir.Const):
        return ir.Const((high.value & 0xFFFF) << 16 | (low.value & 0xFFFF), 32)
    if not (isinstance(low, ir.Op) and low.name in ("trunc", "fits") and low.args[0].bits == 32):
        return None
    whole = low.args[0]
    if isinstance(high, ir.Op) and high.name in ("trunc", "fits"):
        shifted = high.args[0]
        if isinstance(shifted, ir.Op) and shifted.name == "shr" and shifted.args[0] == whole                 and isinstance(shifted.args[1], ir.Const) and shifted.args[1].value == 16:
            return whole
    return None


def temp_uses(function, temp):
    """How many times the function's statements read the temporary 'temp'"""
    found = 0
    for block in function.blocks.values():
        for statement in block.statements + [block.end]:
            for expression in ir.statement_expressions(statement):
                found += sum(1 for node in ir.walk(expression) if node == temp)
    return found


def in_work_ram(hit, address):
    """True when a store goes to the work RAM: a variable there (by its address, or through a pointer to it) or a
    field of one of the work RAM's structures"""
    if hit is None:
        start, constant = split_address(address)
        return start is None and emit.WORK_RAM_AREA[0] <= constant < emit.WORK_RAM_AREA[1]
    if hit[0] == "global":
        start, constant = split_address(hit[1])
        return start is None and emit.WORK_RAM_AREA[0] <= constant < emit.WORK_RAM_AREA[1]
    return hit[0] in pointers.STRUCTS and hit[0] not in pointers.ROM_STRUCTS and hit[0] not in pointers.BOARD_STRUCTS


def join_long_writes(built, fields, accesses, live_after):
    """The longs the 68000 writes its low word first (the read-modify-write instructions, a MOVE through -(An)): the
    lift makes them two 16-bit stores, the low half at the address plus 2, then the high half at the address
    (m68000/lift.py), as MAME's core does on the bus. In the work RAM no device sees the order of the two, and the
    two halves are one value of the program's: one 32-bit store (x += speed, not its two halves one by one). The
    notes of the typing ('fields', 'accesses') and the live registers follow. How many were joined"""
    joined = 0
    for entry, function in built.items():
        found = fields.get(entry, {})
        after = live_after.get(entry, {})
        for block in function.blocks.values():
            statements = block.statements
            index = 0
            while index + 1 < len(statements):
                low, high = statements[index], statements[index + 1]
                if not (isinstance(low, ir.Store) and isinstance(high, ir.Store) and low.bits == high.bits == 16):
                    index += 1
                    continue
                low_start, low_offset = split_address(low.address)
                high_start, high_offset = split_address(high.address)
                value = long_value(low.value, high.value)
                low_hit, high_hit = found.get(id(low)), found.get(id(high))
                if value is None or low_start != high_start or (low_offset - high_offset) & 0xFFFFFFFF != 2                         or not in_work_ram(low_hit, low.address) or not in_work_ram(high_hit, high.address):
                    index += 1
                    continue
                store = ir.Store(high.address, value, 32)
                if hasattr(high, "origin"):
                    store.origin = high.origin
                statements[index:index + 2] = [store]
                JOINED.extend((low, high))
                bound = statements[index - 1] if index else None
                if isinstance(value, ir.Temp) and isinstance(bound, ir.SetTemp) and bound.temp == value                         and temp_uses(function, value) == 1:
                    # (the value the lift bound for the two halves, worked out right before them: in the store)
                    store.value = bound.value
                    JOINED.append(statements.pop(index - 1))
                    index -= 1
                if high_hit is not None:
                    found[id(store)] = high_hit[:-1] + (32,) if high_hit[0] == "global" else high_hit
                    if high_hit[0] != "global" and low_hit is not None:
                        for gone in ((low_hit[0], low_hit[1], 16), (high_hit[0], high_hit[1], 16)):
                            if gone in accesses:
                                accesses.remove(gone)
                        accesses.append((high_hit[0], high_hit[1], 32))
                if id(high) in after:
                    after[id(store)] = after[id(high)]
                joined += 1
                index += 1
    return joined


def check_clashes(known):
    """Stops when a field or structure of symbols.txt has the name of a variable, table or register, which are
    macros of ram.h: the preprocessor would take the field for it"""
    macros = {name for name, _ in list(known.variables.values()) + list(known.tables.values())
              + list(known.hardware.values()) + list(known.record_tables.values())}
    macros |= {name for (struct, _, _), (name, _) in known.overlays.items() if struct == "global"}
    macros |= {name for (struct, _), found in known.scoped.items() if struct == "global" for name, _ in found.values()}
    fields = {name for name, _ in known.fields.values()} | {name for (struct, _), found in known.scoped.items()
                                                             if struct != "global" for name, _ in found.values()}
    clashes = sorted((fields | set(known.structs) | {struct.upper() for struct in known.structs}) & macros)
    if clashes:
        raise SystemExit(f"{SYMBOLS.name}: fields or structures named like a variable, table or register: "
                         + ", ".join(clashes))


def object_families(known, names):
    """({entry: family}, {entry: family}, scoped targets): the object a function of a family runs on is that
    family's, the longest family (scoped object lines) whose name starts the function's; the same for the
    families' own names of the work RAM (scoped global lines). A family's own name for a variable that says
    nothing of what it points at reads as a number in the family's code, whatever the variable's own line says"""
    object_names = sorted({family for (struct, family) in known.scoped if struct == "object"}, key=len, reverse=True)
    global_names = sorted({family for (struct, family) in known.scoped if struct == "global"}, key=len, reverse=True)
    families, global_families = {}, {}
    for entry, name in names.items():
        family = next((family for family in object_names if name == family or name.startswith(family + "_")), None)
        if family is not None:
            families[entry] = family
        family = next((family for family in global_names if name == family or name.startswith(family + "_")), None)
        if family is not None:
            global_families[entry] = family
    scoped_targets = dict(known.scoped_targets)
    for (struct, family), found_names in known.scoped.items():
        if struct == "global":
            for address, (_, kind) in found_names.items():
                scoped_targets.setdefault(("global", family, address), (None, int(kind[1:])))
    return families, global_families, scoped_targets


def piece_names():
    """{address: name} of the pieces of the program's data the assets hold (assets/data/layout.txt, which
    tools/extract_assets.py writes): the names the tables the C reads take. The pieces of the profile's
    PIECE_GROUPS_UNNAMED families give no name (a byte of code the program reads as data, which the C reaches only
    through the pointer that leads there: a number that equals its address is a number)"""
    layout = LAYOUT
    unnamed = set(getattr(game_profile, "PIECE_GROUPS_UNNAMED", ()))
    found = {}
    if not layout.exists():
        return found
    for line in layout.read_text(encoding="ascii").splitlines():
        parts = line.split()
        if len(parts) >= 2 and not line.startswith("#") and not (len(parts) >= 3 and parts[-1] in unnamed):
            found[int(parts[1], 16)] = parts[0]
    return found


def main(arguments):
    global SYMBOLS
    arguments = list(arguments)
    decompiler_emit.CHECKED_JUMPS = "--checks" in arguments
    out_dir = SOURCE
    variables_path = None
    for option in ("--out", "--symbols", "--variables", "--threads"):
        if option in arguments:
            position = arguments.index(option)
            value = Path(arguments[position + 1])
            del arguments[position:position + 2]
            if option == "--out":
                out_dir = value
            elif option == "--symbols":
                SYMBOLS = value
            elif option == "--threads":
                threads.COUNT = int(str(value))
            else:
                variables_path = value
    checking = "--check" in arguments
    stacks = "--stacks" in arguments
    tracing = "--trace" in arguments
    arguments = [argument for argument in arguments if argument not in ("--check", "--stacks", "--checks", "--trace")]
    configure()
    started = time.time()
    program = load_program(Path(arguments[0]) if arguments else ROOT / "rom")
    print(f"analysis:   {len(program.entries)} functions, {time.time() - started:.0f} s")
    if stacks:
        return report_stacks(program)
    if checking:
        return check(program)
    return write_c(program, out_dir, variables_path, tracing)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
