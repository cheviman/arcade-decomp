# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        decompile.py
Description: decompiles a Konami CPU program (the 053248's, banked) into readable C, one C function per original
             function
Version:     0.1.0
Created:     06-11-2026
Modified:    30-12-2026
Author:      Sebastian Toyos

Usage: python tools/decompile.py [rom folder or .zip] [--check] [--checks] [--trace] [--out DIR] [--symbols FILE]
                                 [--variables FILE] [--interfaces FILE]
       (the core's decompile.py runs this when the game's profile says DECOMPILER = "konami_cpu.decompile")
  --check     build every function's IR and report what does not lift or whose stack the C cannot follow, without
              writing anything
  --checks    a jump through a table with an index the table does not have stops the program (invalid_jump)
  --trace     every function and block reports itself when it runs (game_trace: the last ones are shown when the
              program stops)
  --out       where to write the C (src/ by default)
  --symbols   the names to use instead of symbols.txt
  --variables also list every function's local variables and the instructions that write them
  --interfaces write what each function takes and hands back, and the calls that read what one hands back
              themselves, by name (two versions of the program compare), instead of the C

The program goes through the decompiler the V60, 68000 and Z80 programs go through (decompiler/), with the Konami
CPU's profile (konami_cpu/function.KONAMI): konami_cpu/function.py splits it into functions from the static
analysis (symbols.txt, no traces) and lifts them, the passes work out what each one takes and hands back, D's bytes
are variables of their own where a function uses them apart (z80/pairs.py), and konami_cpu/emit.py writes them. It
writes src/: game.h (prototypes, file by file), ram.h (the variables, the tables, the board's registers, the
structures), the functions' files (symbols.txt's file lines lay them out; game_NN.c without them) and table.c (the
code the board runs by address: the reset and the interrupts' handlers; the registry of the tables the game loads
by name). Beside the build, in build/decompile/: index.txt (where each function is, its callers and callees, how
much of it the scenarios ran) and unnamed_addresses.txt.

Before the C, the split is settled against the stack (settle): code two functions share that runs on a stack its
callers pushed goes back into each of them, and an entry that runs on a stack the code reaching it pushed (the
cases of a table its dispatcher pushed for, a stretch of a routine a table names by mistake) is that code's own
(function.Program.weaken); one that stays a function of its own though its stack cannot be followed (only a
mistaken table leads to it) is written as lost_stack().

The functions the board puts its own in place of (runtime/replaced.txt, a name a line: the boot's ROM test's sum,
which reads the program's code) are written as BOARD_ORIGINAL(name), and declared both ways in game.h; those a port's
console build puts its own in place of (console/replaced.txt, where the port has one), as CONSOLE_ORIGINAL(name).

Where the profile has BOARD_CALLS, the C calls no board (decompiler/board_calls.py): ram.h has none of its registers,
table.c gives the game's start, its frame's routine and the one that follows the sprites' taking (game_entry,
game_frame_routine, game_sprites_taken), and the functions that only serve the board are apart, in src/board/, for
reading.

Where it has LEFTOVERS, the last step over the C is decompiler/leftovers.py: the halves of a value put together again,
the results written back as they were, and the like, gone where the function shows they say nothing.

Where it has HANDED, decompiler/handed.py follows it: the globals of what the registers carry (decompiler/carried.py) are
parameters of the routines that read them, and the game has none.

Where it has DEMAND, the next step is decompiler/demand.py (with decompiler/steady.py): the results, the parameters and
the pointers to a caller's variable that no one reads, or that hand back what they were given, are gone. And where it has
RECORDS, decompiler/records.py follows it: the addresses of the data's records are pointers to them.
"""
import collections
import copy
import dataclasses
import re
import sys
import tempfile
import time
import types
from collections import Counter
from pathlib import Path

import check_handed_values  # noqa: E402
import game_profile  # noqa: E402  (the game's: its root, its ROM set, its settings)
from decompile import call_results, fewer_controls, fewer_write_backs, grouped_prototypes  # noqa: E402
from decompile import name_params_by_use  # noqa: E402
from decompile import replaced_functions, source_files, twin, write_sources, write_variables  # noqa: E402
from decompiler import board_calls  # noqa: E402
from decompiler import by_name, complete, variants  # noqa: E402
from decompiler import carried  # noqa: E402
from decompiler import cleanup  # noqa: E402
from decompiler import conditions  # noqa: E402
from decompiler import copies  # noqa: E402
from decompiler import cpu  # noqa: E402
from decompiler import data_comments  # noqa: E402
from decompiler import dataflow  # noqa: E402
from decompiler import demand  # noqa: E402
from decompiler import direct  # noqa: E402
from decompiler import records  # noqa: E402
from decompiler import emit as decompiler_emit  # noqa: E402
from decompiler import expressions  # noqa: E402
from decompiler import handed  # noqa: E402
from decompiler import high_params  # noqa: E402
from decompiler import joined_halves  # noqa: E402
from decompiler import knownbits  # noqa: E402
from decompiler import leftovers  # noqa: E402
from decompiler import memory  # noqa: E402
from decompiler import native  # noqa: E402
from decompiler import open_ram  # noqa: E402
from decompiler import plainer  # noqa: E402
from decompiler import pointers  # noqa: E402
from decompiler import preserved  # noqa: E402
from decompiler import sign_tests  # noqa: E402
from decompiler import signatures  # noqa: E402
from decompiler import stack  # noqa: E402
from decompiler import structure  # noqa: E402
from decompiler import variables  # noqa: E402
from decompiler import wide_shifts  # noqa: E402
from decompiler import wide_sums  # noqa: E402
from decompiler.function import Block, Function  # noqa: E402
from decompiler.gotos import GotoError  # noqa: E402
from v60 import ir  # noqa: E402
from z80 import pairs  # noqa: E402
import disassemble  # noqa: E402

from . import analysis  # noqa: E402
from . import blocks  # noqa: E402
from . import emit  # noqa: E402
from . import function as functions  # noqa: E402

ROOT = game_profile.ROOT
SYMBOLS = game_profile.SYMBOLS
REPORTS = game_profile.DECOMPILE_REPORTS
CREATED = getattr(game_profile, "DECOMPILED", "06-11-2026")    # when src/ was first written
IDENTIFIER = re.compile(r"[A-Za-z_][A-Za-z0-9_]*\Z")
REGISTERS = {name: index for index, name in functions.KONAMI.register_names.items()}    # param and local lines
# the profile's CARRIED_REGISTERS, off by default: what the registers carry from one function to a later one that no
# call links to it (decompiler/carried.py: the object lists' runners hand their handlers what the handler before left
# in Y) is in global variables, part by part, the rest in locals and parameters, as the 68000's driver does
CARRIED = getattr(game_profile, "CARRIED_REGISTERS", False)
# the registers that can carry something (A and B are D's bytes; S, DP and PC are no values of the program)
# (the profile's CARRIED_REGISTER_NAMES: which of them, all four by default)
CARRIED_REGISTERS = tuple(REGISTERS[name]
                          for name in getattr(game_profile, "CARRIED_REGISTER_NAMES", ("x", "y", "u", "d")))
# the virtual registers that hold the carried parts: VIRTUAL_BASE + the register (past LEFT_CALLER, 33), and those of
# what a function hands from routine to routine ("register y NAME FUNCTION"), one after another from SEEDED_BASE
VIRTUAL_BASE = 40
SEEDED_BASE = 56
# names the runtime the decompiled code includes already uses (game/support.h)
TAKEN = {"frame_wait", "take_interrupts", "firq_point", "set_lines", "enable_irq", "disable_irq", "enable_firq",
         "disable_firq", "and_mask", "or_mask", "restore_mask", "interrupt_mask", "lost_stack", "illegal_opcode",
         "game_entry", "game_irq", "game_firq", "game_tables", "game_table_count", "game_pointer_tables", "game_pointer_table_count",
         "invalid_jump", "main", "mem_read8", "mem_read16", "mem_write8", "mem_write16", "ram", "data_at", "data_record",
         "data_list", "data_place", "data_record_of", "data_list_of", "data_record_beside", "data_record_at", "data_bytes_of",
         "data_bytes_from", "object_in_data",
         *blocks.NAMES} | {name for names in getattr(game_profile, "BOARD_PLACES", {}).values() for name in names.values()}
SETTLE_ROUNDS = 30


def configure():
    """The Konami CPU's profile, and the program's own: no registers it keeps for the whole program, no handler
    slots; a read of the board's devices (0000-3FFF) stays even where its value goes unused (the watchdog, the
    Z80's interrupt, the ports polled), but for its RAM where reading only reads (the profile's PLAIN_BOARD_RAM) and for
    a field of what a pointer points at; D's bytes in A and B, big endian"""
    cpu.use(functions.KONAMI)
    plain = tuple(getattr(game_profile, "PLAIN_BOARD_RAM", ()))
    cleanup.EFFECT_READS = lambda address: (address & 0xFFFF) < 0x4000 \
        and not any(start <= address & 0xFFFF < end for start, end in plain + emit.SPARE_RAM)
    cleanup.FIELD_OFFSETS = 0x100
    signatures.CONTEXT = ()
    signatures.SCRATCH_CONTEXT = {}
    signatures.CONSTANT = {}
    signatures.INITIAL = {}
    dataflow.HANDLER_SLOTS = ()
    dataflow.WORKLIST = True
    structure.COPIED_ENTRIES = True
    structure.MORE_WAYS = False
    expressions.PARTS_INLINED = True
    variables.KEPT_PARTS_LATE = False    # (a part written that keeps the rest is a new value)
    data_comments.UNUSED_SLOTS = data_comments.SET_APART = False    # (no host parts; the comments as they are given)
    expressions.SHIFTED_OUT_PARTS = True
    expressions.JOINED_SHIFTS = getattr(game_profile, "JOINED_SHIFTS", False)
    # (the profile's data flow settings, as the 68000's (m68000/decompile.py), off by default: what a function reads
    # to hand back a register, part by part; a register written with an operation that leaves some of its parts writes
    # only the others; what a function hands back is what its callers read once everything is known; a web
    # symbols.txt names twice takes the name of its definition first in the program)
    dataflow.SUMMARY_PARTS = getattr(game_profile, "PASSES_BY_PART", False)
    dataflow.UNCHANGED_PARTS = getattr(game_profile, "UNCHANGED_PARTS", False)
    dataflow.NARROW_OUTPUTS = getattr(game_profile, "NARROW_OUTPUTS", False)
    # (and the least outputs: what some caller reads, not what handlers hand back to each other through their tables)
    dataflow.LEAST_OUTPUTS = getattr(game_profile, "LEAST_OUTPUTS", False)
    variables.CHOSEN_IN_ORDER = getattr(game_profile, "CHOSEN_IN_ORDER", False)
    knownbits.SIGN_EXTENSIONS = True
    decompiler_emit.WIDENED_INDEXES = False
    decompiler_emit.NARROW_STORE_PARTS = True
    decompiler_emit.DEAD_FLAG_RESULTS = True    # (a call's carry nothing reads: the call alone)
    pairs.PAIRS = {functions.D: (functions.A, functions.B)}
    pairs.BYTES = {functions.A: "a", functions.B: "b"}
    pairs.BIG_ENDIAN = True
    # (a branch on a flag its own block set reads what the flag was set to where that is no comparison: the bit a
    # shift put out, LSR then BCC; as the Z80's sound program does; but an overflow stays a flag of its own, which
    # reads better than the long sum that works it out)
    conditions.DIRECT_FLAGS = True
    conditions.DIRECT_FLAG_DEFINITION = lambda definition: not any(
        isinstance(node, ir.Op) and node.name in ("overflow_add", "overflow_sub") for node in ir.walk(definition))


def opposite_comparisons(function):
    """A branch on an unsigned comparison being false, "x < y == 0" (BCC on the carry of a sum or a difference, read
    as the flag's definition), as the opposite comparison, "y <= x"; and a byte widened to D and shifted right by its
    width or more (D's high byte where A is 0, the carry out of its bit 15), as the 0 it is"""
    def opposite(node):
        if isinstance(node, ir.Op) and node.name == "eq" and node.args[1] == ir.Const(0, 1):
            inner = node.args[0]
            if isinstance(inner, ir.Op) and inner.name in ("ult", "ule"):
                return ir.op("ule" if inner.name == "ult" else "ult", (inner.args[1], inner.args[0]), 1)
        return None

    def shifted_out(node):
        if isinstance(node, ir.Op) and node.name == "shr" and isinstance(node.args[1], ir.Const):
            value = node.args[0]
            if isinstance(value, ir.Op) and value.name == "zext" and node.args[1].value >= value.args[0].bits:
                return ir.Const(0, node.bits)
        return None
    for block in function.blocks.values():
        if isinstance(block.end, ir.Branch):
            block.end.condition = ir.rebuild(block.end.condition, opposite)
        for statement in block.statements + [block.end]:
            ir.map_statement(statement, shifted_out)
    expressions.simplify_function(function)


def load_program(source):
    image = game_profile.rom.build_program(game_profile.rom.load_set(source))
    return functions.Program(image, analysis.load_symbols(SYMBOLS))


def caller_frame_read(function, own=True):
    """The offset of a slot of its caller's the function reads (what is past its return address; or the return
    address, but where a function of its own ('own': not a stretch the split of shared code made) returns past its
    caller: PULLS D,PC, D the return address), or None"""
    for block in function.blocks.values():
        for statement in block.statements + [block.end]:
            for expression in ir.statement_expressions(statement):
                for node in ir.walk(expression):
                    if isinstance(node, ir.Stack) and node.offset >= 0 and (
                            node.offset >= cpu.current.return_address_bytes or not function.exits_caller or not own):
                        return node.offset
    return None


def overlapping_slots(function):
    """True if two of the function's stack slots overlap without being the same (a word read across two pushes, or
    a byte of a pushed word): its stack stays a byte at a time"""
    found = set()
    for block in function.blocks.values():
        for statement in block.statements + [block.end]:
            if isinstance(statement, ir.SetStack):
                found.add((statement.offset, statement.bits))
            for expression in ir.statement_expressions(statement):
                for node in ir.walk(expression):
                    if isinstance(node, ir.Stack):
                        found.add((node.offset, node.bits))
    covered = {}
    for offset, bits in found:
        for byte in range(offset, offset + bits // 8):
            covered.setdefault(byte, set()).add((offset, bits))
    return any(len(slots) > 1 for slots in covered.values())


def build_all(program):
    """{entry: Function} with its stack's slots, and {entry: why the C cannot follow its stack}"""
    builder = functions.Builder(program)
    built, failures, unfollowed = {}, [], {}
    for entry in sorted(program.entries):
        try:
            function = builder.build(entry)
        except functions.Unsupported as problem:
            failures.append((entry, str(problem)))
            continue
        built[entry] = function
        try:
            stack.analyse(function)
        except stack.StackError as problem:
            unfollowed[entry] = str(problem)
            continue
        left = stack.leftovers(function)
        if left:
            unfollowed[entry] = f"{len(left)} statements still use S, the first: {left[0]}"
            continue
        offset = caller_frame_read(function, entry in program.base_entries)
        if offset is not None:
            unfollowed[entry] = f"reads its caller's stack at {offset:+d}"
        elif entry not in program.byte_stack and overlapping_slots(function):
            unfollowed[entry] = "bytes"
    return built, failures, unfollowed


def settle(program, report=print):
    """The split of the program, settled against the stack (see the module's notes): (built, failures,
    unfollowed) of the last round"""
    for number in range(SETTLE_ROUNDS):
        built, failures, unfollowed = build_all(program)
        bytes_now = {entry for entry, why in unfollowed.items() if why == "bytes"}
        if bytes_now:
            report(f"settle {number}: {len(bytes_now)} functions whose stack stays a byte at a time")
            program.byte_stack |= bytes_now
            continue
        bad = set(unfollowed)
        split = bad & (program.entries - program.base_entries)
        owners = {entry for entry in bad - program.weak
                  if any(place in program.table_inner and place != entry for place in program.bodies[entry])}
        table_owners = {entry for entry in owners
                        if entry in program.analysis.from_table and entry not in program.analysis.functions}
        culprits = {place for entry in owners - table_owners for place in program.bodies[entry]
                    if place in program.table_inner and place != entry}
        new_weak = bad - split - program.weak
        report(f"settle {number}: {len(built)} functions, {len(unfollowed)} whose stack the C cannot follow")
        if split:
            program.drop_split(split)
        elif table_owners or culprits:
            program.weaken(table_owners, untabled=culprits)
        elif new_weak:
            program.weaken(new_weak)
        else:
            return built, failures, unfollowed
    raise SystemExit("the split of the program does not settle against the stack")


def references(built):
    """The entries some call, tail call or switch of 'built' reaches"""
    found = set()
    for function in built.values():
        for block in function.blocks.values():
            for statement in block.statements + [block.end]:
                if isinstance(statement, ir.Call):
                    found |= {statement.target} if statement.target is not None else set(statement.choices)
                elif isinstance(statement, ir.TailCall):
                    found.add(statement.target)
    return found


def lost_stack_function(entry, name):
    """A function the C cannot follow the stack of, which only a mistaken table reaches: it stops the program"""
    function = Function(entry, name)
    effect = ir.Effect("lost_stack", (ir.const(entry, 32),))
    effect.origin = entry
    end = ir.Return()
    end.origin = entry
    function.blocks[entry] = Block(entry, [effect], end, [entry])
    function.exits_caller = False
    return function


def finish_split(program, built, unfollowed):
    """The weak entries nothing reaches any more go (their code is their dispatcher's own); the others whose stack
    cannot be followed become lost_stack functions"""
    reached = references(built) | set(program.handlers)
    for entry in sorted(program.weak):
        if entry in built and entry not in reached:
            del built[entry]
            program.entries.discard(entry)
            program.bodies.pop(entry, None)
    for entry, why in unfollowed.items():
        if entry not in built:
            continue
        if entry not in program.weak:
            raise SystemExit(f"{entry:06X}: the C cannot follow its stack: {why}")
        built[entry] = lost_stack_function(entry, program.names[entry])
    program.names = {entry: name for entry, name in program.names.items() if entry in program.entries}


def pointed_spans(known, rom):
    """{(structure, offset): (first, last)}: where the pointers the records of the program's data hold at an offset point
    at one, by the tables of those records ('rom': the program's bytes); none of a structure with a table of a length
    symbols.txt does not say"""
    found = {}
    tables = {}
    for address, (_, struct) in known.record_tables.items():
        tables.setdefault(struct, []).append((address, known.counts.get(address)))
    for (struct, offset), target in known.targets.items():
        rows = tables.get(struct, [])
        if struct not in known.rom_structs or target[1] != 16 or not rows or None in [count for _, count in rows]:
            continue
        size = known.structs[struct]
        held = [rom[at] << 8 | rom[at + 1] for address, count in rows
                for at in range(address + offset, address + offset + size * count, size)]
        found[struct, offset] = min(held), max(held)
    return found


def sum_folds(known, rom=None):
    """What makes one sum of the ones a function does by parts (decompiler/wide_sums.py), for a function and its name:
    'known' says where the game keeps words, and what the parameters point at; 'rom', the program's bytes, what
    the records of its data point at"""
    spans = pointed_spans(known, rom) if rom is not None else {}
    arrays = getattr(game_profile, "STRUCT_ARRAYS", {})
    start, end = emit.WORK_RAM_AREA
    families = [family for struct, family in known.scoped if struct == "global"]

    def folds(function, name):
        family = max((one for one in families if name == one or name.startswith(one + "_")), key=len, default=None)
        own = known.scoped.get(("global", family), {})

        def word_at(address):
            if address[0] != "c":
                return True    # (a record's field: its two bytes and the fraction after them)
            declared = own.get(address[1]) or known.variables.get(address[1])
            return declared is not None and declared[1].endswith("16")

        records, held = {}, {}
        for (function_name, register), struct in known.param_structs.items():
            struct = struct.split(".")[0]
            if function_name == name:
                held.update({(register, offset): span for (owner, offset), span in spans.items() if owner == struct})
            if function_name != name or struct in known.rom_structs or struct not in known.structs:
                continue
            size = known.structs[struct]
            first, count = arrays.get(struct, (start, None))
            records[register] = first, (first + count * size if count else end - size) - 1
        done, left = wide_sums.fold(function, word_at, functions.lift.S, records, held)
        # (... and D's shifts, and its sums with a byte, that it does a byte at a time)
        for block in function.blocks.values():
            done += wide_shifts.join(block, functions.D)
        sign_tests.join(function)    # (and a signed comparison whose overflow both its sides ask for)
        done_at = set(done)
        return done, [(origin, why) for origin, why in left if origin not in done_at]
    return folds


def interrupt_handlers(program):
    """The FIRQ's and the IRQ's handlers"""
    fixed = program.analysis.view(None)
    return sorted({analysis.place_of(None, fixed.r16(vector)) for vector in functions.INTERRUPT_VECTORS})


def open_entries(program, built):
    """The functions nothing reaches: no call, tail call or switch leads to them, and no vector"""
    reached = references(built) | set(program.handlers)
    for function in built.values():
        for block in function.blocks.values():
            if isinstance(block.end, ir.Switch):
                reached |= {target for target in block.end.cases.values() if not isinstance(target, tuple)}
    return {entry for entry in built if entry not in reached}


def declared_results(program, open_set):
    entries = {name: entry for entry, name in program.names.items()}
    found = {}
    for function_name, register in disassemble.load_names(SYMBOLS, REGISTERS).results:
        entry = entries.get(function_name)
        if entry is None:
            raise SystemExit(f"{SYMBOLS.name}: a result of {function_name}, which is no function")
        if entry not in open_set:
            raise SystemExit(f"{SYMBOLS.name}: a result of {function_name}, whose callers say what it hands back")
        found.setdefault(entry, set()).add(register)
    return found


def declared_unread(program):
    """symbols.txt's unread lines: {entry: {register number}}, the registers a function reads before setting them only
    on paths the game never takes (request_absent_player_palettes of the 2 players version hands palette_request U,
    which only its kind 1 reads, with kind 2): no parameter, they start at 0, as decompile.py's"""
    entries = {name: entry for entry, name in program.names.items()}
    found = {}
    for function_name, register in disassemble.load_names(SYMBOLS, REGISTERS).unread:
        entry = entries.get(function_name)
        if entry is None:
            raise SystemExit(f"{SYMBOLS.name}: an unread register of {function_name}, which is no function")
        found.setdefault(entry, set()).add(register)
    return found


def zero_unread(flow):
    """The unread registers (signatures.UNREAD) start at 0 in their functions: the data flow takes them for no input"""
    for entry, registers in signatures.UNREAD.items():
        flow.zeroed[entry] = flow.zeroed.get(entry, set()) | {("r", register) for register in registers}


def caller_exits_always_said(built, exiting):
    """A function that may return past its caller (stack.link_caller_exits: PULLS D,PC) sets LEFT_CALLER on that way
    out; on its others it clears it, so that whether it did is a result it always hands back, not a value it passes
    on from its caller"""
    for entry in exiting:
        function = built.get(entry)
        if function is None:
            continue
        for block in function.blocks.values():
            end = block.end
            if isinstance(end, ir.Return) and not getattr(end, "leaves_caller", False) \
                    or isinstance(end, ir.TailCall) and end.target not in exiting:
                clear = ir.SetReg(stack.LEFT_CALLER, ir.const(0))
                clear.origin = getattr(end, "origin", None)
                block.statements.append(clear)


def caller_exits_consumed(built, exiting):
    """A call that returned past its caller (stack.link_caller_exits' "left" blocks) returns the function it was made
    from at once, to its own caller, which goes on as after any return: there LEFT_CALLER is cleared, so that a
    caller further up never takes it for a return past itself (07A5E3: an object handler's PULLS D,PC under 07B5DD
    made the step dispatch at 07A3B7 return). The functions that may return past their caller clear it on those
    ways already (caller_exits_always_said)."""
    for entry, function in built.items():
        if entry in exiting:
            continue
        for label, block in function.blocks.items():
            if isinstance(label, tuple) and label[0] == "left":
                clear = ir.SetReg(stack.LEFT_CALLER, ir.const(0))
                clear.origin = getattr(block.end, "origin", None)
                block.statements.insert(0, clear)


def analyse(program, built):
    """The returns past a caller, preserved registers and the data flow summaries, in place (the stack's slots are
    settle's)"""
    exiting = stack.link_caller_exits(built)
    caller_exits_always_said(built, exiting)
    caller_exits_consumed(built, exiting)
    flow = dataflow.Program(built, program.analysis, interrupt_handlers(program), signatures.CONTEXT)
    signatures.OPEN = open_entries(program, built)
    flow.declared = declared_results(program, signatures.OPEN)
    signatures.UNREAD = declared_unread(program)
    zero_unread(flow)
    flow.solve()
    # (with CARRIED, the registers that can carry something are never taken for put back: a PUSHS Y ... PULLS Y around
    # code that hands on what Y carries is a save and a restore of that global, which the C keeps as code)
    kept = [register for register in cpu.current.registers if not (CARRIED and register in CARRIED_REGISTERS)]
    while sum(len(preserved.analyse(function, flow.call_writes, registers=kept, context=signatures.CONTEXT))
              for function in built.values()):
        flow.solve()
    changed = sum(conditions.recover(function, flow) for function in built.values())
    if changed:
        flow.reset()
        flow.solve()
    flow.shrink_outputs()    # (LEAST_OUTPUTS: what handlers hand back to each other with no caller that reads it)
    flow.conditions_recovered = changed
    return flow


def statements_with(function, name):
    """The statements of 'function' with an operator 'name' in them, for a message"""
    found = []
    for block in function.blocks.values():
        for statement in block.statements + [block.end]:
            if any(isinstance(node, ir.Op) and node.name == name
                   for expression in ir.statement_expressions(statement) for node in ir.walk(expression)):
                found.append(f"{getattr(statement, 'origin', 0) or 0:06X} {str(statement)[:160]}")
    return "".join("\n      " + line for line in found[:4])


def bytes_handed_over(program, built, flow, found):
    """A function that takes a number in A has A for its parameter, not D (decompiler/high_params.py), and the data flow
    and the signatures are solved again: (flow, signatures, the functions, the statements that take A out of D)"""
    moved = high_params.taking_high_byte(flow, built, found, functions.D)
    before = {entry: copy.deepcopy(built[entry].blocks) for entry in high_params.changing(flow, built, moved)}
    put = high_params.apply(flow, built, moved, functions.D, functions.A)
    if not moved:
        return flow, found, moved, put
    same_as_before(program.names, flow, built, before, set(moved), (functions.D, functions.A))
    recovered = flow.conditions_recovered
    flow = dataflow.Program(built, program.analysis, interrupt_handlers(program), signatures.CONTEXT)
    flow.declared = declared_results(program, signatures.OPEN)
    flow.solve()
    flow.shrink_outputs()
    flow.conditions_recovered = recovered
    return flow, signatures.compute(flow), moved, put


def same_as_before(names, flow, built, before, taking=frozenset(), pair=None):
    """Stops if one of the functions of 'before' ({entry: its blocks before a change}) does not do what it did
    (check_handed_values.py)"""
    differing = {names[entry]: found for entry, blocks in before.items()
                 for found in [check_handed_values.compare(flow, built[entry], blocks, taking, pair)] if found}
    print(f"            {len(before)} functions run before and after from random states: {len(differing)} differ")
    if differing:
        raise SystemExit("\n".join(f"  {name}: {found}" for name, found in sorted(differing.items())))


def carry(program, built, flow, found):
    """What the registers carry from one function to a later one in the virtual registers, global variables in C
    (decompiler/carried.py), and the data flow and signatures solved again with them: (flow, signatures, {register:
    (the register it carries, the function that hands it on or None)}), as m68000/decompile.py's carry"""
    carried.CUT_OWN_PORTS = getattr(game_profile, "CARRIED_CUTS", False)
    known = disassemble.load_names(SYMBOLS, REGISTERS)
    by_name = {name: entry for entry, name in program.names.items()}
    seeds = []
    for (function_name, index) in sorted(known.carried_seeds):
        if function_name not in by_name:
            raise SystemExit(f"{SYMBOLS.name}: a register line for '{function_name}', which is no function")
        seeds.append((by_name[function_name], index))
    found_carried = carried.Analysis(flow, built, found, by_value(found), CARRIED_REGISTERS, seeds=seeds)
    virtual = {(index, None): VIRTUAL_BASE + index for index in CARRIED_REGISTERS}
    for number, key in enumerate(sorted(key for key in found_carried.carried_groups() if key[1] is not None)):
        virtual[key] = SEEDED_BASE + number
    if max(virtual.values()) >= 64:
        raise SystemExit("more carried registers than the decompiler numbers")
    # a function that puts a register back gives its callers what they had: the virtual register too, which is a
    # global the code it calls in between may change, so none of that may happen
    carrying = found_carried.carried_parts()
    for entry, function in built.items():
        for index in set(getattr(function, "preserved", ())) & set(carrying):
            if found_carried.carries_through(function, index):
                raise SystemExit(f"{entry:06X} puts back {cpu.current.register_names.get(index)}, part of which the "
                                 "code it runs carries")
    moved = found_carried.split(built, virtual)
    if not moved:
        return flow, found, {}
    used = {number: key for key, number in virtual.items() if number in moved}
    for function in built.values():
        kept = set(getattr(function, "preserved", ()))
        function.preserved = kept | {number for number, key in used.items() if key[0] in kept}
    profile = cpu.current
    globals_named = {}
    for number, (index, seed) in used.items():
        name = known.registers.get(index) if seed is None else known.carried_seeds.get((program.names[seed], index))
        globals_named[number] = name or (f"carried_{profile.register_names.get(index)}"
                                         + ("" if seed is None else f"_{program.names[seed]}"))
    cpu.use(dataclasses.replace(profile, registers=profile.registers + tuple(sorted(used)),
                                register_bits={**profile.register_bits, **{number: 16 for number in used}},
                                variable_names={**profile.variable_names, **globals_named}))
    signatures.CONTEXT = tuple(sorted(used))
    signatures.SCRATCH_CONTEXT = {number: 0 for number in used}
    recovered = flow.conditions_recovered
    flow = dataflow.Program(built, program.analysis, interrupt_handlers(program), signatures.CONTEXT)
    flow.context = frozenset(("r", virtual[key], part) for key, parts in found_carried.carried_groups().items()
                             if key in virtual and virtual[key] in used for part in parts)
    flow.declared = declared_results(program, signatures.OPEN)
    zero_unread(flow)
    flow.solve()
    flow.shrink_outputs()
    flow.conditions_recovered = recovered
    return flow, signatures.compute(flow), {number: (key[0], None if key[1] is None else program.names[key[1]])
                                            for number, key in sorted(used.items())}


def halves_joined(function, flow, results, function_name, known, halved):
    """decompiler/joined_halves.py over a function: the values it keeps in two bytes only because D is split in it, or the
    stack kept a byte at a time, are one variable, called what symbols.txt calls the two halves of (speed_high, speed_low:
    speed). Run before and after from random states; stops if it does something else. 'halved' gets {entry: what join
    returns}"""
    given = {(spot, value): name for (owner, spot, value), name in known.locals.items() if owner == function_name}
    before = copy.deepcopy(function.blocks)
    done = joined_halves.join(flow, function, results, {functions.D: (functions.A, functions.B)}, given)
    if done:
        differs = check_handed_values.compare(flow, function, before, any_way=60)
        if differs:
            raise SystemExit(f"  {function_name}, its halves joined: {differs}")
        halved[function.entry] = done
        for spot, value, name, handed in done:
            if name is not None and not (handed and (function_name, spot, value) in known.locals):
                known.locals[(function_name, spot, value)] = name
    return done


def byte_in_place(function, flow, results, function_name):
    """decompiler/high_params.py's low_in_place over a function: a byte that comes in D's low half is read there, not from a
    copy in B. Run before and after from random states; stops if it does something else. True if something changed"""
    before = copy.deepcopy(function.blocks)
    if not high_params.low_in_place(flow, function, results, functions.D, functions.B):
        return False
    differs = check_handed_values.compare(flow, function, before, any_way=60)
    if differs:
        raise SystemExit(f"  {function_name}, its byte read where it comes: {differs}")
    return True


def names_of_bytes(known, names, moved, put):
    """What symbols.txt says of D where A is handed over instead (bytes_handed_over), said of A too, but for what it says
    of A itself"""
    whole, byte = f"r{functions.D}", f"r{functions.A}"
    for entry in moved:
        function_name = names[entry]
        if (function_name, functions.D) in known.params:
            known.params.setdefault((function_name, functions.A), known.params[(function_name, functions.D)])
    spots = {getattr(statement, "origin", None) for statement in put} | {"entry"}
    for (function_name, spot, value), name in list(known.locals.items()):
        if value == whole and spot in spots:
            known.locals.setdefault((function_name, spot, byte), name)


# added to an instruction's address: a place of its own for what the decompiler puts before it (follow_carried)
OWN_PLACE = 0x1000000


def carried_by_name(built, flow, found, known, names, carrying):
    """A function symbols.txt has a param line with a type for, of a register whose value is carried to it (a global in
    C, carry): that value is a variable of the function's, by the line's name and type, taken from the global where the
    function starts ("cells = leftover_y;"), and read in place of the global wherever the two surely hold the
    same. In place; returns the functions"""
    done, before = [], {}
    entries_by_name = {name: entry for entry, name in names.items()}
    for virtual, (register, seed) in carrying.items():
        if seed is not None:
            continue
        for (function_name, index), struct in sorted(known.param_structs.items()):
            entry = entries_by_name.get(function_name)
            if index != register or entry not in built:
                continue
            function, signature = built[entry], found[entry]
            # (one that reads the register before it sets it has it for a parameter, or starts it at 0; in the others
            # nothing the register holds is read where the function starts, nor where it goes back there)
            if ("r", register) in signature.params | signature.results | signature.zeroed \
                    or not any(isinstance(node, ir.Reg) and node.index == virtual
                               for block in function.blocks.values() for statement in block.statements + [block.end]
                               for expression in ir.statement_expressions(statement) for node in ir.walk(expression)):
                continue
            before[entry] = copy.deepcopy(function.blocks)
            place = follow_carried(function, flow, register, virtual)
            name = known.params[(function_name, index)]
            known.locals.setdefault((function_name, place, f"r{register}"), name)
            known.local_structs.setdefault((function_name, place, f"r{register}"), struct)
            done.append(entry)
    same_as_before(names, flow, built, before)
    return done


def follow_carried(function, flow, register, virtual):
    """The function with 'register' taken from the global 'virtual' where it starts, and read in its place wherever the
    two surely hold the same"""
    bits = cpu.current.register_bits[register]

    def is_register(node, index):
        return isinstance(node, ir.Reg) and node.index == index

    def same_after(statement, same):
        if isinstance(statement, ir.SetReg) and statement.index in (register, virtual):
            other = virtual if statement.index == register else register
            return is_register(statement.value, other) or same and is_register(statement.value, statement.index)
        written = flow.call_effect(statement)[1] if isinstance(statement, ir.Call) else \
            flow.effect(statement)[1] if isinstance(statement, ir.Effect) else ()
        return same and not any(variable[0] == "r" and variable[1] in (register, virtual) for variable in written)

    start = {function.entry: True}    # (block -> whether they hold the same as it starts, on every way to it)
    waiting = [function.entry]
    while waiting:
        label = waiting.pop()
        block, same = function.blocks[label], start[label]
        for statement in block.statements:
            same = same_after(statement, same)
        for successor in block.successors():
            new = successor == function.entry or same and start.get(successor, True)
            if start.get(successor) is not new:
                start[successor] = new
                waiting.append(successor)

    def change(node):
        return ir.Reg(register, node.bits) if is_register(node, virtual) else None

    for label, block in function.blocks.items():
        same = start.get(label, False)
        statements = []
        for statement in block.statements:
            after = same_after(statement, same)
            if same:
                ir.map_statement(statement, change)
            if not (same and isinstance(statement, ir.SetReg) and statement.index == register
                    and is_register(statement.value, register)):    # ("y = leftover_y;" where it is already)
                statements.append(statement)
            same = after
        block.statements = statements
        if same:
            ir.map_statement(block.end, change)
    taken = ir.SetReg(register, ir.Reg(virtual, bits))
    # (its own place where the function's first instruction sets the register too: "LDY #$2B,Y", whose name is another)
    taken.origin = function.entry
    if any(isinstance(statement, ir.SetReg) and statement.index == register
           and getattr(statement, "origin", None) == function.entry
           for block in function.blocks.values() for statement in block.statements):
        taken.origin += OWN_PLACE
    first = function.blocks[function.entry]
    first.statements = [taken] + first.statements
    return taken.origin


def by_value(found):
    arguments = {}
    for entry, signature in found.items():
        registers = {value[1] for value in signature.params - signature.results if value[0] == "r"}
        returned = next(iter(signature.results)) if len(signature.results) == 1 else None
        if returned is not None and returned[0] == "r" and returned in signature.params:
            registers.add(returned[1])
        arguments[entry] = registers
    return arguments


def check(program):
    built, failures, unfollowed = settle(program)
    ends = Counter(type(block.end).__name__ for function in built.values() for block in function.blocks.values())
    print(f"functions:  {len(built)}")
    print(f"blocks:     {sum(ends.values())}")
    print("block ends: " + ", ".join(f"{kind} {count}" for kind, count in ends.most_common()))
    print(f"weak:       {len(program.weak)} entries walked through, {len(program.table_inner)} of them through tables")
    print(f"problems:   {len(failures)}")
    for entry, problem in failures[:40]:
        print(f"  {entry:06X}  {problem}")
    reached = {}
    for entry, function in built.items():
        for block in function.blocks.values():
            for statement in block.statements + [block.end]:
                targets = [statement.target] if isinstance(statement, ir.TailCall) else                     ([statement.target] if statement.target is not None else list(statement.choices))                     if isinstance(statement, ir.Call) else []
                for target in targets:
                    reached.setdefault(target, set()).add(entry)
    print(f"unfollowed: {len(unfollowed)}")
    for entry in sorted(unfollowed):
        if entry in reached:
            print(f"  {entry:06X} reached from " + " ".join(f"{other:06X}" for other in sorted(reached[entry])))
    for entry, problem in sorted(unfollowed.items())[:40]:
        print(f"  {entry:06X}  {problem}{'  (weak)' if entry in program.weak else ''}")
    return 1 if failures else 0


def file_header(name, description):
    """The header every file of the project starts with, for a file this program writes."""
    return ("/**\n"
            f" *    Name:        {name}\n"
            f" *    Description: {description}\n"
            " *    Version:     0.1.0\n"
            f" *    Created:     {CREATED}\n"
            f" *    Modified:    {time.strftime('%d-%m-%Y')}\n"
            " *    Author:      Sebastian Toyos\n"
            " *\n"
            f" *    {game_profile.GAME}: the game's {game_profile.CPU} program decompiled into C by\n"
            " *    tools/decompile.py, with the names of symbols.txt.\n"
            " */\n")


def game_files(entries):
    return source_files(SYMBOLS, entries, lambda entry: entry, "game_{number:02}",
                        "the game's functions, part {number:02} (in the order of their places)")


def keyed_names(known):
    """symbols.txt's names with the program's data keyed as the decompiler names it (emit.PLACES + place)"""
    tables = {emit.PLACES + address: value for address, value in known.tables.items()}
    record_tables = {emit.PLACES + address: value for address, value in known.record_tables.items()}
    rom = set(known.tables) | set(known.record_tables)
    counts = {(emit.PLACES + address if address in rom else address): value for address, value in known.counts.items()}
    # (what a table leads to, under its key too: pointers.data_key finds it so)
    targets = {(("global", emit.PLACES + key[1]) if key[0] == "global" and key[1] in rom else key): value
               for key, value in known.targets.items()}
    # (... each of its elements, where the table says how many it has: one the code reads at its own fixed place)
    for address in rom:
        key = "global", emit.PLACES + address
        for number in range(1, known.counts.get(address, 0) if key in targets else 0):
            targets.setdefault(("global", key[1] + number * (targets[key][1] // 8)), targets[key])
    return known._replace(tables=tables, record_tables=record_tables, counts=counts, targets=targets)


def piece_names():
    """{key: name} of the pieces of the program's data, by where the ROM has each, as the extractor names them
    (tools/extract_assets.py): the names that the tables the C reads take"""
    import extract_assets      # (here, for what it puts in the path of the modules)
    return {emit.PLACES + place: name for name, place in extract_assets.places_of_pieces().items() if IDENTIFIER.match(name)}


def statement_accesses(statement):
    """(address, bits) of the memory a statement reads or writes (memory.accesses_of's, one statement)"""
    found = []
    if isinstance(statement, ir.Store):
        found.append((statement.address, statement.bits))
    for expression in ir.statement_expressions(statement):
        for node in ir.walk(expression):
            if isinstance(node, ir.Load):
                found.append((node.address, node.bits))
    return found


def keyed_accesses(built):
    """(address, bits) of every access, its program's addresses keyed as the bank of its function names them (in the
    fixed program, as the bank the CPU surely has at the statement's instruction: emit.statement_bank)"""
    found = []
    for entry, function in built.items():
        emit.current_bank = analysis.bank_of(entry)
        for block in function.blocks.values():
            for statement in block.statements + [block.end]:
                emit.statement_bank(statement)
                for address, bits in statement_accesses(statement):
                    if isinstance(address, ir.Const) and address.value >= analysis.WINDOW:
                        key = emit.canonical(address.value)
                        found.append((ir.const(key, 32) if key < emit.OUTSIDE else address, bits))
                        continue
                    parts = memory.based(address)
                    if parts is not None and parts[0] >= analysis.WINDOW:
                        key = emit.canonical(parts[0])
                        if key < emit.OUTSIDE:
                            found.append((ir.op("add", (ir.const(key, 32), ir.zext(parts[1], 32)
                                                        if parts[1].bits < 32 else parts[1]), 32), bits))
                            continue
                    found.append((address, bits))
    emit.current_bank = None
    emit.origin_bank = None
    return found


def cpu_addresses(lines):
    """Header lines with the NAME_ADDRESS of the program's data at its CPU address (what the program holds as a
    value), not at the key the decompiler names it by"""
    found = []
    for line in lines:
        match = re.match(r"#define (\w+_ADDRESS) 0x([0-9A-F]+)u$", line)
        if match and emit.PLACES <= int(match.group(2), 16) < emit.PLACES + emit.PROGRAM_SIZE:
            key = int(match.group(2), 16)
            line = f"#define {match.group(1)} 0x{emit.cpu_of_key(key):04X}u    /* {key - emit.PLACES:06X} */"
        found.append(line)
    return found


def by_record(texts, prototypes, parts, opened):
    """records.py's step: the program's C and prototypes; 'parts' takes what the game loads by name for it"""
    macros, words, sizes = {}, set(), {"uint8_t": 1, "int8_t": 1, "uint16_t": 2, "int16_t": 2, "uint32_t": 4, "int32_t": 4}
    for struct in pointers.ROM_STRUCTS:
        if struct in pointers.ELEMENTS:
            bits, signed = pointers.Layouts.TYPES[pointers.ELEMENTS[struct]]
            macros[struct.upper()] = f"{'' if signed else 'u'}int{bits}_t"
            if bits == 8 and not signed:
                macros[f"{struct.upper()}_16"] = "uint8_t"
                words.add(f"{struct.upper()}_16")
        else:
            macros[struct.upper()] = f"struct {struct}"
            sizes[f"struct {struct}"] = pointers.STRUCTS[struct]
    places = {name: None for key, name in parts.data_labels.items() if emit.PLACES <= key < emit.PLACES + emit.PROGRAM_SIZE}
    places.update({name: f"struct {struct}" for name, struct in pointers.RECORD_TABLES.values()})
    for item in parts.named.tables.values():
        places.pop(item.name, None)
        if item.indexed:
            places[item.name] = f"{'' if item.signed else 'u'}int{item.bits}_t"
    fields = collections.defaultdict(set)
    for kind, name in re.findall(r"^\t+(\w+) (\w+)(?:\[\w+\])?;", "\n".join([*parts.layouts(), *opened.structure.declarations()]), re.M):
        fields[name].add(kind)
    # (the data that is always there, and the functions that are not: those of the window)
    fixed = {name for key, name in parts.data_labels.items() if emit.PLACES + analysis.FIXED_START <= key < emit.PLACES
             + emit.PROGRAM_SIZE}
    fixed |= {item.name for item in parts.named.tables.values() if emit.PLACES + analysis.FIXED_START <= item.address}
    said = getattr(game_profile, "RECORDS", None)
    layouts = {f"struct {struct}": (kind, fields_of(struct, "\n".join(parts.layouts())))
               for word, kind in (("bytes", "uint8_t"), ("words", "uint16_t"))
               for struct in (said.get(word, ()) if isinstance(said, dict) else ())}
    texts, prototypes, parts.records = records.record_texts(
        texts, prototypes, macros, words, sizes, places, parts.handlers, fields,
        lambda key: (key - emit.PLACES if key >= emit.PLACES else key) < analysis.FIXED_START, fixed, layouts,
        said.get("functions", {}) if isinstance(said, dict) else {}, said.get("bank") if isinstance(said, dict) else None)
    # ... and the passes that write it as a person would (the profile's PLAINER; none by default)
    return plainer.plainer_texts(texts, prototypes, parts, opened, getattr(game_profile, "PLAINER", ()),
                                 Path(game_profile.__file__).parent / "plain_rules")


def fields_of(struct, declarations):
    """{field: (its offset, its type)} of a structure of the program's data, in the program's order"""
    # (write_program adds the big-endian order: here they are in a little-endian computer's, the last field first)
    found = re.search(rf"^struct {struct}\n\{{\n(.*?)\}};", declarations, re.S | re.M)
    if found is None or "#if" in found[1]:
        raise SystemExit(f"RECORDS: no structure {struct}")
    offset, fields = 0, {}
    for kind, name, many in reversed(re.findall(r"^\t+(\w+) (\w+)(?:\[(\w+)\])?;", found[1], re.M)):
        fields[name] = offset, kind
        offset += int(re.search(r"\d+", kind)[0]) // 8 * (int(many, 0) if many else 1)
    if offset != pointers.STRUCTS[struct]:
        raise SystemExit(f"RECORDS: the fields of {struct} are not its {pointers.STRUCTS[struct]} bytes")
    return fields


def without_unused_places(header, texts):
    """ram.h without the addresses of the program's data no C names by them"""
    outside = "\n".join(path.read_text(encoding="utf-8") for folder in ("include", "src")
                        for path in sorted((ROOT / "runtime" / folder).rglob("*.[ch]")))
    text = "\n".join([header, outside, *texts])
    count = collections.Counter(re.findall(r"\b\w+_ADDRESS\b", text))
    by_width = set(re.findall(r"\bTABLE(?:8|16)\((\w+)", text))
    lines = []
    for line in header.split("\n"):
        found = re.match(r"#define (\w+)_ADDRESS (0x[0-9A-F]+)u\b", line)
        if found is None or int(found[2], 16) < analysis.WINDOW or count[f"{found[1]}_ADDRESS"] > 1 or found[1] in by_width:
            lines.append(line)
    return "\n".join(lines)


def bytes_of(kind):
    """The bytes of a type of the C's: "struct hit_box", "uint16_t\""""
    return pointers.STRUCTS[kind[7:]] if kind.startswith("struct ") else int(re.search(r"\d+", kind)[0]) // 8


def as_pointers(lines, tables):
    """ram.h's lines with the tables whose entries are places as tables of pointers to what they are the places of (banks.py):
    {name: (key, which data, type, whether others follow)}"""
    left, found = set(tables), []
    for line in lines:
        match = re.match(r"#define (\w+) \(\(const \w+ \*\)(\w+)_data\)$", line)
        if match and match[1] == match[2] and match[1] in left:
            left.discard(match[1])
            line = f"#define {match[1]} ((const {tables[match[1]][2]} **){match[1]}_data)"
        found.append(line)
    if left:
        raise SystemExit(f"tables of pointers ram.h does not declare: {', '.join(sorted(left))}")
    return found


def table_registry(named, texts, records=(), places=()):
    """The C of the registry of the tables the game loads (those the functions read): each table's pointer, name,
    place (where the assets have it), the bytes of its elements (the loader turns each to the host's byte order) and how
    many the game reads (0: up to where the data ends). 'records': the program's data records.py gave a type, {name: (its key,
    type, whether it is read past its first record)}; 'places': those the C has as pointers (as_pointers), in a registry of
    their own"""
    places = dict(places)
    used = set(re.findall(r"[A-Za-z_]\w*", "\n".join(texts.values())))
    loaded = [(key, name) for key, name in named.loaded_tables() if name in used]
    loaded += [(key, name) for name, (key, _, _) in dict(records).items()]
    loaded.sort()
    lines = [f"const void *{name}_data;" for _, name in loaded]
    loaded = [(key, name) for key, name in loaded if name not in places]
    lines += ["", "/* the tables the game loads from its assets: their names, places, pointers and the bytes of their",
              "   elements (the loader puts each element in the host's byte order), and how many the game reads (0: up to where",
              "   the data ends) */",
              "const game_table game_tables[] =", "{"]
    for key, name in loaded:
        length = 0
        item = named.tables.get(key)
        size = item.bits // 8 if item is not None else 1
        if item is None and key in pointers.RECORD_TABLES:
            size = pointers.STRUCTS[pointers.RECORD_TABLES[key][1]]    # (a record at a time)
        if name in records:
            size = bytes_of(records[name][1])
            length = 0 if records[name][2] else size
        lines.append(f"\t{{ \"{name}\", 0x{key - emit.PLACES:06X}u, &{name}_data, {size}, {length} }},")
    if not loaded:
        lines.append("\t{ 0, 0, 0, 0, 0 },")
    lines += ["};", "", f"const size_t game_table_count = {len(loaded)};"]
    pointed = sorted((key, name, *how) for name, (key, *how) in places.items() if name in used)
    lines += ["", "/* the tables whose entries are places of the data, which the loader makes pointers of: their names, places and",
              "   pointers, which data what is at 6000-7FFF is of, the bytes of each thing they lead to and whether others follow it */",
              "const game_pointer_table game_pointer_tables[] =", "{"]
    lines += [f"\t{{ \"{name}\", 0x{key - emit.PLACES:06X}u, &{name}_data, {of}, {bytes_of(kind)}, {str(many).lower()} }},"
              for key, name, of, kind, many in pointed] or ["\t{ 0, 0, 0, 0, 0, false },"]
    lines += ["};", "", f"const size_t game_pointer_table_count = {len(pointed)};"]
    return lines


def write_index(out_dir, program, built, names, entries, files):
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
    for trace in sorted(game_profile.FRAME_SCENARIOS.glob("*/executed.txt")):
        for line in trace.read_text(encoding="ascii").splitlines():
            if line and not line.startswith("#"):
                executed.add(int(line.split()[0], 16))
    location = {}
    for path, _, members in files:
        for entry in members:
            location[entry] = f"{path}.c"
    lines = ["# function  name  instructions  ran-in-a-scenario  file",
             "#   calls: ...   called by: ..."]
    for entry in entries:
        body = program.bodies.get(entry, {})
        ran = sum(1 for address in body if address in executed)
        lines.append(f"{entry:06X}  {names[entry]}  {len(body)}  {ran}/{len(body)}  {location.get(entry, '')}")
        lines.append("    calls: " + " ".join(sorted(names[target] for target in callees[entry])))
        lines.append("    called by: " + " ".join(sorted(names[caller] for caller in callers[entry])))
    (out_dir / "index.txt").write_text("\n".join(lines) + "\n", encoding="ascii")


def keep_alive(alive, function):
    """Every statement and node of 'function' into 'alive', so that none is freed while the C is written: the passes'
    notes are keyed by the id() of statements and nodes (the live variables after each statement, the fields the
    pointers' analysis types), and CPython gives a new object the id of a freed one, which then took that one's note
    (a direct page variable read as a field of an object through a register no variable holds, as it fell in a run's
    memory: check_structure's player_run, OBJECT(u + 0x60u)->flags for players_playing)"""
    for block in function.blocks.values():
        for statement in block.statements + [block.end]:
            alive.append(statement)
            for expression in ir.statement_expressions(statement):
                alive.extend(ir.walk(expression))


def write_program(out_dir, parts, texts, prototypes, opened, apart=None):
    """The program's files in 'out_dir'; 'parts': what write_c knows of the program besides its functions' C; 'opened':
    open_ram.Pointers where the C has the work RAM as a structure; 'apart': where the C calls no board (board_calls.py),
    the functions that only serve it, ({entry: C}, their prototypes), which go to board/"""
    guard, named = game_profile.GUARD, parts.named
    # (what a routine left for another in a register: the game's, or, where every one is handed over, no one's)
    handed_over = getattr(parts, "handed", set())
    globals_names = [name for name in parts.globals_names if name not in handed_over]
    if globals_names and handed_over:
        raise SystemExit("HANDED: some of what the registers carry, and not all of it, is handed over")
    carried_text = parts.carried_text if globals_names else ""
    reset, irq, firq = parts.handlers
    files = parts.files
    if apart is not None and getattr(parts, "direct", None) is not None:      # (direct.py: what is apart has no jumps either)
        apart = direct.without_jumps(*apart, *parts.direct)
    if apart is not None:
        files = [(path, description, [entry for entry in entries if entry in texts]) for path, description, entries in files]
        files = [(path, description, entries) for path, description, entries in files if entries]
        without = {name: opened.structure.fields.pop(name)
                   for name in [*game_profile.BOARD_CALLS["gone"], *tests_variables(texts, apart[0], opened.structure.fields, getattr(parts, "native", None))]}
    out_dir.mkdir(parents=True, exist_ok=True)
    (out_dir / "game.h").write_text(
        file_header("game.h", "prototypes of the game's functions")
        + f"#ifndef {guard}_GAME_H\n#define {guard}_GAME_H\n\n"
        + "#include \"game/support.h\"\n#include \"ram.h\"\n\n" + carried_text
        + "\n".join(prototypes) + "\n\n#endif\n", encoding="ascii")
    # (the work RAM's structures and variables: as macros over their addresses, or opened, as one structure)
    pointers.STRUCT_FUNCTION = "ram_at" if opened is not None else "ram"
    pointers.BOTH_ORDERS = open_ram.BIG_ENDIAN if opened is not None else None
    layouts = [line for text in cpu_addresses(parts.layouts()) for line in text.split("\n")]
    # (a place of the work RAM named after its address that no function's C uses any more, now read as a routine's
    # variable or an object's field, is no declaration of ram.h)
    used = set(re.findall(r"\bunk_[0-9A-F]+\b", "\n".join(texts.values())))
    declarations = [line for line in named.declarations(work_ram_too=opened is None)
                    if not (re.match(r"#define (unk_[0-9A-F]+)(?:_ADDRESS)? ", line)
                            and re.match(r"#define (unk_[0-9A-F]+)", line).group(1) not in used)]
    described = "the game's variables, tables, board registers and structures"
    if apart is not None:
        # (the board's devices are board.h's, but the places of the memory the game's C still has by number)
        described = "the game's variables, tables and structures"
        read = set(re.findall(r"\w+", "\n".join([*texts.values(), *(opened.structure.declarations() if opened is not None else ())])))
        devices = {item.name: f"#define {item.name} 0x{address:04X}u" for address, item in sorted(named.hardware.items())}
        kept = [line for name, line in devices.items() if name in read]
        gone = set(devices.values()) | set(memory.NOTES["hardware"])
        declarations = [line for line in declarations if line not in gone]
        if kept:
            declarations += ["/* a place of the game's memory that is no variable of its own */"] + kept
        write_board(out_dir, parts.files, *apart, {name: line for name, line in devices.items() if name not in read}, without,
                    "" if globals_names else parts.carried_text, opened, getattr(parts, "native", None))
    # (the data's records by name: records.py)
    keys = {name: key for key, name in sorted(parts.data_labels.items(), reverse=True)}
    loaded_records = {name: (keys[name], *how) for name, how in getattr(parts, "records", {}).items()}
    layouts += ["", "/* the program's data the game loads by name: records, one or from it on */"] if loaded_records else []
    for name, (key, struct, _) in sorted(loaded_records.items(), key=lambda one: one[1]):
        layouts += [f"extern const void *{name}_data;", f"#define {name} ((const {struct} *){name}_data)"]
    if getattr(parts, "pointers", None):
        lines = as_pointers([line for text in [*declarations, "", *layouts] for line in text.split("\n")], parts.pointers)
        declarations, layouts = lines[:-len(layouts) - 1], lines[-len(layouts):]
    declared = set(re.findall(r"^#define (\w+)_ADDRESS ", "\n".join(declarations + layouts), re.M))
    labels = [f"#define {name}_ADDRESS 0x{emit.cpu_of_key(key):04X}u    /* {key - emit.PLACES:06X} */"
              for key, name in sorted(parts.data_labels.items())
              if emit.PLACES <= key < emit.PLACES + emit.PROGRAM_SIZE and name not in declared]
    header = (
        file_header("ram.h", described)
        + f"#ifndef {guard}_RAM_H\n#define {guard}_RAM_H\n\n"
        + "\n".join(declarations) + "\n\n/* data of the program symbols.txt and the assets label (their CPU "
        "addresses) */\n" + "\n".join(labels)
        + "\n\n/* numbers the code uses, by name (symbols.txt constant lines) */\n" + "\n".join(parts.numbers) + "\n\n/* the game's structures */\n"
        + "\n".join(layouts) + ("\n\n" + "\n".join(opened.structure.declarations()) if opened is not None else "")
        + "\n\n#endif\n")
    if getattr(parts, "records", None):
        header = without_unused_places(header, [*texts.values(), *(apart[0].values() if apart is not None else ())])
    if getattr(parts, "by_name", None):      # (by_name.py: no place of the program's data, and the tables by name and type)
        tables = set(re.findall(r"[A-Za-z_]\w*", re.sub(r"/\*.*?\*/", "", "\n".join(texts.values()), flags=re.S)))
        before, header = header, by_name.header(header, parts.by_name, tables)
        if apart is not None:
            by_name.board_header(out_dir / "board" / "board.h", before, header, apart[0].values())
        loaded = {name: key for key, name in named.loaded_tables()} | {name: key for name, (key, _, _) in loaded_records.items()}
        names_read = sorted(tables & set(loaded), key=lambda name: loaded[name])
        if getattr(parts, "variants", None):                    # (variants.py: what the program's other versions have)
            names_read += parts.variants[1]
            header = variants.header(header, parts.variants, tables)
        registry = by_name.registry(names_read, header)
        if getattr(parts, "variants", None):
            registry += variants.registry(parts.variants, names_read)
    else:
        registry = table_registry(named, texts if apart is None else {**texts, **without_tests(apart[0])}, loaded_records,
                                  getattr(parts, "pointers", {}))
    if getattr(parts, "native", None):                          # (what its comments say of the variables)
        header = parts.native[2].written(header, native.STATE, set())
    (out_dir / "ram.h").write_text(header, encoding="ascii")
    write_sources(out_dir, files, texts, "game.h", header=file_header, keep=("sound", "board"))
    if opened is not None and opened.structure.checks():
        (out_dir / "ram_places.c").write_text(
            file_header("ram_places.c", "no code: every variable of the work RAM is at its place in struct "
                        "work_ram, or this does not compile")
            + '#include "game.h"\n\n' + "\n".join(opened.structure.checks()) + "\n", encoding="ascii")
    if getattr(parts, "native", None):
        (out_dir / "state_places.c").write_text(
            file_header("state_places.c", "the game's state, and where the original has each thing of it, for what compares the two")
            + '#include "game.h"\n#include "game/projection.h"\n\n' + "\n".join(native.table(*parts.native)) + "\n", encoding="ascii")

    # the globals of what the registers carry, and the list the runtime keeps a copy of while an interrupt's
    # handler runs (the IRQ's saves every register and its RTI puts them back; the FIRQ's handler pushes and pulls
    # what it uses)
    if apart is not None:
        said = ("" if not globals_names else "/* the same, for the runtime to put back what it found there after each of the frame's two routines */\n",
                "what the game starts with, what it does at each frame, and the tables it loads by name",
                (("game_entry", "the start: it does not come back", reset),
                 ("game_frame_routine", "the game's own code of each frame", irq),
                 ("game_sprites_taken", "what follows the screen's taking the frame's sprites", firq)))
    else:
        said = ("/* the same, for the runtime to put back what an interrupt's handler found there when it returns, as the\n"
                "   CPU does */\n",
                "the code the board runs by itself (the reset's, the interrupts' handlers) and the tables the game loads by "
                "name",
                (("game_entry", "the code at the reset vector", reset),
                 ("game_irq", "the IRQ's handler (the K052109's, at VBLANK)", irq),
                 ("game_firq", "the FIRQ's handler (the sprite DMA's)", firq)))
    context_text = ((f"/* what the code carries in its registers (game.h) */\nuint16_t "
                     + ", ".join(f"{name} = 0u" for name in globals_names) + ";\n\n" if globals_names else "")
                    + said[0]
                    + (f"uint16_t *const game_context[] = {{ {', '.join('&' + name for name in globals_names)} }};\n"
                       if globals_names else "uint16_t *const game_context[1] = { 0 };\n")
                    + f"const size_t game_context_count = {len(globals_names)};\n\n") if globals_names or not handed_over else ""
    (out_dir / "table.c").write_text(
        file_header("table.c", said[1]) + '#include "game.h"\n\n' + context_text
        + "".join(f"/* {what} */\nvoid {name}(void)\n{{\n\t{handler}();\n}}\n\n" for name, what, handler in said[2])
        + "\n".join(registry) + "\n", encoding="ascii")
    comment_data(out_dir)


def comment_data(out_dir):
    """The comments of the headers' data (symbols.txt's describe lines), last of all, over the headers as they stand:
    nothing but comments and blank lines changes."""
    descriptions = disassemble.load_names(SYMBOLS, REGISTERS).descriptions
    headers = [out_dir / "ram.h", out_dir / "game.h"]
    before = [path.read_text(encoding="ascii") for path in headers]
    after = data_comments.apply(before, descriptions, {}, SYMBOLS.name)
    for path, text, was in zip(headers, after, before):
        if text != was:
            path.write_text(text, encoding="ascii")
    print(f"comments:   {len(descriptions)} data of the headers have theirs from {SYMBOLS.name}")


def without_tests(apart):
    """The functions apart but the board's tests (the profile's BOARD_CALLS, tests), whose tables the game does not load"""
    tests = set(game_profile.BOARD_CALLS.get("tests", ()))
    return {entry: text for entry, text in apart.items() if board_calls.name_of(text) not in tests}


def tests_variables(texts, apart, fields, native_parts=None):
    """The work RAM's variables only the board's tests have (the profile's BOARD_CALLS, tests): no one else's, and none of
    the state's where there is one (native.py)"""
    others = without_tests(apart)

    def named(some):
        return set(re.findall(r"\bram\.(\w+)", re.sub(r"/\*.*?\*/", "", "\n".join(some), flags=re.S))) & set(fields)
    return sorted(named(text for entry, text in apart.items() if entry not in others) - named(texts.values())
                  - named(others.values())
                  - {name for name in fields if native_parts and native_parts[2].has(name)}
                  - set(game_profile.BOARD_CALLS["gone"]))


# the memory by its places, as only the board's own code has it once the variables are the game's state (native.py)
BOARD_MEMORY = """/* the arcade's memory, by its places: where 'size' bytes of it are. The game has none: its variables are struct game's */
void *board_memory(uint32_t place, uint32_t size);
void fill_bytes(uint32_t place, uint32_t value, uint32_t count);

struct byte_variable
{
	uint8_t value;
};

struct word_variable
{
	uint16_t value;
};

#define BYTE_VARIABLE(place) ((struct byte_variable *)board_memory((place), 1u))
#define WORD_VARIABLE(place) ((struct word_variable *)board_memory((place), 2u))

"""


def board_variable(field, at="memory_at"):
    """A variable of the work RAM the game has not, as a macro over its place"""
    if field.bits == 8 and field.count is None and at == "memory_at":
        return f"#define {field.name} (*memory_byte(0x{field.address:04X}u))"
    size = field.bits // 8 * (field.count or 1)
    pointer = f"({'' if field.signed else 'u'}int{field.bits}_t *){at}(0x{field.address:04X}u, {size}u)"
    return f"#define {field.name} ({'*' if field.count is None else ''}{pointer})"


def as_state(texts, gone, opened, native_parts):
    """The board's functions where the game's variables are its state's (native.py): the state's by their names in it, the rest
    by their places, with those that go into 'gone' ({name: field}); [the texts], in their order"""
    variables, fields = native_parts[2], {**opened.structure.fields, **gone}
    done = []
    for text in texts:
        text = re.sub(r"\bADDRESS\(&(?:ram\.)?(\w+)\)", lambda found: f"0x{fields[found[1]].address:04X}u", text)
        text = variables.written(text, native.STATE, set())
        gone.update({name: fields[name] for name in re.findall(r"\bram\.(\w+)", text)})
        done.append(re.sub(r"\bELEMENT\((\w+), (\w+)\)", r"\1[\2]", re.sub(r"\bram\.(\w+)", r"\1", text)))
    return done


def write_board(out_dir, files, texts, prototypes, devices, gone, carried_text, opened=None, native_parts=None):
    """The functions that only serve the board ('texts', in the files of 'files' they were in) as the board has them, in
    board/, with a header of their own: for reading, no part of the game. 'devices': {name: its #define}; 'carried_text': the
    globals of what the registers carry, where the game has none"""
    guard = game_profile.GUARD
    own = [(f"board/{Path(path).name}", description, [entry for entry in entries if entry in texts])
           for path, description, entries in files]
    # (what a file has there may be another thing than what it has in the game: BOARD_CALLS's "files", {name: its description})
    described = game_profile.BOARD_CALLS.get("files", {})
    own = [(path, f"{described.get(Path(path).name, description)}: what only the arcade's board needs, not built", entries)
           for path, description, entries in own if entries]
    if len({path for path, _, _ in own}) != len(own):
        raise SystemExit("board/: two files of one name")
    texts = {entry: re.sub(rf"\bram\.({'|'.join(gone)})\b", r"\1", text) for entry, text in texts.items()}
    if native_parts:
        texts = dict(zip(texts, as_state(texts.values(), gone, opened, native_parts)))
    read = set(re.findall(r"\w+", "\n".join(texts.values())))
    (out_dir / "board").mkdir(parents=True, exist_ok=True)
    for stale in (out_dir / "board").glob("*.c"):
        stale.unlink()
    (out_dir / "board" / "board.h").write_text(
        file_header("board/board.h", "the board's devices, and the game's functions that only serve them")
        + f"#ifndef {guard}_BOARD_H\n#define {guard}_BOARD_H\n\n"
        "/* For reading: nothing of board/ is built. Where the game calls one of these functions, the runtime has its own\n"
        "   (runtime/replaced.txt) */\n#include \"game.h\"\n\n"
        "/* the board's bus, and the processor's masks of its interrupts */\n"
        + "\n".join(game_profile.BOARD_CALLS["bus"]) + "\n\n/* the board's devices */\n"
        + "\n".join(line for name, line in devices.items()
                    if name in read or not re.fullmatch(r"[A-Z]+_[0-9A-F]{4}", name))
        + "\n\n" + (BOARD_MEMORY if native_parts else "")
        + "/* variables of the work RAM only these functions have */\n"
        + "\n".join(board_variable(field, *(["board_memory"] if native_parts else [])) for field in sorted(gone.values(), key=lambda field: (field.address, field.name)))
        + "\n\n" + carried_text + "\n".join(prototypes) + "\n\n#endif\n", encoding="ascii")
    for path, description, entries in own:
        (out_dir / f"{path}.c").write_text(
            file_header(f"{path}.c", description) + '#include "board/board.h"\n\n'
            + "\n".join(texts[entry] for entry in entries), encoding="ascii")


def write_interfaces(path, program, flow, found):
    """--interfaces: what each function takes and hands back ('interface NAME params=... results=...', from its
    signature) and the calls that read a value a function hands back themselves ('read CALLER PLACE CALLEE VALUE',
    flow.direct_reads: where a value handed back starts being needed), by name, so that two versions of the program
    compare"""
    def name(entry):
        return program.names.get(entry, f"{entry:06X}")

    def value_name(value):
        if value[0] != "r":
            return str(value[1])
        return cpu.current.register_names.get(value[1]) or cpu.current.variable_names.get(value[1]) or f"r{value[1]}"

    lines = []
    for entry in sorted(found, key=name):
        signature = found[entry]
        params = ",".join(sorted(value_name(value) for value in signature.params)) or "-"
        results = ",".join(sorted(value_name(value) for value in signature.results)) or "-"
        lines.append(f"interface {name(entry)} params={params} results={results}")
    reads = set()
    for caller, call, target, variable in flow.direct_reads():
        if variable[0] == "r" and variable[1] in signatures.CONTEXT:
            continue
        origin = getattr(call, "origin", None)
        reads.add((name(caller), "?" if origin is None else f"{origin:06X}", name(target), value_name(variable)))
    lines += [f"read {caller} {origin} {target} {value}" for caller, origin, target, value in sorted(reads)]
    Path(path).write_text("\n".join(lines) + "\n", encoding="utf-8")
    print(f"interfaces: {len(found)} functions, {len(reads)} reads of values handed back, in {path}")


def write_c(program, out_dir, variables_path=None, trace=False, closed_dir=None, interfaces_path=None):
    built, failures, unfollowed = settle(program)
    if failures:
        raise SystemExit(f"{len(failures)} functions do not lift, the first: {failures[0][0]:06X} {failures[0][1]}")
    finish_split(program, built, unfollowed)
    program.handlers = [handler for handler in program.handlers if handler in built]
    folds = sum_folds(disassemble.load_names(SYMBOLS, REGISTERS),
                      analysis.rom.build_program(analysis.rom.load_set(game_profile.ROM)))
    sums = [folds(function, program.names[entry]) for entry, function in built.items()]
    print(f"sums:       {len({origin for done, _ in sums for origin in done})} by parts made one, "
          f"{len({origin for _, left in sums for origin, _ in left})} left as they are")
    flow = analyse(program, built)
    found = signatures.compute(flow)
    flow, found, moved, put = bytes_handed_over(program, built, flow, found)
    print(f"bytes:      {len(moved)} functions take A where the data flow had D, from {len(put)} places")
    carrying = {}
    if CARRIED:
        flow, found, carrying = carry(program, built, flow, found)
        print(f"carried:    {len(carrying)} registers' values kept as globals: "
              + ", ".join(cpu.current.variable_names[number] for number in carrying))
    if interfaces_path is not None:
        write_interfaces(interfaces_path, program, flow, found)
        return 0
    names = dict(program.names)
    for entry, function_name in names.items():
        if not IDENTIFIER.match(function_name) or function_name in TAKEN:
            raise SystemExit(f"{entry:06X}: '{function_name}' cannot be a C function name")
    if len(set(names.values())) != len(names):
        raise SystemExit("two functions share a name")
    fills = sum(blocks.filled(function) for function in built.values())
    print(f"blocks:     {fills} copies of a byte onto the ones after it made the fill they are")
    for entry, function in built.items():
        pairs.split(function, flow, found[entry])

    before = sum(len(block.statements) for function in built.values() for block in function.blocks.values())
    known = keyed_names(disassemble.load_names(SYMBOLS, REGISTERS))
    names_of_bytes(known, names, moved, put)
    done = carried_by_name(built, flow, found, known, names, carrying)
    print(f"by name:    {len(done)} functions read what a register carries through a variable of their own")
    # the variables, tables and registers are macros: a field by the same name would be taken for one of them (as the
    # V60's driver says, decompile.py)
    macros = {name for name, _ in list(known.variables.values()) + list(known.tables.values())
              + list(known.hardware.values()) + list(known.record_tables.values())}
    macros |= {name for (struct, _, _), (name, _) in known.overlays.items() if struct == "global"}
    macros |= {name for (struct, _), scoped in known.scoped.items() if struct == "global" for name, _ in scoped.values()}
    fields = {name for name, _ in known.fields.values()} | {name for (struct, _), scoped in known.scoped.items()
                                                             if struct != "global" for name, _ in scoped.values()}
    clashes = sorted((fields | set(known.structs)) & macros)
    if clashes:
        raise SystemExit(f"{SYMBOLS.name}: fields or structures named like a variable, table or register: "
                         + ", ".join(clashes))
    expressions.KEEP_SITES = {(spot, int(value[1:])) for (_, spot, value) in known.local_structs
                              if spot != "entry" and value.startswith("r")}
    expressions.KEEP_TEMPS = {(spot, value) for (_, spot, value) in known.local_structs
                              if spot != "entry" and value.startswith("t")}
    arguments = by_value(found)
    whole = set()
    live_after = {}
    live_at_start = {}
    halved, in_place = {}, 0
    alive = []    # (keep_alive: every statement and node the notes are keyed by, until the C is written)
    for entry, function in built.items():
        keep_alive(alive, function)
        expressions.drop_repacks(function, flow)
        keep_alive(alive, function)
        after, start = cleanup.eliminate(flow, function, found[entry].results, signatures.CONTEXT, arguments)
        keep_alive(alive, function)
        expressions.tidy(function, flow, after, whole)
        keep_alive(alive, function)
        results_of_calls = call_results(function, found, flow)
        if expressions.propagate_constants(function, results_of_calls, signatures.CONTEXT) \
                | expressions.fold_kept_constants(function, results_of_calls, signatures.CONTEXT):
            after, start = cleanup.eliminate(flow, function, found[entry].results, signatures.CONTEXT, arguments)
            expressions.tidy(function, flow, after, whole)
        keep_alive(alive, function)
        if functions.narrow_cases(function):
            after, start = cleanup.eliminate(flow, function, found[entry].results, signatures.CONTEXT, arguments)
            keep_alive(alive, function)
            expressions.tidy(function, flow, after, whole)
        keep_alive(alive, function)
        if expressions.inline_registers(function, flow, after, whole):
            keep_alive(alive, function)
            expressions.simplify_function(function)
        keep_alive(alive, function)
        copied = byte_in_place(function, flow, found[entry].results, names[entry])
        in_place += bool(copied)
        notes = halves_joined(function, flow, found[entry].results, names[entry], known, halved)
        if notes or copied:
            keep_alive(alive, function)
            after, start = cleanup.eliminate(flow, function, found[entry].results, signatures.CONTEXT, arguments)
            keep_alive(alive, function)
            expressions.tidy(function, flow, after, whole)
            keep_alive(alive, function)
        live_after[entry] = after
        live_at_start[entry] = start
    print(f"in place:   {in_place} functions read a byte they take where it comes, with no copy of it")
    print(f"halves:     {sum(len(notes) for notes in halved.values())} writes of a value's two bytes made one, "
          f"in {len(halved)} functions")
    results_of_calls = {entry: call_results(function, found, flow) for entry, function in built.items()}
    closed = set(signatures.OPEN) | set(program.handlers)
    parts = dict(dataflow.PARTS)
    written = {entry: {} for entry in built}
    for entry, summary in flow.summaries.items():
        for variable in summary.writes:
            if variable[0] == "r":
                written[entry][variable[1]] = written[entry].get(variable[1], 0) | parts[variable[2]]
    passed, given_over = knownbits.across(built, found, signatures.CONTEXT, results_of_calls, closed, written=written)
    for entry, function in built.items():
        knownbits.simplify(function, found[entry], signatures.CONTEXT, results_of_calls[entry], passed.get(entry),
                           given_over)
        expressions.simplify_function(function)
        pairs.tidy_bytes(function, live_after[entry])
        opposite_comparisons(function)

    emit.use_memory_map(known)
    emit.BANK_AT = program.analysis.single_bank    # (the bank the fixed program's code surely has, by instruction)
    data_names = {emit.PLACES + address: symbol.name for address, symbol in program.symbols.items()
                  if symbol.kind == "data"}
    data_names.update(piece_names())
    accesses = keyed_accesses(built)
    named = emit.Memory(known, accesses, data_names)
    hints, site_hints = {}, {}
    entries_by_name = {name: entry for entry, name in names.items()}
    for (function_name, register), struct in known.param_structs.items():
        if function_name in entries_by_name:
            hints.setdefault(entries_by_name[function_name], {})[register] = pointers.link_kind(struct)
    for (function_name, spot, value), struct in known.local_structs.items():
        if not value.startswith("r"):
            site_hints[(spot, value)] = pointers.link_kind(struct)
        elif spot == "entry" and function_name in entries_by_name:
            hints.setdefault(entries_by_name[function_name], {})[int(value[1:])] = pointers.link_kind(struct)
        elif spot != "entry":
            site_hints[(spot, int(value[1:]))] = pointers.link_kind(struct)
    # (a family's own variables and fields lead to what the family's lines say: as decompile.py's)
    global_names = sorted({family for struct, family in known.scoped if struct == "global"}, key=len, reverse=True)
    global_families = {}
    for entry in built:
        family = next((one for one in global_names if names[entry] == one or names[entry].startswith(one + "_")), None)
        if family is not None:
            global_families[entry] = family
    instance_families = {}
    for (address, prefix), family in getattr(game_profile, "INSTANCE_FAMILIES_BY_FUNCTION", {}).items():
        for entry in built:
            if names[entry] == prefix or names[entry].startswith(prefix + "_"):
                instance_families.setdefault(entry, {})[address] = family
    scoped_targets = dict(known.scoped_targets)
    for (struct, family), own in known.scoped.items():
        if struct == "global":
            for address, (_, kind) in own.items():
                scoped_targets.setdefault(("global", family, address), (None, int(kind[1:])))
    typing = pointers.Program(built, flow, found, results_of_calls, signatures.CONTEXT, known.targets, hints,
                              site_hints, scoped_targets, None, global_families, instance_families)
    fields, accesses_typed = typing.run()
    for function in built.values():
        keep_alive(alive, function)
    emit.current_bank = None    # (pointers.ENTERING set it function by function)

    always = {entry: set(summary.always) for entry, summary in flow.summaries.items()}
    emitter = emit.Emitter(built, found, names, signatures.CONTEXT, set(), named, always, lambda address: 0, trace)
    # (what a register carries is the global its register line names: cpu.current.variable_names, set by carry)
    emitter.register_names = {number: cpu.current.variable_names[number] for number in carrying}
    emitter.layouts = pointers.Layouts(accesses_typed, known)
    emitter.reroll_statements = True
    emitter.writes = {entry: set(summary.writes) for entry, summary in flow.summaries.items()}
    emitter.param_pointers = {entry: set(kinds) for entry, kinds in hints.items()}
    emitter.param_kinds = hints
    emitter.flow = flow
    emitter.result_bits = dict(cleanup.RESULT_BITS)
    emitter.windows = dict(known.windows)
    emitter.code_addresses = {}
    emitter.data_labels = {key: name for key, name in data_names.items() if key not in named.tables}
    emitter.code_labels = {}
    emitter.comments = dict(known.comments)
    emitter.constants = dict(known.constants)
    emitter.replaced = replaced_functions([(ROOT / "runtime" / "replaced.txt", "BOARD_ORIGINAL"),
                                           (ROOT / "console" / "replaced.txt", "CONSOLE_ORIGINAL")])
    emitter.param_names = {(entries_by_name[function_name], register): name
                           for (function_name, register), name in known.params.items()
                           if function_name in entries_by_name}
    emitter.result_names = {(entries_by_name[function_name], register): name
                            for (function_name, register), name in known.results.items()
                            if function_name in entries_by_name}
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
    writers = {entry: emit.Writer(emitter, function, live_after[entry], fields[entry], live_at_start[entry])
               for entry, function in built.items()}
    if decompiler_emit.PARAMS_BY_USE:
        # (the profile's PARAMS_BY_USE: the parameters and results symbols.txt does not name take the name of what the
        # function does with them, as the 68000's driver does: the structure read through one, or what the functions
        # it hands it to, or every caller, call it)
        name_params_by_use(emitter, writers, lambda entry: emit.Writer(emitter, built[entry], live_after[entry],
                                                                        fields[entry], live_at_start[entry]))
    texts = {}
    problems = []
    for entry, writer in writers.items():
        try:
            texts[entry] = writer.write()
        except (decompiler_emit.EmitError, GotoError) as problem:
            problems.append((entry, str(problem) + statements_with(built[entry], "stack_address")))
    emitter.shared_results = decompiler_emit.shared_results(texts.values())
    for entry in texts:
        if emitter.shared_results.get(emitter.names.get(entry)):
            texts[entry] = writers[entry].write()
    for entry in joined:
        for way in joined[entry] if entry in texts else ():
            other = emit.Writer(emitter, way, live_after[entry], fields[entry], live_at_start[entry])
            try:
                text = other.write()
            except (decompiler_emit.EmitError, GotoError):
                continue
            if fewer_write_backs(text, texts[entry]):
                writers[entry], texts[entry] = other, text
    split = fewer_controls(
        texts, writers,
        lambda entry, way: emit.Writer(emitter, way, live_after[entry], fields[entry], live_at_start[entry]),
        lambda entry: (live_after[entry], fields[entry]), bases_of=lambda entry: joined.get(entry, ()), known_tests=False)
    emitter.shared_results = decompiler_emit.shared_results(texts.values())
    for entry in set(joined) | split:
        if entry in texts and emitter.shared_results.get(emitter.names.get(entry)):
            texts[entry] = writers[entry].write()
    if problems:
        for entry, problem in problems[:30]:
            print(f"  {entry:06X}  {problem}")
        raise SystemExit(f"{len(problems)} functions could not be written")
    if variables_path is not None:
        write_variables(variables_path, writers, names, texts)
    texts = {entry: named.indexed_uses(text) if hasattr(named, "indexed_uses") else text
             for entry, text in texts.items()}

    entries = sorted(built)
    files = game_files(entries)
    if any(Path(path).parts[0] == "sound" for path, _, _ in files):
        raise SystemExit(f"{SYMBOLS.name}: a file of the program in sound/, which is the sound program's")
    prototypes = grouped_prototypes(files, lambda entry: emitter.prototype(entry) + (
        ";\n" + emitter.definition(entry) if names[entry] in emitter.replaced else ""))
    guard = game_profile.GUARD
    globals_names = [cpu.current.variable_names[number] for number in signatures.CONTEXT]
    carried_text = ""
    if globals_names:
        # what the code carries in its registers from one routine to a later one, each with what symbols.txt says of
        # it (a comment line by its name)
        carried_text = ("/* what the code leaves in its registers for later code to read, kept as the game's state "
                        "(the parts of\n   them no routine sets before it reads: decompiler/carried.py) */\n")
        for name in globals_names:
            said = known.comments.get(name)
            if said:
                carried_text += "\n".join(decompiler_emit.comment_lines(said)) + "\n"
            carried_text += f"extern uint16_t {name};\n"
        carried_text += "\n"
    unused = sorted([f"constant {function} {value:X} {name}" for (function, value), name in emitter.constants.items()
                     if (function, value) not in emitter.constants_used]
                    + [f"window {function} {low:X} {high:X}" for function, low, high in emitter.windows
                       if (function, low, high) not in emitter.windows_used])
    if unused and not getattr(game_profile, "VERSION", False):
        raise SystemExit(f"{SYMBOLS.name} names numbers the C does not use: " + ", ".join(unused))
    if unused:                                          # (a version's names are the base's, carried: some are of code it has not)
        print(f"unused:     {len(unused)} of the base's names for numbers: " + ", ".join(unused))
    # (a macro of the runtime's, NAME(ARGS), is the runtime's to define)
    numbers = [f"#define {name} 0x{value:X}u" for value, name in sorted({(value, name) for (_, value), name
                                                                          in emitter.constants.items()})
               if "(" not in name]
    reset, irq, firq = program.handlers_of_vectors()
    for handler in (reset, irq, firq):
        if emitter.wrapper(handler) is not None:
            raise SystemExit(f"the handler at {handler:06X} takes parameters")

    program_parts = types.SimpleNamespace(
        files=files, named=named, layouts=emitter.layouts.declarations, data_labels=emitter.data_labels, numbers=numbers,
        globals_names=globals_names, carried_text=carried_text, handlers=(names[reset], names[irq], names[firq]))

    # the copies of a variable that say nothing (the profile's NO_COPIES, off by default)
    if getattr(game_profile, "NO_COPIES", False):
        texts = copies.tidy_texts(texts, emitter.flag_answers())

    # the last step (the profile's OPEN_RAM: "variables", or "pointers" for the records' addresses too; off by default):
    # the C with the work RAM as a structure and the records as pointers; 'closed_dir' has it as it was before
    level = getattr(game_profile, "OPEN_RAM", None)
    if closed_dir is not None:
        write_program(closed_dir, program_parts, texts, prototypes, None)
    opened = None
    if level is not None:
        texts, prototypes, opened = open_ram.open_texts(texts, prototypes, named, emitter.layouts, known,
                                                        emit.RAM_STRUCTURE, level)
    # ... and, after it, the C with no board (the profile's BOARD_CALLS; off by default): what it did with the board's
    # devices as calls of the runtime, and the functions that only serve the board apart, in board/
    apart = None
    calls = getattr(game_profile, "BOARD_CALLS", None)
    if calls is not None and opened is not None:
        texts, prototypes, *apart = board_calls.board_texts(texts, prototypes, calls)
    # ... and what the registers' halves and pointers left in it (the profile's LEFTOVERS; off by default)
    table = getattr(game_profile, "LEFTOVERS", None)
    if table is not None and opened is not None:
        texts, prototypes = leftovers.tidy_texts(texts, prototypes, table)
    # ... and what a routine leaves in a register for one it calls as a parameter of it (the profile's HANDED; off by default)
    table = getattr(game_profile, "HANDED", None)
    if table is not None and opened is not None:
        texts, prototypes = handed.handed_texts(texts, prototypes, table, program_parts.handlers)
        program_parts.handed = set(table)
    # ... and what no one reads of what the routines give one another gone (the profile's DEMAND; off by default)
    if getattr(game_profile, "DEMAND", False) and opened is not None:
        texts, prototypes = demand.demanded_texts(texts, prototypes, program_parts.handlers)
    # ... and the addresses of the data's records as pointers to them (the profile's RECORDS; off by default)
    if getattr(game_profile, "RECORDS", False) and opened is not None:
        texts, prototypes = by_record(texts, prototypes, program_parts, opened)
    # ... and the last step: what the program had only because it was an arcade's (decompiler/complete.py; none by default), in a folder of
    # its own, where there is nothing of a C written before nor of the sound program's
    last = Path(game_profile.__file__).resolve().parent / "plain_rules" / "complete"
    if opened is not None and last.exists():
        with tempfile.TemporaryDirectory() as made:
            write_program(Path(made), program_parts, texts, prototypes, opened, apart)
            complete.finish(made, last, "game")
            complete.put(made, out_dir, keep=("sound",))
    else:
        write_program(out_dir, program_parts, texts, prototypes, opened, apart)

    reports = REPORTS if out_dir.resolve() == game_profile.SOURCE.resolve() else out_dir
    reports.mkdir(parents=True, exist_ok=True)
    write_index(reports, program, built, names, entries, files)
    kept = {names.get(entry, ""): text for entry, text in texts.items()}
    raw = []
    for address, users in sorted(emitter.raw_addresses.items()):
        if not analysis.WINDOW <= address < 0x10000:
            continue
        found_in = sorted(user for user in users if re.search(rf"\b0x0*{address:X}u", kept.get(user, "")))
        if found_in:
            raw.append(f"{address:04X}  {' '.join(found_in)}")
    (reports / "unnamed_addresses.txt").write_text(
        "# addresses of the program the C uses as values that symbols.txt and the assets do not name, and the\n"
        "# functions that use them\n" + "\n".join(raw) + "\n", encoding="ascii")
    left = sum(len(block.statements) for function in built.values() for block in function.blocks.values())
    gotos = sum(text.count("goto ") for text in texts.values())
    print(f"unnamed:    {len(raw)} addresses of the program used as values")
    print(f"functions:  {len(entries)} in {out_dir} ({sum(1 for f in built.values() if len(f.blocks) == 1 and any(isinstance(s, ir.Effect) and s.name == 'lost_stack' for s in f.blocks[f.entry].statements))} lost_stack)")
    print(f"statements: {left} ({before - left} dead ones removed)")
    print(f"branches:   {flow.conditions_recovered} now compare values instead of flags")
    print(f"gotos:      {gotos}, in {sum(1 for text in texts.values() if 'goto ' in text)} functions")
    print(f"tables:     {len(named.loaded_tables())} the game loads by name")
    return 0


def main(arguments):
    global SYMBOLS
    arguments = list(arguments)
    decompiler_emit.CHECKED_JUMPS = "--checks" in arguments
    out_dir = game_profile.SOURCE
    variables_path = closed_dir = interfaces_path = None
    for option in ("--out", "--symbols", "--variables", "--closed", "--interfaces"):
        if option in arguments:
            position = arguments.index(option)
            value = Path(arguments[position + 1])
            del arguments[position:position + 2]
            if option == "--out":
                out_dir = value
            elif option == "--symbols":
                SYMBOLS = value
            elif option == "--closed":
                closed_dir = value
            elif option == "--variables":
                variables_path = value
            else:
                interfaces_path = value
    checking = "--check" in arguments
    tracing = "--trace" in arguments
    arguments = [argument for argument in arguments if argument not in ("--check", "--checks", "--trace")]
    configure()
    if not checking:
        piece_names()    # (before the analysis: without the assets' pieces there is no C to write)
    started = time.time()
    program = load_program(Path(arguments[0]) if arguments else game_profile.ROM)
    print(f"analysis:   {len(program.entries)} functions, {time.time() - started:.0f} s")
    if checking:
        return check(program)
    return write_c(program, out_dir, variables_path, tracing, closed_dir, interfaces_path)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
