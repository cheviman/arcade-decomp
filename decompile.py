"""
Name:        decompile.py
Description: decompiles the game's V70 program into readable C, one C function per original function
Version:     0.1.1
Created:     11-10-2026
Modified:    10-12-2026
Author:      Sebastian Toyos

Usage: python tools/decompile.py [rom folder or .zip] [--check] [--trace] [--checks] [--out DIR] [--symbols FILE]
                                 [--variables FILE] [--split-webs] [--fields FILE]
  --check     build every function's IR and report what does not lift, without writing anything
  --trace     every function and block reports itself when it runs (game_trace in runtime/src/game.c)
  --checks    a jump through a table with an index the table does not have stops the program
              (invalid_jump): a build for the checks; the game's own C has no such default, as the original
              does not check
  --out       where to write the C (src/ by default, the game's source; CMake reads ORUNNERS_DECOMPILED_DIR)
  --symbols   the names to use instead of symbols.txt
  --variables also list every function's local variables and the instructions that write them, in the
              terms of symbols.txt's "local" lines (for naming them)
  --split-webs  every value of a register the function reads is a variable of its own, named or not
              (for naming them: by default the unnamed ones share the register's variable)
  --fields    also list the object types' own variables the C reads through a function's own object
              without a name from its family (scoped lines), by family

Uses the same analysis as tools/recompile.py (symbols.txt, no traces), lifts every function to IR
(tools/decompiler/function.py), works out what each one takes and hands back, and writes src/: game.h
(prototypes, file by file, and the addresses of code kept in memory slots), ram.h (the game's variables,
tables, board registers and structures), the functions' files (symbols.txt's file lines lay them out, as
the original's source files were: system/boot.c, player/states.c...; game_NN.c without them) and table.c
(the code calls through memory slots reach, by address). Beside the build, in build/decompile/: index.txt (where each function is, its callers
and callees, how much of it the scenarios ran) and unnamed_addresses.txt (ROM addresses the C uses as
values that symbols.txt does not name yet). Everything it names comes from symbols.txt.
"""
import bisect
import copy
import os
import re
import sys
import time
from collections import Counter
from pathlib import Path

TOOLS = Path(__file__).resolve().parent
sys.path.insert(0, str(TOOLS))
import game_profile  # noqa: E402  (the game's: its root, its ROM set, its settings)
ROOT = game_profile.ROOT
import disassemble  # noqa: E402
import recompile  # noqa: E402
from decompiler import cleanup  # noqa: E402
from decompiler import closed_lists  # noqa: E402
from decompiler import code_state  # noqa: E402
from decompiler import closed_nexts  # noqa: E402
from decompiler import held_numbers  # noqa: E402
from decompiler import page_walks  # noqa: E402
from decompiler import walk_splits  # noqa: E402
from decompiler import conditions  # noqa: E402
from decompiler import context_masks  # noqa: E402
from decompiler import constants  # noqa: E402
from decompiler import context_constants  # noqa: E402
from decompiler import word_reads  # noqa: E402    (step 9, v9j)
from decompiler import word_arrays  # noqa: E402    (step 9, v9j)
from decompiler import device_calls  # noqa: E402
from decompiler import device_offsets, device_reads, device_scopes, slot_elements  # noqa: E402
from decompiler import device_arrays, device_moves  # noqa: E402
from decompiler import draw_copies  # noqa: E402
from decompiler import family_callees  # noqa: E402
from decompiler import record_links  # noqa: E402
from decompiler import block_calls  # noqa: E402
from decompiler import draw_calls  # noqa: E402
from decompiler import text_cells  # noqa: E402
from decompiler import field_counts  # noqa: E402
from decompiler import handback_returns  # noqa: E402
from decompiler import cell_params  # noqa: E402
from decompiler import cell_records  # noqa: E402  (step 9, t9e)
from decompiler import cell_bytes  # noqa: E402
from decompiler import cell_pairs  # noqa: E402
from decompiler import packed_places  # noqa: E402
from decompiler import result_params  # noqa: E402
from decompiler import result_forms  # noqa: E402
from decompiler import allocations  # noqa: E402
from decompiler import cell_reads, cell_words, cell_fills, cell_storage  # noqa: E402  (step 9, t9h)
from decompiler import text_sprites  # noqa: E402
from decompiler import board_jumps  # noqa: E402
from decompiler import counted_places  # noqa: E402
from decompiler import dataflow  # noqa: E402
from decompiler import device_places  # noqa: E402
from decompiler import emit  # noqa: E402
from decompiler import expressions  # noqa: E402
from decompiler import jump_indexes  # noqa: E402
from decompiler import kept_bits
from decompiler import link_arrays  # noqa: E402
from decompiler import loop_clears  # noqa: E402
from decompiler import low_link_arrays  # noqa: E402
from decompiler import which_blocks  # noqa: E402
from decompiler import object_host_slots  # noqa: E402
from decompiler import object_links  # noqa: E402
from decompiler import data_layout  # noqa: E402
from decompiler import field_accessors  # noqa: E402
from decompiler import row_places  # noqa: E402
from decompiler import record_copies  # noqa: E402
from decompiler import read_tables  # noqa: E402
from decompiler import nested_records  # noqa: E402
from decompiler import halfword_copies  # noqa: E402  (step 9, r9b)
from decompiler import count_heads  # noqa: E402  (step 9, r9b)
from decompiler import pair_links  # noqa: E402  (step 9, r9c)
from decompiler import whole_copies  # noqa: E402  (step 9, r9c)
from decompiler import task_places  # noqa: E402  (step 9, r9d)
from decompiler import low_bytes  # noqa: E402  (step 9, r9e)
from decompiler import queue_kinds  # noqa: E402  (step 9, v9k)
from decompiler import native_halves  # noqa: E402  (step 9, v9k)
from decompiler import host_order  # noqa: E402
from decompiler import named_state  # noqa: E402
from decompiler import natural_layout  # noqa: E402
from decompiler import state_owners  # noqa: E402
from decompiler import program_joins  # noqa: E402
from decompiler import data_cursors  # noqa: E402
from decompiler import state_cursors  # noqa: E402
from decompiler import object_types  # noqa: E402
from decompiler import variables  # noqa: E402
from decompiler import state_overlays  # noqa: E402
from decompiler import state_split  # noqa: E402
from decompiler import host_records  # noqa: E402  (step 9, v9k)
from decompiler import dead_parts  # noqa: E402  (step 9, r9f)
from decompiler import field_values  # noqa: E402  (step 9, r9g)
from decompiler import offset_params  # noqa: E402  (step 9, r9c)
from decompiler import link_temps  # noqa: E402
from decompiler import list_cursors  # noqa: E402
from decompiler import scratch_carriers  # noqa: E402
from decompiler import held_records as held_rule  # noqa: E402
from decompiler import repeated_tests  # noqa: E402
from decompiler import task_starts  # noqa: E402
from decompiler import scratch_webs  # noqa: E402
from decompiler import register_halves  # noqa: E402
from decompiler import register_constants  # noqa: E402
from decompiler import page_locals  # noqa: E402
from decompiler import needs  # noqa: E402
from decompiler import knownbits  # noqa: E402
from decompiler import c_widths  # noqa: E402
from decompiler import check_locals  # noqa: E402
from decompiler import dead_arguments  # noqa: E402
from decompiler import link_tests  # noqa: E402
from decompiler import c_outparams  # noqa: E402
from decompiler import c_demand  # noqa: E402
from decompiler import c_idioms  # noqa: E402
from decompiler import c_pairs  # noqa: E402
from decompiler import c_ranges  # noqa: E402
from decompiler import last_rewrites  # noqa: E402
from decompiler import c_signs  # noqa: E402
from decompiler import memory  # noqa: E402
from decompiler import pointers  # noqa: E402
from decompiler import function as functions  # noqa: E402
from decompiler.gotos import GotoError  # noqa: E402
from decompiler import preserved  # noqa: E402
from decompiler import ranges  # noqa: E402
from decompiler import rom_copies  # noqa: E402
from decompiler import signatures  # noqa: E402
from decompiler import state_tables  # noqa: E402
from decompiler import block_numbers  # noqa: E402
from decompiler import board_outside  # noqa: E402
from decompiler import made_places  # noqa: E402
from decompiler import structure  # noqa: E402
from decompiler import stack  # noqa: E402
from decompiler import state_bytes  # noqa: E402
from decompiler import table_places  # noqa: E402
from decompiler import variants  # noqa: E402
from v60 import ir  # noqa: E402
from v60 import lift  # noqa: E402


SYMBOLS = ROOT / "symbols.txt"
REPORTS = ROOT / "build" / "decompile"    # index.txt and unnamed_addresses.txt: not part of the source
SHARED_ENTRY_MINIMUM = 64    # instructions two functions share before one of them becomes a way into the other
STARTED = time.perf_counter()


_NARROW = re.compile(r"mem_write32\((\w+), mem_read32\(\1\) (?:([&|^]) (~?)(0x[0-9A-Fa-f]+|\d+)u\);|"
                     r"\| \(1u << \(([*\w]+) & 31u\)\)\);)")


def narrow_rmw(text, low_bits):
    """memory.NARROW_RMW: the word operations of text that change one halfword only, done on it."""
    def narrowed(match):
        address, operator, inverted, number, bit = match.groups()
        if bit is not None:
            if bit not in low_bits:
                return match.group(0)
            return f"mem_write16({address}, mem_read16({address}) | (1u << ({bit} & 31u)));"
        mask = int(number, 0) ^ (0xFFFFFFFF if inverted else 0)
        changed = mask ^ 0xFFFFFFFF if operator == "&" else mask
        for shift, place in ((0, address), (16, f"{address} + 2u")):
            if not changed & ~(0xFFFF << shift) & 0xFFFFFFFF:
                part = changed >> shift
                value = f"~0x{part:X}u" if operator == "&" else f"0x{part:X}u"
                return f"mem_write16({place}, mem_read16({place}) {operator} {value});"
        return match.group(0)

    return _NARROW.sub(narrowed, text)


def stage(name):
    """The time since the start and the stage just done, on stderr (the C and the reports do not change)."""
    print(f"[{time.perf_counter() - STARTED:7.1f} s] {name}", file=sys.stderr, flush=True)


def hold_rest(saved, go):
    """The rest of write_c, after its "fewer controls", from the source as it is on disk. At a fault the process waits
    for the file 'go' (its text "quit": the end), takes the modules of tools/ that changed and does it again."""
    import ast
    import importlib
    import traceback

    def seen():
        return {name: Path(module.__file__).stat().st_mtime for name, module in list(sys.modules.items())
                if getattr(module, "__file__", None) and Path(module.__file__).is_relative_to(ROOT / "tools")
                and name not in ("__main__", "game_profile", "decompiler.memory")}

    def copied(value):
        return type(value)(value) if type(value) in (dict, list, set) else value

    def filled():
        return {name: {key: copied(value) for key, value in vars(module).items() if type(value) in (dict, list, set)}
                for name, module in list(sys.modules.items()) if name.startswith("decompiler.")}

    times, first = seen(), filled()
    while True:
        tree = ast.parse(Path(__file__).read_text(encoding="utf-8"))
        defined = [node for node in tree.body if isinstance(node, ast.FunctionDef)]
        body = next(node for node in defined if node.name == "write_c").body
        start = next(index for index, node in enumerate(body) if ast.unparse(node) == "stage('fewer controls')")
        rest = ast.parse(f"def rest({', '.join(saved)}):\n    pass")
        rest.body[0].body = body[start + 2:]
        tree.body = [node for node in defined if node.name != "hold_rest"] + rest.body
        exec(compile(ast.fix_missing_locations(tree), __file__, "exec"), globals())
        for name, values in first.items():
            vars(sys.modules[name]).update({key: copied(value) for key, value in values.items() if key != "__path__"})
        try:
            return globals()["rest"](**{name: copied(value) for name, value in saved.items()})
        except (Exception, SystemExit):
            traceback.print_exc()
            print("HELD", file=sys.stderr, flush=True)
        while not go.exists():
            time.sleep(1)
        said = go.read_text(encoding="ascii")
        go.unlink()
        if "quit" in said:
            raise SystemExit("held: told to end")
        now = seen()
        for name in [name for name, at in now.items() if times.get(name) != at]:
            importlib.reload(sys.modules[name])
            print(f"held: {name} again", file=sys.stderr, flush=True)
        times = now
        if "memory." in said:    # (the profile again, for the settings 'go' names: the run has filled the others)
            kept = {name: dict(vars(sys.modules[name])) for name in now if name.startswith("decompiler.")}
            kept["decompiler.memory"] = dict(vars(memory))
            importlib.reload(sys.modules["game_profile"])
            taken = {name: getattr(memory, name) for name in re.findall(r"memory\.(\w+)", said)}
            for name, values in kept.items():
                vars(sys.modules[name]).update(values)
            vars(memory).update(taken)
            first["decompiler.memory"].update(taken)


def load_program(source):
    """The program split into functions. A "func" line of symbols.txt in the middle of code another
    function reaches by jumping (each state of the player's update, entered through a jump table) makes
    that code a function of its own: the jumps into it become tail calls."""
    image = game_profile.rom.build_program(game_profile.rom.load_set(source))
    symbols = disassemble.load_symbols(SYMBOLS)
    program = recompile.Program(image, symbols, set(), set())
    reached = set().union(*program.bodies.values())
    inside = {address for address, symbol in symbols.items()
              if symbol.kind == "func" and address in reached and address not in program.entries}
    # code nothing reaches (functions the game never calls) is decompiled too, from its "func" lines
    # (the code runs in the ROM's mirrors too: an address is reached when any copy of it is)
    reached_copies = {game_profile.rom.canonical_address(address) for address in reached}
    unreached = {address for address, symbol in symbols.items()
                 if symbol.kind == "func" and address not in reached and address not in reached_copies}
    live = set(program.entries)
    if inside or unreached:
        program = recompile.Program(image, symbols, set(), inside | unreached)
    program.live_entries = live
    program.unreached = unreached
    # a function with an exit (symbols.txt's exit lines) goes back where it jumps there: its body is all the
    # code it runs up to there (decompiler/function.py writes that jump as its return, and a jump into it as
    # a call and then that jump)
    entries = {name: entry for entry, name in program.names.items()}
    program.exits = {}
    for name, address in exit_lines(SYMBOLS).items():
        if name not in entries:
            raise SystemExit(f"symbols.txt: exit {name}, which is no function")
        program.exits[entries[name]] = address
    merge_entries(program)
    for entry, address in program.exits.items():
        program.bodies[entry] = program.walk_until(entry, {address})
    return program


def exit_lines(path):
    """{function name: the address it goes back to its caller at}, from symbols.txt's exit lines."""
    found = {}
    for line in path.read_text(encoding="utf-8").splitlines():
        parts = line.split("#", 1)[0].split()
        if len(parts) == 3 and parts[0] == "exit":
            found[parts[1]] = game_profile.rom.canonical_address(int(parts[2], 16))
    return found


# the operands that name an address: absolute, or relative to the instruction (not a register's displacement)
ADDRESS_MODES = {"direct", "direct_indexed", "direct_deferred", "direct_deferred_indexed", "pc_disp",
                 "pc_disp_indexed", "pc_disp_indirect", "pc_disp_indirect_indexed", "pc_double_disp"}


def referenced_addresses(program):
    """The addresses below 0x10000 the program's instructions name (absolute or PC-relative operands): a
    number of the C with one of these values is an address, not a count, and emit.py notes it among the ROM
    addresses printed as numbers when nothing names it (above 0x10000 any ROM address is). Below 0x100 and
    at whole multiples of 0x100 a number is as likely a count or a structure's offset as an address (the
    boot's 6, a screen block's 1000): those are left out, as above 0x10000 the whole multiples of 0x10000 are.
    An absolute operand of MOVEA reads nothing there: the code works out a sum with it (SegaSonic's
    "movea.h 140(R1), R2", 0x140 + 2 * R1), so only the PC-relative ones count for it."""
    return {operand.value for instruction in program.analysis.instructions.values()
            for operand in instruction.operands
            if operand.mode in ADDRESS_MODES and 0x100 <= operand.value < 0x10000 and operand.value & 0xFF
            and (operand.mode.startswith("pc_") or not instruction.mnemonic.startswith("movea"))}


def merge_entries(program):
    """A function that, after some code of its own, jumps into the middle of code another function has
    too (the player's update runs into the state code the player's animation has) is that code and a
    jump into the other one, which gets a second way in (ir.EntryPoint): the shared code is written once.
    tools/recompile.py keeps a copy in each, as the C it writes cannot jump into another function. However
    little they share, one that jumps into a function with an exit (program.exits) where that exit is the
    other's code and not its own is a way into the other (boot runs into second_task's restart, which runs
    second_task_frames and then second_task's test mode)."""
    program.inner_entries = {}     # address -> the function it is a second way into
    program.second_entries = {}    # function -> its other ways in
    exits = getattr(program, "exits", {})
    for x in sorted(program.bodies):
        body = program.bodies[x]
        called = {successor for instruction in body.values() for successor in program.successors(instruction)
                  if successor in exits and successor != x}
        for y in sorted(program.bodies):
            other = program.bodies[y]
            needed = any(exits[target] in other and exits[target] not in body for target in called)
            if y == x or x in other or len(body.keys() & other.keys()) < SHARED_ENTRY_MINIMUM and not needed:
                continue
            own = {address: instruction for address, instruction in body.items() if address not in other}
            into = {successor for instruction in own.values() for successor in program.successors(instruction)
                    if successor in other}
            if len(into) != 1:
                continue
            target = into.pop()
            program.inner_entries[target] = y
            program.second_entries.setdefault(y, []).append(target)
            program.bodies[x] = own
            break


def build_functions(program):
    builder = functions.Builder(program)
    built = {}
    failures = []
    for entry in sorted(program.entries):
        try:
            built[entry] = builder.build(entry)
        except lift.Unsupported as problem:
            failures.append((entry, str(problem)))
    fold_mirror_copies(program, built)
    return built, failures


def fold_mirror_copies(program, built):
    """A function the game calls in one copy of the ROM and unused code calls in another is one function:
    the unused code's calls go to the copy the game runs (the bookkeeping functions run at 0FFxxx, and
    code nothing calls reaches them at 09Fxxx), which keeps its name."""
    live = getattr(program, "live_entries", set())
    copies = {}
    for entry in built:
        canonical = game_profile.rom.canonical_address(entry)
        if canonical is not None:
            copies.setdefault(canonical, []).append(entry)
    alias = {}
    for entries in copies.values():
        running = [entry for entry in entries if entry in live]
        if len(entries) > 1 and len(running) == 1:
            alias.update({entry: running[0] for entry in entries if entry not in live})
    for entry, kept in alias.items():
        if "_at_" in program.names[kept] and "_at_" not in program.names[entry]:
            program.names[kept] = program.names[entry]    # the plain name goes with the copy that stays
        del built[entry]
        program.entries.discard(entry)
    for function in built.values():
        for block in function.blocks.values():
            for statement in block.statements + [block.end]:
                if isinstance(statement, (ir.Call, ir.TailCall)) and statement.target in alias:
                    statement.target = alias[statement.target]


def interrupt_handlers(program):
    table = next(address for address, symbol in program.symbols.items() if symbol.name == "vector_table")
    return [program.mem.r32(table + vector * 4) & 0xFFFFFF for vector in range(0x40, 0x45)]


def open_entries(program, built, flow):
    """The functions nothing in the program reaches: no call, tail call, call table or memory slot leads to
    them (code nothing reaches calls some of the others)."""
    reached = set(interrupt_handlers(program))
    for targets in flow.slot_targets.values():
        reached |= targets
    for function in built.values():
        for block in function.blocks.values():
            for statement in block.statements + [block.end]:
                if isinstance(statement, ir.Call):
                    reached |= set(flow.call_targets(statement))
                elif isinstance(statement, ir.TailCall):
                    reached.add(statement.target & 0xFFFFFF)
    return {entry for entry in getattr(program, "unreached", ()) if entry in built and entry not in reached}


def declared_results(program, open_entries):
    """What the functions nothing calls hand back, from the "result" lines of symbols.txt: {entry: {RN}}."""
    entries = {program.names[entry]: entry for entry in program.names}
    found = {}
    for function_name, register in disassemble.load_names(SYMBOLS).results:
        entry = entries.get(function_name)
        if entry is None:
            raise SystemExit(f"symbols.txt: a result of {function_name}, which is no function")
        if entry not in open_entries:
            raise SystemExit(f"symbols.txt: a result of {function_name}, whose callers say what it hands back")
        found.setdefault(entry, set()).add(register)
    return found


def declared_unread(program):
    """The registers functions read before setting them only on paths the game never takes, from the
    "unread" lines of symbols.txt: {entry: {RN}}."""
    entries = {program.names[entry]: entry for entry in program.names}
    found = {}
    for function_name, register in disassemble.load_names(SYMBOLS).unread:
        entry = entries.get(function_name)
        if entry is None:
            raise SystemExit(f"symbols.txt: an unread register of {function_name}, which is no function")
        found.setdefault(entry, set()).add(register)
    return found


def dropped_high_halves(program):
    """The registers whose high half functions shift out before it meets anything (memory.DROPPED_HIGH_HALVES):
    {entry: {RN}}."""
    entries = {program.names[entry]: entry for entry in program.names}
    found = {}
    for function_name, registers in memory.DROPPED_HIGH_HALVES.items():
        if function_name not in entries:
            raise SystemExit(f"DROPPED_HIGH_HALVES: {function_name} is no function")
        found[entries[function_name]] = set(registers)
    return found


def check_dropped_high_halves(program, flow, found):
    """Each high half memory.DROPPED_HIGH_HALVES names is one the function reads, and it takes more of the register."""
    for entry, registers in dropped_high_halves(program).items():
        for register in sorted(registers):
            found_live, _ = flow.liveness(entry, exit_live=frozenset())
            if ("r", register, 2) not in found_live[flow.functions[entry].entry]:
                raise SystemExit(f"DROPPED_HIGH_HALVES: {program.names[entry]} reads no high half of R{register}")
            if ("r", register) not in found[entry].params:
                raise SystemExit(f"DROPPED_HIGH_HALVES: {program.names[entry]} takes nothing else of R{register}: "
                                 "an unread line says that")


def analyse(program, built):
    """Stack slots, preserved registers, R25 and the data flow summaries, in place."""
    for function in built.values():
        stack.analyse(function)
    return analyse_after_stack(program, built)


def report_flow(flow):
    outputs = flow.outputs()
    inputs = Counter()
    register_inputs = Counter()
    output_sizes = Counter()
    register_outputs = Counter()
    for entry, summary in flow.summaries.items():
        registers_in = sorted(v for v in summary.reads if v[0] == "r")
        inputs[len(registers_in)] += 1
        for variable in summary.reads:
            register_inputs[variable] += 1
        out = outputs[entry]
        output_sizes[len(out)] += 1
        for variable in out:
            register_outputs[variable] += 1
    def name(variable):
        return f"R{variable[1]}" if variable[0] == "r" else variable[1]
    print("register inputs per function: " + ", ".join(f"{k}: {v}" for k, v in sorted(inputs.items())))
    print("most read on entry: " + ", ".join(f"{name(k)} {v}" for k, v in register_inputs.most_common(16)))
    print("outputs per function: " + ", ".join(f"{k}: {v}" for k, v in sorted(output_sizes.items())))
    print("most handed back: " + ", ".join(f"{name(k)} {v}" for k, v in register_outputs.most_common(16)))


def check(program):
    built, failures = build_functions(program)
    stack_free = 0
    for entry, function in built.items():
        try:
            stack.analyse(function)
        except stack.StackError as problem:
            failures.append((entry, str(problem)))
            continue
        left = stack.leftovers(function)
        if left:
            failures.append((entry, f"{len(left)} statements still use SP, the first: {left[0]}"))
        else:
            stack_free += 1
    ends = Counter()
    blocks = 0
    statements = 0
    for function in built.values():
        for block in function.blocks.values():
            blocks += 1
            statements += len(block.statements)
            ends[type(block.end).__name__] += 1
            for successor in block.successors():
                if successor not in function.blocks:
                    failures.append((function.entry, f"block {block.label} jumps to {successor}, not a block"))
    print(f"functions:  {len(built)} ({stack_free} without SP once the stack is slots)")
    print(f"blocks:     {blocks}")
    print(f"statements: {statements}")
    print("block ends: " + ", ".join(f"{name} {count}" for name, count in ends.most_common()))
    print(f"problems:   {len(failures)}")
    for entry, problem in failures[:20]:
        print(f"  {entry:06X}  {problem}")
    if not failures:
        flow = analyse_after_stack(program, built)
        left = [(function.entry, statement) for function in built.values() for statement in constants.uses(function)]
        print(f"R{constants.GLOBALS_BASE} left:   {len(left)}")
        for entry, statement in left[:5]:
            print(f"  {entry:06X}  {statement}")
        kept = Counter(len(function.preserved) for function in built.values())
        print("preserved registers per function: " + ", ".join(f"{k}: {v}" for k, v in sorted(kept.items())))
        report_flow(flow)
        report_signatures(signatures.compute(flow))
        leaks = shared_through_slots(flow)
        print(f"values code reached through slots or interrupts would hand back: {len(leaks)}")
        for entry, problem in leaks[:10]:
            print(f"  {entry:06X}  {problem}")
        failures += left + leaks
    return 1 if failures else 0


def shared_through_slots(flow):
    """Code called through a memory slot, or an interrupt handler, hands nothing back in C but the
    context registers. The game must not rely on more: after such a call nothing may read a register
    the code could have written, and a handler has to put back every register it uses."""
    problems = []
    context = flow.context
    for entry in flow.functions:
        for call, live in flow.live_after_calls(entry):
            if call.slot is None:
                continue
            written = flow.combine(flow.call_targets(call))[1] - context
            leaked = (live & written) - context
            if leaked:
                problems.append((entry, f"reads {sorted(leaked)[:6]} after a call through slot {call.slot:X}"))
    for handler in flow.interrupt_handlers:
        written = {variable for variable in flow.summaries[handler].writes if variable[0] == "r"} - context
        if written:
            problems.append((handler, f"interrupt handler changes {sorted(written)[:6]}"))
    return problems


def report_signatures(found):
    def counts(sizes):
        return ", ".join(f"{k}: {v}" for k, v in sorted(Counter(sizes).items()))
    print("parameters per function: " + counts(len(signature.params) for signature in found.values()))
    print("results per function:    " + counts(len(signature.results) for signature in found.values()))
    print("zeroed inputs:           " + counts(len(signature.zeroed) for signature in found.values()))


def own_parameters(program, built):
    """The functions of memory.CONTEXT_PARAMETERS, and what their callers put in the register just before each call,
    with the register their parameter is in the C. Stops the decompile where one is not as that says."""
    for name, (register, other) in sorted(memory.CONTEXT_PARAMETERS.items()):
        entry = next((entry for entry in built if program.names.get(entry) == name), None)
        if entry is None or register not in signatures.CONTEXT or other in signatures.CONTEXT:
            raise SystemExit(f"CONTEXT_PARAMETERS: {name}, R{register}, R{other}: no function, a register the program "
                             "does not share, or one it does")

        def uses(function, index):
            return any(isinstance(statement, ir.SetReg) and statement.index == index
                       or any(isinstance(node, ir.Reg) and node.index == index
                              for expression in ir.statement_expressions(statement) for node in ir.walk(expression))
                       for block in function.blocks.values() for statement in block.statements + [block.end]
                       if statement is not None)

        def renamed(node):
            return ir.Reg(other, node.bits) if isinstance(node, ir.Reg) and node.index == register else None

        statements = [statement for block in built[entry].blocks.values() for statement in block.statements + [block.end]
                      if statement is not None]
        if uses(built[entry], other) or any(isinstance(each, (ir.Call, ir.TailCall, ir.Effect)) for each in statements):
            raise SystemExit(f"CONTEXT_PARAMETERS: {name} uses R{other}, or calls something")
        already = any(getattr(each, "own_parameter", False) for each in statements)
        for statement in statements if not already else ():
            ir.map_statement(statement, renamed)
            statement.own_parameter = True    # (analyse_after_stack runs again where it finds more code)
            if isinstance(statement, ir.SetReg) and statement.index == register:
                statement.index = other
        for caller in built.values():
            for block in caller.blocks.values():
                if isinstance(block.end, ir.TailCall) and block.end.target == entry:
                    raise SystemExit(f"CONTEXT_PARAMETERS: {program.names[caller.entry]} ends in {name}")
                for number, statement in enumerate(block.statements):
                    if not isinstance(statement, ir.Call) or statement.target is None \
                            or statement.target & 0xFFFFFF != entry or getattr(statement, "own_parameter", False):
                        continue
                    before = block.statements[number - 1] if number else None
                    if not isinstance(before, ir.SetReg) or before.index != register \
                            or not isinstance(before.value, ir.Const) or uses(caller, other) and not any(
                                getattr(each, "own_parameter", False) for its in caller.blocks.values()
                                for each in its.statements):
                        raise SystemExit(f"CONTEXT_PARAMETERS: {program.names[caller.entry]} does not put a constant in "
                                         f"R{register} just before it calls {name}, or uses R{other}")
                    before.index = other
                    statement.own_parameter = True


def queue_functions(struct, member, ctype, flags, its_places, layouts):
    """projection.c's functions for the records of a structure of memory.ROM_QUEUES: the way back from their bytes,
    host_of's, and host_set_STRUCT, which stores a link in its host part and its bytes. 'its_places': the state's
    arrays of them (the C of each, how many records); 'flags': the number beside the link and its bits, or None."""
    number, bits = flags or (None, 0)
    link = f"word & 0x{~bits & 0xFFFFFFFF:X}u" if bits else "word"
    lines, after = [], {}
    if struct in memory.ROM_QUEUES_PAST:
        # (the fields the record past an array's end is over, which the state's holder of the array has there)
        for holder, members in layouts.nested.items():
            for start, (_name, inner, count) in members.items():
                if inner == struct:
                    place = end = start + pointers.STRUCTS[struct] * count
                    for offset, width in sorted(layouts.fields[holder].items()):
                        if offset == place < end + 4 and layouts.array_count(holder, offset) is None:
                            after[offset - end] = (layouts.names[holder][offset], width)
                            place += width // 8
                    if place != end + 4:
                        raise SystemExit(f"ROM_QUEUES_PAST: what is after struct {holder}'s {struct}s is no fields of "
                                         "32 bits in all")
    pasts = [(text.rpartition(".")[0], f"{text} + 0x{count:X}") for text, count in its_places] if after else []
    if pasts:
        lines += [f"/* the bytes of a struct {struct}: past the end of its array, where the code's own bound lets one more in,",
                  "   those of the fields there */",
                  f"static uint32_t {struct}_word(const struct {struct} *record)", "{"]
        for holder, past in pasts:
            parts = [f"{holder}.{name}" if not at else f"0x{1 << 8 * at:X}u * {holder}.{name}"
                     for at, (name, _width) in sorted(after.items())]
            lines += [f"\tif (record == {past})", f"\t\treturn {' + '.join(parts)};"]
        lines += [f"\treturn record->{member};", "}", "", "/* and a value into them */",
                  f"static void {struct}_set_word(struct {struct} *record, uint32_t word)", "{",
                  "\tstruct screen *holder = NULL;".replace("screen", next(
                      holder for holder, members in layouts.nested.items()
                      if any(inner == struct for _name, inner, _count in members.values()))), ""]
        for number_of, (holder, past) in enumerate(pasts):
            lines += [f"\t{'else ' if number_of else ''}if (record == {past})", f"\t\tholder = &{holder};"]
        lines += ["\tif (holder == NULL)", "\t{", f"\t\trecord->{member} = word;", "\t\treturn;", "\t}"]
        lines += [f"\tholder->{name} = " + ("" if width == 32 else f"(uint{width}_t)")
                  + (f"(word >> {8 * at})" if at else "word") + ";" for at, (name, width) in sorted(after.items())]
        lines += ["}", ""]
    word = f"{struct}_word({{}})" if pasts else f"{{}}->{member}"
    lines += [f"/* a struct {struct}'s host part from its bytes */",
              f"static void {struct}_unproject(const struct {struct} *record, struct {struct}_host *host)", "{",
              f"\tconst uint32_t word = record->{member};", "",
              f"\thost->{member} = {queue_kinds.link_text(struct, member, link, bits, f'queue_link({link})')};"]
    lines += [f"\thost->{number} = word & 0x{bits:X}u;"] if bits else []
    lines += ["}", "",
              f"/* the host part of a struct {struct} (host_of): of the state's arrays, in struct {memory.HOST}, by its place; of",
              "   any other, one made from its bytes each time */",
              f"struct {struct}_host *{struct}_host(const struct {struct} *{struct})", "{",
              f"\tstatic struct {struct}_host elsewhere;", "\tuint32_t word;", ""]
    for text, count in its_places:
        host = f"{memory.HOST}->{text.partition('->')[2].replace('.', '_')}"
        lines += [f"\tif ({struct} >= {text} && {struct} < {text} + 0x{count:X})",
                  f"\t\treturn &{host}[{struct} - {text}];"]
    lines += [f"\tword = {word.format(struct)};",
              f"\telsewhere.{member} = {queue_kinds.link_text(struct, member, link, bits, f'rom_pointer({link})')};"]
    lines += [f"\telsewhere.{number} = word & 0x{bits:X}u;"] if bits else []
    lines += ["\treturn &elsewhere;", "}", "",
              f"/* a link" + (" and its other bits" if bits else "") + f" into a struct {struct}, its host part and its bytes:",
              "   the address the original holds there" + (", with those bits */" if bits else " */"),
              f"void host_set_{struct}(struct {struct} *{struct}, {ctype}link" + (", uint32_t bits)" if bits else ")"), "{",
              f"\tstruct {struct}_host *host;", ""]
    value = queue_kinds.address_text(struct, member, host_records.RECORDS)    # (step 9, v9k)
    value = f"{value} | bits" if bits else value
    lines += [f"\t{struct}_set_word({struct}, {value});" if pasts else f"\t{struct}->{member} = {value};",
              f"\thost = {struct}_host({struct});", f"\thost->{member} = link;"]
    lines += [f"\thost->{number} = bits;"] if bits else []
    return lines + ["}", ""]


def kept_temporaries(function, register, flow):
    """Reads each temporary 'function' puts in 'register', a scratch register the program shares, where it reads it back
    from there in the same block (memory.SCRATCH_KEPT): how many."""
    changed = 0
    for block in function.blocks.values() if function is not None and register in signatures.SCRATCH_CONTEXT else ():
        held = None
        for statement in block.statements:
            if held is not None and isinstance(statement, ir.SetReg) and statement.value == ir.Reg(register, 32):
                statement.value = held
                changed += 1
            if isinstance(statement, ir.SetReg) and statement.index == register:
                held = statement.value if isinstance(statement.value, ir.Temp) else None
            elif isinstance(statement, (ir.Call, ir.Effect)) \
                    and any(variable[:2] == ("r", register) for variable in flow.statement_writes(statement)):
                held = None
    return changed


def own_context_walks(program, built):
    """The values of memory.CONTEXT_WALKS in registers of their own: every R of the function is N, and R gets N at each
    way out. Stops the decompile where the function is not as that says (check_context_walks: what the data flow
    shows)."""
    for name, (register, other) in sorted(memory.CONTEXT_WALKS.items()):
        function = next((function for entry, function in built.items() if program.names.get(entry) == name), None)
        if function is None or register not in signatures.CONTEXT or other in signatures.CONTEXT \
                or register in signatures.SCRATCH_CONTEXT:
            raise SystemExit(f"CONTEXT_WALKS: {name}, R{register}, R{other}: no function, or not a context register the "
                             "program shares (not a scratch one) and one it does not")
        if getattr(function, "context_walk", None) is not None:
            continue    # (analyse_after_stack runs again where it finds more code)

        def renamed(node):
            return ir.Reg(other, node.bits) if isinstance(node, ir.Reg) and node.index == register else None

        for block in function.blocks.values():
            for statement in block.statements + [block.end]:
                if isinstance(statement, ir.SetReg) and statement.index == other or any(
                        isinstance(node, ir.Reg) and node.index == other
                        for expression in ir.statement_expressions(statement) for node in ir.walk(expression)):
                    raise SystemExit(f"CONTEXT_WALKS: {name} uses R{other}")
            if isinstance(block.end, (ir.InterruptReturn, ir.ComputedJump)):
                raise SystemExit(f"CONTEXT_WALKS: {name} leaves by a way the walk cannot follow")
        for block in function.blocks.values():
            for statement in block.statements + [block.end]:
                if isinstance(statement, ir.SetReg) and statement.index == register:
                    statement.index = other
                ir.map_statement(statement, renamed)
            if isinstance(block.end, (ir.Return, ir.TailCall)):
                left = ir.SetReg(register, ir.Reg(other, 32))
                left.origin = next((each.origin for each in reversed(block.statements)
                                    if getattr(each, "origin", None) is not None), None)
                block.statements.append(left)
        function.context_walk = register, other


def check_context_walks(built, flow):
    """Stops the decompile where a function of memory.CONTEXT_WALKS reads what its register holds when it starts, or
    calls something (or lets an interrupt handler in) that reads or writes the register, as the data flow has it."""
    for entry, function in sorted(built.items()):
        walk = getattr(function, "context_walk", None)
        if walk is None:
            continue
        register, other = walk
        summary = flow.summaries.get(entry)
        # (the data flow's variables: ("r", number, ...), a register's parts too)
        if summary is None or ("r", other) in {variable[:2] for variable in summary.reads}:
            raise SystemExit(f"CONTEXT_WALKS: {function.name} reads what R{register} holds when it starts")
        for block in function.blocks.values():
            for statement in block.statements:
                if isinstance(statement, ir.Call):
                    reads, writes, _always = flow.call_effect(statement)
                elif isinstance(statement, ir.Effect):
                    reads, writes, _always = flow.effect(statement)
                else:
                    continue
                reads, writes = {variable[:2] for variable in reads}, {variable[:2] for variable in writes}
                if ("r", register) in reads | writes:
                    raise SystemExit(f"CONTEXT_WALKS: {function.name} calls something that reads or writes "
                                     f"R{register}, or lets an interrupt handler in that does")
                if ("r", other) in writes:
                    raise SystemExit(f"CONTEXT_WALKS: {function.name} calls something that writes R{other}, or "
                                     "lets an interrupt handler in that does")


def own_walks(program, built):
    """The walks of memory.SCRATCH_WALKS in registers of their own. Stops the decompile where one is not as that says."""
    for name, (register, other, walks) in sorted(memory.SCRATCH_WALKS.items()):
        function = next((function for entry, function in built.items() if program.names.get(entry) == name), None)
        if function is None or register not in signatures.SCRATCH_CONTEXT or other in signatures.CONTEXT:
            raise SystemExit(f"SCRATCH_WALKS: {name}, R{register}, R{other}: no function, or not a scratch register the "
                             "program shares and one it does not")
        if getattr(function, "own_walks", False):
            continue    # (analyse_after_stack runs again where it finds more code)
        function.own_walks = True

        def renamed(node):
            return ir.Reg(other, node.bits) if isinstance(node, ir.Reg) and node.index == register else None

        for block in function.blocks.values():
            for statement in block.statements + [block.end]:
                if isinstance(statement, ir.SetReg) and statement.index == other or any(
                        isinstance(node, ir.Reg) and node.index == other
                        for expression in ir.statement_expressions(statement) for node in ir.walk(expression)):
                    raise SystemExit(f"SCRATCH_WALKS: {name} uses R{other}")
        for first, after in walks:
            inside = {label for label, block in function.blocks.items()
                      if any(first <= (getattr(each, "origin", None) or 0) < after for each in block.statements)}
            starts = [label for label in inside
                      if any(isinstance(each, ir.SetReg) and each.index == register and each.origin == first
                             for each in function.blocks[label].statements)]
            if len(starts) != 1 or after not in function.blocks:
                raise SystemExit(f"SCRATCH_WALKS: {name}: {first:06X} does not set R{register}, or no block starts at "
                                 f"{after:06X}")
            for label, block in function.blocks.items():
                outside = [each for each in block.successors() if each not in inside] if label in inside else \
                    [each for each in block.successors() if each in inside - set(starts) or each == after]
                if label in inside and any(each != after for each in outside) or label not in inside and outside:
                    raise SystemExit(f"SCRATCH_WALKS: {name}: the walk at {first:06X} has another way in or out")
                began = label not in starts
                for statement in block.statements + [block.end] if label in inside else ():
                    began = began or getattr(statement, "origin", None) == first
                    if not began:
                        continue
                    if isinstance(statement, (ir.Call, ir.TailCall, ir.Effect)):
                        raise SystemExit(f"SCRATCH_WALKS: {name}: the walk at {first:06X} calls something")
                    if isinstance(statement, ir.SetReg) and statement.index == register:
                        statement.index = other
                    if getattr(statement, "origin", None) != first:
                        ir.map_statement(statement, renamed)
            left = ir.SetReg(register, ir.Reg(other, 32))
            left.origin = after
            function.blocks[after].statements.insert(0, left)


def analyse_after_stack(program, built):
    """analyse() for functions whose stack slots are already made."""
    if memory.CONTEXT_PARAMETERS:
        own_parameters(program, built)
    if memory.SCRATCH_WALKS:
        own_walks(program, built)
    if memory.CONTEXT_WALKS:
        own_context_walks(program, built)
    if memory.JUMP_INDEXES:
        jump_indexes.rewrite(built, program.names)
    if memory.TABLE_PLACES:
        table_places.rewrite(built, program.names)
    stack.link_caller_exits(built)
    for function in built.values():
        constants.substitute(function)
    register_constants.rewrite(program, built, interrupt_handlers(program), signatures.CONTEXT, RESET_ADDRESS)
    flow = dataflow.Program(built, program.analysis, interrupt_handlers(program), signatures.CONTEXT)
    signatures.OPEN = open_entries(program, built, flow)
    # (the scratch context registers are live where the functions no caller runs end: dataflow.py)
    flow.scratch = dict(signatures.SCRATCH_CONTEXT)
    flow.boundaries = set(code_table(program, flow)) | set(signatures.OPEN)
    quiet_ends(program, built, flow)
    if memory.SCRATCH_CARRIERS:
        scratch_carriers.quiet(program, built, flow)
    flow.declared = declared_results(program, signatures.OPEN)
    signatures.UNREAD = declared_unread(program)
    # (from the start: what a caller would hand them there is not live at its calls)
    for entry, registers in signatures.UNREAD.items():
        flow.zeroed[entry] = {("r", register) for register in registers}
    dropped = dropped_high_halves(program)    # (memory.DROPPED_HIGH_HALVES, step 9 t9c)
    for entry, registers in dropped.items():
        flow.dropped[entry] = {("r", register, 2) for register in registers}
    flow.solve()
    while True:
        removed = sum(len(preserved.analyse(function, flow.call_writes, context=signatures.CONTEXT))
                      for function in built.values())
        if not removed:
            break
        flow.solve()
    changed = sum(conditions.recover(function, flow) for function in built.values())
    if changed:
        flow.reset()
        flow.solve()
    flow.conditions_recovered = changed
    if memory.CONTEXT_WALKS:
        check_context_walks(built, flow)    # (once the data flow is solved)
    # the bits a test by a register's number can reach, from the values that number holds (ranges.py)
    opened = set(code_table(program, flow)) | set(signatures.OPEN) | set(program.second_entries) | {RESET_ADDRESS}
    flow.reaches = ranges.reaches(built, flow, opened, signatures.CONTEXT,
                                  lambda address, bits: rom_value(program, address, bits))
    if flow.reaches:
        flow.reset()
        flow.solve()
    signatures.GLOBAL_USERS = global_users(built, flow)
    check_quiet_ends(program, built, flow)
    if memory.SCRATCH_CARRIERS:
        scratch_carriers.check(program, built, flow)
    if memory.SCRATCH_THROUGH_PARAMS and not any(entries - signatures.GLOBAL_USERS.get(index, set())
                                                 for index, entries in THROUGH_SKIPPED.items()):
        raise SystemExit("SCRATCH_THROUGH_PARAMS: no function a scratch context register only goes through is left "
                         "no global user of it")
    return flow


def quiet_ends(program, built, flow):
    """What of the scratch context registers the end of a boundary function leaves to nothing (flow.quiet), and what a
    call through a slot (flow.quiet_slots) or an interrupt (flow.quiet_interrupts) reads of them only as the code
    there does, before the data flow is solved (check_quiet_ends proves it after): the functions the slots
    memory.SCRATCH_SLOT_ENDS names call through hold, for the registers it gives, and the interrupt handlers for
    memory.SCRATCH_QUIET_INTERRUPTS'."""
    entries = {program.names.get(entry): entry for entry in built}
    for name, registers in sorted(memory.SCRATCH_SLOT_ENDS.items()):
        for index in sorted(set(registers) - set(flow.scratch)):
            raise SystemExit(f"SCRATCH_SLOT_ENDS: {name}: R{index} is no scratch context register")
        slots = set()
        for block in built[entries[name]].blocks.values() if name in entries else ():
            slots |= {statement.slot for statement in block.statements
                      if isinstance(statement, ir.Call) and statement.slot is not None}
        if not slots:
            raise SystemExit(f"SCRATCH_SLOT_ENDS: {name} calls through no memory slot")
        for slot in slots:
            flow.quiet_slots[slot] = frozenset(flow.quiet_slots.get(slot, ())) | frozenset(registers)
    for slot, registers in flow.quiet_slots.items():
        other = set().union(*[targets for key, targets in flow.slot_targets.items() if key != slot])
        for entry in sorted(flow.slot_targets.get(slot, set())):
            if entry in other:
                raise SystemExit(f"SCRATCH_SLOT_ENDS: {program.names.get(entry, hex(entry))} is held by another slot "
                                 f"too")
            flow.quiet[entry] = frozenset(flow.quiet.get(entry, ())) | registers
    flow.quiet_interrupts = frozenset(memory.SCRATCH_QUIET_INTERRUPTS)
    for index in sorted(flow.quiet_interrupts - set(flow.scratch)):
        raise SystemExit(f"SCRATCH_QUIET_INTERRUPTS: R{index} is no scratch context register")
    for handler in flow.interrupt_handlers if flow.quiet_interrupts else ():
        flow.quiet[handler] = frozenset(flow.quiet.get(handler, ())) | flow.quiet_interrupts


def check_quiet_ends(program, built, flow):
    """Stops unless what quiet_ends took holds, once the data flow is solved: nothing of a quiet register live after
    a call through a slot quiet for it; the interrupt handlers read none of their quiet registers where they start,
    put each back on every way out, and are no global user of any."""
    name = lambda entry: program.names.get(entry, f"{entry:06X}")    # noqa: E731
    for entry in built if flow.quiet_slots else ():
        for call, live in flow.live_after_calls(entry):
            left = sorted({variable[1] for variable in live
                           if variable[0] == "r" and variable[1] in flow.quiet_slots.get(call.slot, ())})
            if left:
                raise SystemExit(f"SCRATCH_SLOT_ENDS: {name(entry)}: R{left[0]} is live after its call through a "
                                 f"memory slot")
    for handler in flow.interrupt_handlers if flow.quiet_interrupts else ():
        summary = flow.summaries[handler]
        read = sorted({variable[1] for variable in summary.reads
                       if variable[0] == "r" and variable[1] in flow.quiet_interrupts})
        if read:
            raise SystemExit(f"SCRATCH_QUIET_INTERRUPTS: {name(handler)} reads R{read[0]} where it starts")
        for index in sorted(flow.quiet_interrupts):
            if needs.not_put_back(built[handler], index,
                                  lambda statement, index=index: isinstance(statement, ir.Call)
                                  and ("r", index) in flow.call_writes(statement)):
                raise SystemExit(f"SCRATCH_QUIET_INTERRUPTS: {name(handler)} does not put R{index} back on every way "
                                 f"out")
            if handler in signatures.GLOBAL_USERS.get(index, ()):
                raise SystemExit(f"SCRATCH_QUIET_INTERRUPTS: {name(handler)} is a global user of R{index}")


# (memory.SCRATCH_OWN_WEBS: function -> {register: (the local's register, writes, reads)})
SCRATCH_OWN_MOVED = {}


def own_web_names(known):
    """'known' (load_names') with its local lines that name a write of a web memory.SCRATCH_OWN_WEBS moved naming the
    local's register too."""
    if SCRATCH_OWN_MOVED:
        scratch_webs.names(SCRATCH_OWN_MOVED, known.locals, known.local_structs)
    return known
# (memory.SCRATCH_THROUGH_PARAMS: register -> the functions it only goes through, left out of global_users' seeds)
THROUGH_SKIPPED = {}


def global_users(built, flow):
    """For each scratch context register, the functions where it is the global variable: the boundary
    functions (an object's handler, an interrupt, a task: what runs next reads what they leave), the ones that
    call through a memory slot or wait for an interrupt (which reads and writes them), the ones it only goes
    through (taken from a caller or a callee to the next, never read nor written there: the global variable
    takes it), and every function that calls one of those. In the others it is a register like the rest:
    parameters, results, locals."""
    # (memory.SCRATCH_SLOT_ENDS, SCRATCH_QUIET_INTERRUPTS: an end, a call through a slot or a wait for an interrupt
    # that is quiet for the register makes a function a seed only if the code there reads it where it starts)
    quiet_ends, slot_calls, waits = [], [], []
    seeds = set()
    callers = {}

    def reads(entries, index):
        return any(variable[:2] == ("r", index) for variable in flow.combine(entries)[0])
    for entry in flow.boundaries:
        if flow.quiet.get(entry):
            quiet_ends.append(entry)
        else:
            seeds.add(entry)
    for entry, function in built.items():
        for block in function.blocks.values():
            for statement in block.statements + [block.end]:
                if isinstance(statement, ir.Call):
                    if statement.slot is not None:
                        if flow.quiet_slots.get(statement.slot):
                            slot_calls.append((entry, statement))
                        else:
                            seeds.add(entry)
                        continue
                    for target in flow.call_targets(statement):
                        callers.setdefault(target, set()).add(entry)
                elif isinstance(statement, ir.TailCall):
                    callers.setdefault(statement.target, set()).add(entry)
                elif isinstance(statement, ir.Effect) and statement.name in dataflow.INTERRUPT_EFFECTS:
                    if flow.quiet_interrupts:
                        waits.append(entry)
                    else:
                        seeds.add(entry)
    found = {}
    for index in signatures.SCRATCH_CONTEXT:
        users = set(seeds)
        users |= {entry for entry in quiet_ends if flow.scratch_end(entry, index) or reads([entry], index)}
        users |= {entry for entry, call in slot_calls
                  if index not in flow.quiet_slots[call.slot] or reads(flow.call_targets(call), index)}
        users |= {entry for entry in waits
                  if index not in flow.quiet_interrupts or reads(flow.interrupt_handlers, index)}
        for entry, function in built.items():
            summary = flow.summaries.get(entry)
            goes_through = summary is not None and any(variable[0] == "r" and variable[1] == index
                                                       for variable in summary.reads | summary.writes)
            # (memory.SCRATCH_CARRIERS: a carried register goes from a caller to a callee as a parameter or a result)
            if goes_through and not uses_register(function, index) and index not in memory.SCRATCH_CARRIERS:
                if memory.SCRATCH_THROUGH_PARAMS \
                        and not any(variable[:2] == ("r", index) for variable in summary.writes):
                    THROUGH_SKIPPED.setdefault(index, set()).add(entry)
                    continue
                users.add(entry)
        users |= flow.carrier_callers.get(index, set())    # (memory.SCRATCH_CARRIERS)
        pending = list(users)
        while pending:
            entry = pending.pop()
            for caller in callers.get(entry, ()):
                if caller not in users:
                    users.add(caller)
                    pending.append(caller)
        found[index] = users
    return found


def uses_register(function, index):
    """True if 'function' reads or writes register 'index' itself: in an expression, a condition, an
    address, an assignment (handing it to a call or back to its caller is no use of it)."""
    for block in function.blocks.values():
        for statement in block.statements + [block.end]:
            if isinstance(statement, (ir.Call, ir.TailCall, ir.Return)):
                continue
            if isinstance(statement, ir.SetReg) and statement.index == index:
                return True
            for expression in ir.statement_expressions(statement):
                if any(isinstance(node, ir.Reg) and node.index == index for node in ir.walk(expression)):
                    return True
    return False


CREATED = "12-10-2026"    # when the C was first written; the files say when it was last written too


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
FUNCTIONS_PER_FILE = 120
PART_DESCRIPTION = "the game's functions, part {number:02} (in the order of their V60 addresses)"
FILE_LINE = re.compile(r"([0-9A-F]{4,6})\s+file\s+([A-Za-z0-9_/]+)\s*(?:#\s*(.*\S))?\s*$")


def source_files(symbols_path, entries, address_of, part_name, part_description):
    """[(path without .c, description, entries)]: the C files the functions go to, by subject. A file
    line of the symbols ('ADDRESS file PATH  # ...') gives the functions from ADDRESS up to the next file
    line to src/PATH.c: a stretch of the program the original's linker laid out as one piece. A file may
    take several stretches (the objects of one stage, from both code chips); its functions go in the order
    of their addresses, and the comment of its first line is its description (the others say what their
    stretch holds). Without file lines, the functions are cut into parts of FUNCTIONS_PER_FILE (part_name
    and part_description take the part's number)."""
    marks = []
    for line in Path(symbols_path).read_text(encoding="utf-8").splitlines():
        match = FILE_LINE.match(line)
        if match:
            marks.append((int(match.group(1), 16), match.group(2), match.group(3) or ""))
    ordered = sorted(entries, key=address_of)
    if not marks:
        return [(part_name.format(number=number), part_description.format(number=number),
                 ordered[first:first + FUNCTIONS_PER_FILE])
                for number, first in enumerate(range(0, len(ordered), FUNCTIONS_PER_FILE))]
    marks.sort()
    starts = [address for address, _, _ in marks]
    if len(set(starts)) != len(starts):
        raise SystemExit(f"{Path(symbols_path).name}: two file lines at one address")
    descriptions = {}
    for _, path, description in marks:
        descriptions.setdefault(path, description)
    groups = {}
    for entry in ordered:
        index = bisect.bisect_right(starts, address_of(entry)) - 1
        if index < 0:
            raise SystemExit(f"{Path(symbols_path).name}: the function at {address_of(entry):06X} comes before "
                             "the first file line")
        groups.setdefault(marks[index][1], []).append(entry)
    return [(path, descriptions[path], groups[path]) for path in sorted(groups)]


def write_sources(out_dir, files, texts, include, header=None, keep=()):
    """Every file of 'files' (source_files) into out_dir, its functions' C after the header ('header', the
    program's file_header) and the include; the .c files of an earlier run go first (but in the folders of
    'keep', another program's)."""
    header = header or file_header
    for stale in sorted(out_dir.rglob("*.c")):
        if stale.relative_to(out_dir).parts[0] not in keep:
            stale.unlink()
    for folder in sorted((path for path in out_dir.rglob("*") if path.is_dir()), reverse=True):
        if folder.relative_to(out_dir).parts[0] not in keep and not any(folder.iterdir()):
            folder.rmdir()
    for path, description, entries in files:
        target = out_dir / f"{path}.c"
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(header(f"{path}.c", description) + f'#include "{include}"\n\n'
                          + "\n".join(texts[entry] for entry in entries), encoding="ascii")


def replaced_functions(lists):
    """{function name: the macro its definition is written with} from the lists of the game's functions
    something else puts its own in place of, [(path, macro)]: a name a line, '#' starts a comment. The
    board's (runtime/replaced.txt) is BOARD_ORIGINAL (game/support.h)."""
    found = {}
    for path, macro in lists:
        if path.exists():
            for line in path.read_text(encoding="utf-8").splitlines():
                name = line.split("#")[0].strip()
                if name:
                    found[name] = macro
    return found


def grouped_prototypes(files, prototype):
    """The functions' prototypes file by file, each file's under a comment with its path and description."""
    lines = []
    for path, description, entries in files:
        lines += [f"/* {path}.c: {description} */"] + [prototype(entry) + ";" for entry in entries] + [""]
    return lines[:-1]


def source_locations(files, texts):
    """{entry: 'path.c:line'} where each function's C starts in the files write_sources writes."""
    locations = {}
    for path, description, entries in files:
        # the header, then the #include and a blank line
        line = file_header(f"{path}.c", description).count("\n") + 2
        for entry in entries:
            locations[entry] = f"{path}.c:{line + 1}"
            line += texts[entry].count("\n") + 1
    return locations


def canonical_entry(entry):
    """Where a function is in the program ROM's own copy (code run through a mirror is folded to it)."""
    canonical = game_profile.rom.canonical_address(entry)
    return entry if canonical is None else canonical


def game_files(entries):
    """The files of src/ for the game's functions (symbols.txt's file lines)."""
    return source_files(SYMBOLS, entries, canonical_entry, "game_{number:02}", PART_DESCRIPTION)
RESET_ADDRESS = 0xFFFFF0
IDENTIFIER = re.compile(r"[A-Za-z_][A-Za-z0-9_]*\Z")
# names the runtime the decompiled code includes already uses (game/support.h, s32/bus.h, v60/arith.h)
TAKEN = {"psw", "psw_read", "psw_write", "psw_update", "load_privileged", "frame_wait", "take_interrupts",
         "frame_end", "swap_tasks", "game_context", "game_context_registers", "game_context_count", "halt", "call_code", "unknown_code", "invalid_jump", "move_string", "move_bits_down", "move_bits_up",
         "search_bits_up", "search_bytes", "divx_pair", "divux_pair", "game_code", "game_code_count", "game_entry", "main",
         "game_functions", "game_function_count", "call_function", "function_number", "function_address", "address_function", "projection"}


def needs_return_address(built):
    """Functions that read their own return address, and the ones that tail call them (and so hand over
    their own)."""
    found = {entry for entry, function in built.items() if emit.reads_return_address(function)}
    changed = True
    while changed:
        changed = False
        for entry, function in built.items():
            if entry in found:
                continue
            if any(isinstance(block.end, ir.TailCall) and block.end.target in found
                   for block in function.blocks.values()):
                found.add(entry)
                changed = True
    return found


def c_names(program, built):
    names = {}
    for entry in built:
        name = program.names[entry]
        if not IDENTIFIER.match(name) or name in TAKEN:
            raise SystemExit(f"{entry:06X}: '{name}' cannot be a C function name")
        names[entry] = name
    if len(set(names.values())) != len(names):
        raise SystemExit("two functions share a name")
    return names


def call_results(function, found, flow):
    """For each call of 'function': the registers the C call hands back (through result pointers)."""
    results = {}
    for block in function.blocks.values():
        for statement in block.statements:
            if not isinstance(statement, ir.Call):
                continue
            registers = set()
            if statement.slot is None:
                for target in flow.call_targets(statement):
                    registers |= {value[1] for value in found[target].results if value[0] == "r"}
            results[id(statement)] = registers
    return results


def call_graph(built, flow):
    """(callers, callees) of every function in built: the calls and tail calls of its IR the flow resolves."""
    callers = {entry: set() for entry in built}
    callees = {entry: set() for entry in built}
    for entry, function in built.items():
        for block in function.blocks.values():
            targets = []
            for statement in block.statements:
                if isinstance(statement, ir.Call):
                    try:
                        targets += flow.call_targets(statement) if statement.slot is None else []
                    except ValueError:
                        pass
            if isinstance(block.end, ir.TailCall):
                targets.append(block.end.target)
            for target in targets:
                if target in built:
                    callees[entry].add(target)
                    callers[target].add(entry)
    return callers, callees


def write_index(out_dir, program, built, flow, names, texts, entries):
    """index.txt: for every function, where its C is, its size, who calls it and what it calls, the
    named things its C mentions, and whether a scenario of tests/controls ran it (build/scenarios)."""
    callers, callees = call_graph(built, flow)
    executed = set()
    traces = sorted((ROOT / "build" / "scenarios").glob("*/executed.txt"))
    if traces:
        found, _ = disassemble.load_trace(traces, fold_mirrors=False)
        executed = {address & 0xFFFFFF for address in found}
    words = re.compile(r"\b(unk_2[0-9A-F]{5}|rom_[0-9A-F]{6}|[A-Z_]+_[0-9A-F]{6}|[a-z][a-z0-9_]+)\b")
    lines = ["# function  name  instructions  ran-in-a-scenario  file:line",
             "#   calls: ...   called by: ...   mentions: variables, tables, registers, fields"]
    locations = source_locations(game_files(entries), texts)
    for entry in entries:
        body = program.bodies[entry]
        ran = sum(1 for address in body if address in executed)
        lines.append(f"{entry:06X}  {names[entry]}  {len(body)}  {ran}/{len(body)}  {locations[entry]}")
        lines.append("    calls: " + " ".join(sorted(names[target] for target in callees[entry])))
        lines.append("    called by: " + " ".join(sorted(names[caller] for caller in callers[entry])))
        mentioned = sorted({word for word in words.findall(texts[entry])
                            if word.startswith(("unk_", "rom_")) or word.isupper() or "->" in word})
        fields = sorted(set(re.findall(r"(?:OBJECT|PLAYER)\([^)]*\)->(\w+)", texts[entry])))
        lines.append("    mentions: " + " ".join(mentioned + ["->" + field for field in fields]))
    (out_dir / "index.txt").write_text("\n".join(lines) + "\n", encoding="ascii")


def code_table(program, flow):
    """Addresses call_code() may get: what calls through memory slots find there, the interrupt handlers,
    where tasks start (symbols.txt's task lines)."""
    addresses = set(interrupt_handlers(program))
    for targets in flow.slot_targets.values():
        addresses |= targets
    known = disassemble.load_names(SYMBOLS)
    tasks = known.tasks
    addresses |= rom_copies.interrupt_functions(program, known)
    entries = {name: entry for entry, name in program.names.items()}
    for name in sorted(tasks):
        if name not in entries:
            raise SystemExit(f"symbols.txt: task {name}, which is no function")
        addresses.add(entries[name])
    return sorted(address for address in addresses if address in flow.functions)


def result_widths(built, found, flow, closed):
    """({function: 8 or 16} for the functions that return one register, {function: {register: its parts}}
    for those that hand back several), where no caller reads more of it after the call (a tail call: what
    its own callers read of that register, all of it where they are not known; none when it does not hand
    it back): the C returns that much, and works out that much of what it hands back through pointers
    (cleanup.RESULT_BITS, cleanup.RESULT_PARTS). The ones in 'closed' (a second way in) and the ones nothing
    calls hand back all of it; a call through a memory slot reads nothing back (signatures.py)."""
    handed = {entry: {value[1] for value in signature.results if value[0] == "r"}
              for entry, signature in found.items()}
    read = {entry: {register: set() for register in registers}
            for entry, registers in handed.items() if registers and entry not in closed}
    called = set()
    tails = {}
    for caller, function in built.items():
        for call, after in flow.live_after_calls(caller):
            if call.slot is not None:
                continue
            for target in flow.call_targets(call):
                called.add(target)
                for register, parts in read.get(target, {}).items():
                    parts |= {variable[2] for variable in after if variable[0] == "r" and variable[1] == register}
        for block in function.blocks.values():
            if isinstance(block.end, ir.TailCall):
                called.add(block.end.target)
                if block.end.target in read:
                    tails.setdefault(block.end.target, set()).add(caller)
    changed = True
    while changed:
        changed = False
        for target, callers in tails.items():
            for caller in callers:
                for register, parts in read[target].items():
                    # (a register the caller does not hand back: its callers read none of it after it)
                    more = set() if register not in handed[caller] \
                        else read[caller][register] if caller in read else {0, 1, 2}
                    if not more <= parts:
                        parts |= more
                        changed = True
    single, several = {}, {}
    for entry, registers in read.items():
        if entry not in called:
            continue
        if len(found[entry].results) == 1 and len(registers) == 1:
            parts = next(iter(registers.values()))
            if parts and 2 not in parts:
                single[entry] = 8 if parts <= {0} else 16
        else:
            narrower = {register: parts for register, parts in registers.items() if parts != {0, 1, 2}}
            if narrower:
                several[entry] = narrower
    return single, several


def trampolines(built):
    """Functions that only jump to another one (the "br" entries of jump tables) -> (that function, the
    way into it)."""
    found = {}
    for entry, function in built.items():
        if len(function.blocks) != 1:
            continue
        block = next(iter(function.blocks.values()))
        if not block.statements and isinstance(block.end, ir.TailCall) and block.end.target & 0xFFFFFF != entry:
            found[entry] = (block.end.target & 0xFFFFFF, block.end.entry)
    return found


def family_accesses(built, names, known):
    """The functions' reads and writes of memory, as memory.accesses_of: (those of the whole program, {family:
    those that index a table at work RAM a family of functions names its own way (scoped global)})."""
    families = {family: set(found) for (struct, family), found in known.scoped.items() if struct == "global"}
    shared = []
    own = {}
    for entry, function in built.items():
        name = names[entry]
        family = max((family for family in families if name == family or name.startswith(family + "_")),
                     key=len, default=None)
        for access in memory.accesses_of([function]):
            parts = memory.based(access[0])
            if family is not None and parts is not None and parts[0] in families[family]:
                own.setdefault(family, []).append(access)
            else:
                shared.append(access)
    return shared, own


def twin(function, notes, made=None):
    """A copy of 'function' that 'notes' (dicts keyed by the id of a statement, or ("end", id of a block))
    know as they know the original: its nodes are its own, the notes about them the original's. 'made', when
    given, is filled with {id of a node of the original: its copy}."""
    made = {} if made is None else made
    copied = copy.deepcopy(function, made)
    structure.KEPT.append((made, copied))    # (the notes know the copy's nodes by their id)
    for note in notes:
        for key in list(note):
            if isinstance(key, int) and key in made:
                note[id(made[key])] = structure.copied_note(note[key], made)
            elif isinstance(key, tuple) and len(key) == 2 and key[0] == "end" and key[1] in made:
                note[("end", id(made[key[1]]))] = note[key]
        moves = getattr(note, "moves", None)
        if moves and (memory.ROM_FIELDS or memory.STATE_WALK_HANDED or memory.WALK_NOTES_COPIED):
            # (where the registers point, by statement, for the copy's statements as for the original's: a
            # variable that walks a record is then a pointer in every way of writing the function, as a ROM
            # field's has to be, road_row_hit_check's item_hit_box. Only with ROM fields, so that the C of a
            # game with none is as it was)
            for key in list(moves):
                if key in made:
                    moves[id(made[key])] = moves[key]
    return copied


WRITE_BACK = re.compile(r"^\t+\*p_(\w+) = (?:\w+|\(\*p_\1 & 0x[0-9A-F]+u\) \| (?:\w+|\(\w+ & 0x[0-9A-F]+u\)));$")


# Whether fewer_write_backs takes a way with more control variables where it leaves fewer lines of the two kinds
# together (noise_report.py counts a control variable's line as it counts a copy back).
CONTROLS_FOR_COPIES = False


def write_backs(text):
    """(results written back before an early return, control variables, lines) of a function's C: the
    lines noise_report.py counts as copy_backs and control_variables."""
    lines = text.splitlines()
    early = 0
    for index, line in enumerate(lines):
        if WRITE_BACK.match(line) and not WRITE_BACK.match(lines[index - 1]):
            end = index
            while end < len(lines) and WRITE_BACK.match(lines[end]):
                end += 1
            if end < len(lines) and lines[end].strip().startswith("return"):
                early += end - index
    controls = sum(line.count(" = false") for line in lines if line.startswith("\tbool "))
    return early, controls, len(lines)


def fewer_write_backs(text, other):
    """True when 'text' writes results back before fewer early returns than 'other', with no more control
    variables, or before as many in fewer lines (the ways out not copied)."""
    mine, theirs = write_backs(text), write_backs(other)
    if set(re.findall(r"\br\d+\b", text)) - set(re.findall(r"\br\d+\b", other)):
        return False    # (a register the copy's notes do not find a variable for: not the same C)
    if CONTROLS_FOR_COPIES and mine[1] > theirs[1]:
        return mine[0] + mine[1] < theirs[0] + theirs[1]
    return mine[1] <= theirs[1] and (mine[0] < theirs[0] or mine[0] == theirs[0] and mine[2] < theirs[2])


def ways_out_joined(function, notes):
    """The ways of writing 'function' with all its ways back going on to one end (structure.join_exits), as
    write_c makes them for a function that hands results back through pointers, for a program that writes its
    functions itself (Sonic Pocket Adventure's decompile_program.py). Each is (the way, its twins): {id of a
    statement or block end of 'function': the one the way has for it}, and for a jump on into another function
    that the way makes a call, that call. The checks of the C (handed_back.py, handed_in.py) ask the writer by
    the original's statements: a writer of a way has them in 'twins'. A jump on into another way into a
    function (ir.TailCall's 'entry') is no call the C can make: such a function is joined without its jumps.
    Make them before the function is written (the writer's passes change its blocks)."""
    found = []
    jumps_in = any(isinstance(block.end, ir.TailCall) and block.end.entry is not None
                   for block in function.blocks.values())
    for tail_calls, meet in ((False, False), (True, False), (False, True), (True, True)):
        if tail_calls and jumps_in:
            continue
        made = {}
        way = twin(function, notes, made)
        structure.join_exits(way, notes, tail_calls)
        way.meet_at_exit = meet    # (the short ways to the one way back meet the others there)
        structure.split_loop_entries(way, notes)
        calls = getattr(way, "joined_calls", {})
        twins = {}
        for block in function.blocks.values():
            for node in block.statements + [block.end]:
                copied = made.get(id(node))
                if copied is not None:
                    twins[id(node)] = calls.get(id(copied), copied)
        found.append((way, twins))
    return found


def keep_joined_ways(ways, texts, writers, write_way):
    """Each function of 'ways' ({entry: ways_out_joined's}) written each way, in order (write_way(entry, way)
    gives its writer): a way that writes its results back before fewer returns than the text kept so far
    (fewer_write_backs), with no more gotos, takes its place in 'texts' and 'writers' (its writer's 'twins'
    set). Returns the entries kept another way. The emitter's table_reads (CHECKED_TABLES: keyed by the function
    and its read's node, which each way has its own of) keep only the reads of the text kept, as the C has them."""
    changed = set()
    for entry, found in ways.items():
        if entry not in texts:
            continue
        reads = writers[entry].emitter.table_reads
        kept = {key: value for key, value in reads.items() if key[0] == entry}    # (those of the text kept so far)
        for way, twins in found:
            for key in [key for key in reads if key[0] == entry]:
                del reads[key]
            other = write_way(entry, way)
            try:
                text = other_way(other)
            except (emit.EmitError, GotoError, OtherWayRefused):
                continue    # (a way of writing it the structure cannot take: the other one stays)
            if fewer_write_backs(text, texts[entry]) \
                    and len(re.findall(r"\bgoto\b", text)) <= len(re.findall(r"\bgoto\b", texts[entry])):
                other.twins = twins
                writers[entry], texts[entry] = other, text
                changed.add(entry)
                kept = {key: value for key, value in reads.items() if key[0] == entry}
        for key in [key for key in reads if key[0] == entry]:
            del reads[key]
        reads.update(kept)
    return changed


SPLIT_COPY = 64     # statements, at most, of the piece of a loop entered at two places that fewer_controls copies
SPLIT_GROWTH = 40    # lines a function's C may grow by for that


def rom_value(program, address, bits):
    """The program ROM's value at 'address', 'bits' wide; None outside it."""
    if game_profile.rom.canonical_address(address) is None:
        return None
    return {8: program.mem.r8, 16: program.mem.r16, 32: program.mem.r32}[bits](address)


def rom_code_tables(program, named, code_addresses):
    """{address: (name, [the FUNCTION_ name of each word])} for the program ROM's tables of code
    (memory.CODE_TABLES): each named table of 'named' (memory.Memory: its .tables) of 32-bit elements with a
    count whose every word, read with rom_value, is a key of 'code_addresses' (the emitter's, which maps a
    function's address to its FUNCTION_ name)."""
    tables = {}
    for address, item in named.tables.items():
        if not item.count or item.bits != 32:
            continue    # (no count: not a table the assets name as one of a fixed size; another width: no code)
        words = []
        for index in range(item.count):
            value = rom_value(program, address + 4 * index, 32)
            if value not in code_addresses:
                break
            words.append(code_addresses[value])
        else:
            tables[address] = (item.name, words)
    return tables


def rom_code_lists(program, code_addresses):
    """{address: (name, count, [the FUNCTION_ name of each function])} for the program ROM's lists of code
    (memory.CODE_LIST_ELEMENTS): each data label (program.symbols, kind "data") whose 32-bit word is a count
    N, with a symbol at its address + 4 whose layout has record 4, code ((0, None),) and count N, and whose
    N words from address + 4 (rom_value) are all keys of 'code_addresses'."""
    lists = {}
    for address, symbol in program.symbols.items():
        if symbol.kind != "data":
            continue
        count = rom_value(program, address, 32)
        if not count:
            continue
        handlers = program.symbols.get(address + 4)
        if handlers is None or handlers.layout is None:
            continue
        if handlers.layout.record != 4 or handlers.layout.code != ((0, None),) or handlers.layout.count != count:
            continue
        words = []
        for index in range(count):
            value = rom_value(program, address + 4 + 4 * index, 32)
            if value not in code_addresses:
                break
            words.append(code_addresses[value])
        else:
            lists[address] = (symbol.name, count, words)
    return lists


class OtherWayRefused(Exception):
    """A way of writing a function other than its first that the ROM fields' checks refuse (their SystemExit
    'ROM_FIELDS: ...'), the tables of links' ('ROM_LINK_TABLES: ...') or the native records' ('ROM_LINK_RECORDS:
    ...'): pointers.py's notes are the first way's, so the other is skipped."""


def other_way(writer):
    """writer.write() for another way of writing a function: OtherWayRefused where the ROM fields' checks stop
    it."""
    try:
        return writer.write()
    except SystemExit as stop:
        if isinstance(stop.code, str) and stop.code.startswith(("ROM_FIELDS:", "ROM_LINK_TABLES:", "ROM_LINK_RECORDS:")):
            raise OtherWayRefused(stop.code) from None
        raise


def fewer_controls(texts, writers, write_way, notes_of, read=None):
    """A function the structure leaves control variables in, written again with more code copied: a loop
    entered at two places from a larger piece of it (split_loop_entries with SPLIT_COPY), small blocks
    several jump to, one each (split_shared_blocks: the heads of loops whose body starts with another loop,
    or all of them), and, given 'read' (rom_value), jumps into a state's case right after storing its number
    made the switch run again (redispatch_states); a test the way to it already made goes straight on
    (thread_known_tests, where the reads it makes are notes of plain memory, not a device's). The way with
    the fewest control variables, then the fewest lines, is kept, when it has fewer than the usual one and
    is no more than SPLIT_GROWTH lines longer. 'write_way' (entry, function) is the writer of a way,
    'notes_of' (entry) the function's notes (what is live after each statement, and pointers.py's fields).
    Returns the entries kept another way."""
    changed = set()
    ways = [(limit, shared, again, threads) for threads in (False, True) for again in (False, True)
            for shared in (None, "heads", "all") for limit in (None, SPLIT_COPY) if threads or again or shared or limit]
    for entry in list(texts):
        _, controls, lines = write_backs(texts[entry])
        if not controls:
            continue
        notes = notes_of(entry)
        base, usual = writers[entry].function, texts[entry]
        registers = set(re.findall(r"\br\d+\b", usual))
        best = (controls, lines)
        fields = notes[1]
        for limit, shared, again, threads in ways:
            if again and read is None:
                continue
            way = twin(base, notes)
            if threads and not structure.thread_known_tests(
                    way, notes, lambda load: (fields.get(id(load)) or ("io",))[0] != "io"):
                continue    # (no test the way to it already made)
            if shared:
                structure.split_shared_blocks(way, notes, heads_only=shared == "heads")
            if again:
                structure.redispatch_states(way, notes, read)
            structure.split_loop_entries(way, notes, limit, 16)
            other = write_way(entry, way)
            try:
                text = other_way(other)
            except (emit.EmitError, GotoError, OtherWayRefused):
                continue    # (a way of writing it the structure cannot take)
            _, other_controls, other_lines = write_backs(text)
            if set(re.findall(r"\br\d+\b", text)) - registers:
                continue    # (a register the copy's notes do not find a variable for: not the same C)
            if other_controls < controls and other_lines <= lines + SPLIT_GROWTH and (other_controls, other_lines) < best:
                best = (other_controls, other_lines)
                writers[entry], texts[entry] = other, text
                changed.add(entry)
    return changed


def object_link_slots(emitter):
    """[(place, member)] of struct object where the code stores the links objects take, several with
    memory.ROM_OBJECT_PLACES: each link's at one, which its descriptor says (pointers.OBJECT_LINK_PLACES)."""
    names = emitter.layouts.names["object"]
    slots = sorted(emitter.object_link_places)
    if memory.ROM_OBJECT_PLACES:
        pointers.OBJECT_LINK_PLACES = {}
        if len(slots) < 2:
            raise SystemExit("ROM_OBJECT_PLACES: the code stores the links at one place of the objects, or none")
        for kind, members in sorted(emitter.link_records.items()):
            for name, offset, what, _detail, _count in members:
                if what != "object":
                    continue
                places = sorted(emitter.object_link_members.get((kind, offset), ()))
                if len(places) != 1:
                    raise SystemExit(f"ROM_OBJECT_PLACES: the code stores {kind}'s {name} at "
                                     + (", ".join(f"{place:X}" for place in places) or "no place")
                                     + " of the objects, not at one place")
                pointers.OBJECT_LINK_PLACES[(kind, offset)] = names.get(places[0])
    elif len(slots) != 1:
        raise SystemExit("ROM_OBJECT_LINKS: the code stores them at "
                         + (", ".join(f"{place:X}" for place in slots) or "no place")
                         + " of the objects, not at one place")
    for place in slots:
        if place % 4 or place not in names:
            raise SystemExit(f"ROM_OBJECT_LINKS: struct object has no link at {place:X}")
    return [(place, names[place]) for place in slots]


def object_link_lines(slots):
    """object_link() of the projection, for links that go to several places of struct object
    (memory.ROM_OBJECT_PLACES)."""
    lines = [
        "/* the link 'address' a record of the program's data gives an object to start with at 'place', as the",
        "   objects of the function's family keep it there (memory.ROM_OBJECT_LINKS, what the loader asks for when",
        "   it makes the record): a native record, or the data in place, as object_unproject makes it of the bytes",
        "   of an object that has only its handler and the link. None where the family keeps no link there, or",
        "   the address is none of the program's data */",
        "const void *object_link(uint32_t function, size_t place, uint32_t address)",
        "{",
        "\tstruct object object;",
        "\tunion object_host host;",
        "",
        "\tif (address > 0xFFFFFFu || rom_pointer_if_any(address) == NULL)",
        "\t\treturn NULL;",
        "\tmemset(&object, 0, sizeof object);",
        "\tobject.handler = function;",
        "\tswitch (place)",
        "\t{",
    ]
    for _place, member in slots:
        lines += [f"\tcase offsetof(struct object, {member}):",
                  f"\t\tobject.{member} = address;",
                  "\t\tobject_unproject(&object, &host);",
                  f"\t\treturn host.{member};"]
    return lines + ["\tdefault:", "\t\treturn NULL;", "\t}", "}", ""]


def spare_objects(places, roots, object_places):
    """The C of each spare object of the state's (memory.ROM_SPARES), as object_places has it."""
    spares = set()
    for entry in sorted(memory.ROM_SPARES):
        struct, _dot, member = entry.partition(".")
        found = {f"{text}.{member}" for block_struct, root, count in roots
                 for text, loops in places(block_struct, struct, root, count, []) if not loops}
        found &= {text for text, loops in object_places if not loops}
        if not member or not found:
            raise SystemExit(f"ROM_SPARES: {entry} is no object of its own in a structure of the state's")
        spares |= found
    return spares


def spare_lines(rom_fields):
    """spare_object_project() of the projection: object_project() for the objects of memory.ROM_SPARES."""
    lines = [
        "/* a spare object's ROM fields into its bytes, which hold whatever earlier starts left (memory.ROM_SPARES):",
        "   only the links stored in its host part since its bytes were last taken, as world_unproject leaves it",
        "   with none; every other place stays as it is */",
        "static void spare_object_project(struct object *object, const union object_host *host)",
        "{",
        "\tstruct object linked = *object;",
        "",
        "\tobject_project(&linked, host);",
    ]
    done = set()
    for family, member, offset, _ctype, _bias in sorted(rom_fields, key=lambda field: (field[2], field[0])):
        if offset in done:
            continue    # (each slot once, by the first family's name for it)
        done.add(offset)
        lines += [f"\tif (host->{family}.{member} != NULL)", f"\t\tobject->{family}.{member} = linked.{family}.{member};"]
    return host_records.spare(lines + ["}", ""])    # (step 9, v9k)


def state_signatures(emitter, writers, hints):
    """The parameters and results that are C pointers into the state (memory.STATE) or the program ROM's
    records, from each function's own code and its callers' ('hints': entry -> {register: kind}, what the
    symbols' param lines say), before any call to them is written; then each function's pointers again, its
    parameters among them. The game's decompile and the sound program's (decompile_sound.py) call it."""
    # the parameters and results that are C pointers, from each function's own code, before any call to
    # it is written; then each function's pointers again, its parameters among them
    emitter.param_structs, emitter.result_structs, emitter.param_offsets = {}, {}, {}
    for entry, writer in writers.items():
        params, result = writer.signature_pointers()
        if params:
            emitter.param_structs[entry] = params
        if result is not None:
            emitter.result_structs[entry] = result
    for name in sorted(memory.ROM_NEXT_RECORDS):
        entry = next((entry for entry in writers if emitter.names.get(entry) == name), None)
        if entry is None or writers[entry].returned is None or writers[entry].returned[0] != "r":
            raise SystemExit(f"ROM_NEXT_RECORDS: {name} is no function that hands back one value")
        emitter.result_structs[entry] = emit.NEXT_RECORD
    # a parameter a `param FUNCTION RN NAME STRUCT` line gives a kind memory.ROM_PARAM_KINDS names, where the function
    # neither reads through it nor passes it on (start_palette_fade stores its two palettes into ROM fields, which the
    # closure below does not reach): that pointer
    for entry, kinds in hints.items():
        for index, kind in kinds.items():
            # (or one of the state's values of a kind memory.STATE_ELEMENT_PARAMS names)
            rom_kind = kind[0] in memory.ROM_PARAM_KINDS and kind[0] in pointers.ROM_STRUCTS
            # (or a structure of the state memory.STATE_LINK_PARAM_KINDS names, which a RAM field keeps: held_records.py)
            rom_kind = rom_kind or held_rule.link_param_kind(kind[0])
            if entry not in writers or not rom_kind and kind[0] not in memory.STATE_ELEMENT_PARAMS \
                    or len(kind) != 2 or kind[1] or ("r", index) not in writers[entry].params \
                    or index in emitter.param_structs.get(entry, {}):
                continue
            writer = writers[entry]
            name = writer.vars.entry_name(index)
            if name is None:
                continue
            # (one the function moves, or reads through, is for the function's own reads to type, or a number:
            # print_text_layer walks its record into the characters after it)
            if any(writer.vars.def_name(statement, index) == name
                   for block in writer.function.blocks.values() for statement in block.statements
                   if isinstance(statement, ir.SetReg) and statement.index == index) \
                    or any(isinstance(field, tuple) and len(field) > 2 and isinstance(field[2], ir.Reg)
                           and field[2].index == index and writer.vars.use_name(field[2]) == name
                           for field in writer.fields.values()):
                continue
            emitter.param_structs.setdefault(entry, {})[index] = kind[0]
            held_rule.link_param_taken(kind[0])

    if memory.TYPED_POINTERS:
        def state_pointer(kind):
            return kind in pointers.STRUCTS and kind not in pointers.ROM_STRUCTS \
                and kind not in pointers.BOARD_STRUCTS

        def rom_param(kind):
            # (a link of the program's data of a kind memory.ROM_PARAM_KINDS names: the ROM parameters)
            return kind in memory.ROM_PARAM_KINDS and kind in pointers.ROM_STRUCTS or kind in memory.array_kinds()

        def rom_held(caller, statement, index):
            # what the caller gives the parameter 'index' at 'statement', with its own variables typed again
            # (the ROM parameters' closure types the variables it passes to such a parameter)
            kinds = caller.pointer_locals()
            previous = caller.current
            caller.current = statement
            try:
                caller_name = caller.implicit_value(index)
                held = kinds.get(caller_name)
                if held is None:
                    held = caller.kept_pointer(index)
                if held is None and caller_name is not None and caller_name == caller.vars.entry_name(index):
                    held = emitter.param_structs.get(caller.entry, {}).get(index)
            finally:
                caller.current = previous
            return held

        callers = {}
        for caller in writers.values():
            for block in caller.function.blocks.values():
                for statement in block.statements + ([block.end] if block.end is not None else []):
                    if not isinstance(statement, (ir.Call, ir.TailCall)) or statement.target is None:
                        continue
                    target = emitter.resolve(statement.target & 0xFFFFFF,
                                             getattr(statement, "entry", None))[0]
                    callers.setdefault(target, []).append((caller, statement))

        def param_uses(writer, name):
            """The kinds of pointer each use of the parameter 'name' of 'writer' takes (a call's parameter of that
            kind, a slot or a temporary of it), or None where one is a definition of it or any other use."""
            uses = []
            valid = True
            for block in writer.function.blocks.values():
                for statement in block.statements + ([block.end] if block.end is not None else []):
                    if statement is None:
                        continue
                    if any(writer.vars.def_name(statement, defined) == name
                           and not writer.rom_result_gone(statement, defined)
                           for defined in writer.vars.statement_defs(statement)):
                        valid = False
                        break
                    if pointers.SLOTS and isinstance(statement, ir.SetStack) \
                            and isinstance(statement.value, ir.Reg) \
                            and writer.vars.use_name(statement.value) == name \
                            and writer.slot_kind(statement.offset) is not None:
                        # (kept whole in a stack slot that keeps a pointer of a kind: memory.STATE_SLOTS)
                        uses.append(writer.slot_kind(statement.offset))
                        continue
                    if memory.ROM_TEMPS and isinstance(statement, ir.SetTemp) \
                            and isinstance(statement.value, ir.Reg) \
                            and writer.vars.use_name(statement.value) == name \
                            and writer.temp_kind(statement.temp) is not None:
                        # (copied whole into a temporary that is a pointer of a kind: ex de,hl)
                        uses.append(writer.temp_kind(statement.temp))
                        continue
                    if any(isinstance(node, ir.Reg) and writer.vars.use_name(node) == name
                           for expression in ir.statement_expressions(statement)
                           for node in ir.walk(expression)):
                        valid = False
                        break
                    for statement_id, used_index in writer.vars.implicit:
                        if statement_id != id(statement) \
                                or writer.vars.implicit_name(statement, used_index) != name:
                            continue
                        if not isinstance(statement, (ir.Call, ir.TailCall)) \
                                or statement.target is None:
                            valid = False
                            break
                        target = emitter.resolve(
                            statement.target & 0xFFFFFF,
                            getattr(statement, "entry", None))[0]
                        arguments = [argument for argument in emitter.by_value(target)
                                     if argument[0] == "r" and argument[1] == used_index]
                        if len(arguments) != 1:
                            valid = False
                            break
                        kind = emitter.param_structs.get(target, {}).get(arguments[0][1])
                        if not state_pointer(kind) and not rom_param(kind):
                            valid = False
                            break
                        uses.append(kind)
                    if not valid:
                        break
                if not valid:
                    break
            return uses if valid else None

        def callers_hand(entry, index, kind):
            """True when every call to 'entry' hands a pointer of 'kind' in register 'index'."""
            valid = True
            for caller, statement in callers.get(entry, ()):
                previous = caller.current
                caller.current = statement
                try:
                    caller_name = caller.implicit_value(index)
                    held = caller.local_pointers.get(caller_name)
                    if held is None:
                        held = caller.kept_pointer(index)
                    if held is None and caller_name is not None \
                            and caller_name == caller.vars.entry_name(index):
                        # (the caller's own parameter, passed on as it came)
                        held = emitter.param_structs.get(caller.entry, {}).get(index)
                finally:
                    caller.current = previous
                if held != kind:
                    valid = False
                    break
            return valid

        while True:
            added = False
            for entry, writer in writers.items():
                if emitter.names.get(entry) in emitter.replaced or emitter.second_entries.get(entry) \
                        or entry in emitter.needs_return_address:
                    continue
                typed = emitter.param_structs.get(entry, {})
                for value in writer.params:
                    if value[0] != "r" or value[1] in typed:
                        continue
                    index = value[1]
                    name = writer.vars.entry_name(index)
                    if name is None or name != emitter.param_name(entry, value):
                        continue

                    uses = param_uses(writer, name)
                    if not uses or len(set(uses)) != 1:
                        continue

                    # (with no call to it the program makes known, nothing agrees: a function only a task,
                    # an interrupt or a code slot enters keeps its numbers)
                    entry_callers = callers.get(entry)
                    if not entry_callers:
                        continue
                    kind = uses[0]
                    if rom_param(kind):
                        # (every caller passes a link of that kind, once its variables are typed by it)
                        held_here = emitter.param_structs.setdefault(entry, {})
                        held_here[index] = kind
                        if all(rom_held(caller, statement, index) in (kind,) + tuple(memory.ROM_KIN.get(kind, ()))
                               for caller, statement in entry_callers):
                            added = True
                        else:
                            del held_here[index]
                            if not held_here:
                                del emitter.param_structs[entry]
                        continue
                    if callers_hand(entry, index, kind):
                        emitter.param_structs.setdefault(entry, {})[index] = kind
                        added = True
            if not added:
                break

        if memory.STATE_PARAM_CYCLES:
            # (the parameters a param line gives a structure of the state, all taken as pointers, any whose uses or
            # callers do not hold up dropped, until the rest hold: those that type each other in a cycle)
            assumed = {}
            for entry, kinds in hints.items():
                writer = writers.get(entry)
                if writer is None or emitter.names.get(entry) in emitter.replaced \
                        or emitter.second_entries.get(entry) or entry in emitter.needs_return_address \
                        or not callers.get(entry):
                    continue
                for value in writer.params:
                    kind = kinds.get(value[1]) if value[0] == "r" else None
                    if kind is None or len(kind) != 2 or kind[1] or not state_pointer(kind[0]) \
                            or value[1] in emitter.param_structs.get(entry, {}):
                        continue
                    name = writer.vars.entry_name(value[1])
                    if name is None or name != emitter.param_name(entry, value):
                        continue
                    assumed[(entry, value[1])] = kind[0]
                    emitter.param_structs.setdefault(entry, {})[value[1]] = kind[0]
            while True:
                dropped = [(entry, index) for (entry, index), kind in assumed.items()
                           if param_uses(writers[entry], writers[entry].vars.entry_name(index)) is None
                           or set(param_uses(writers[entry], writers[entry].vars.entry_name(index))) != {kind}
                           or not callers_hand(entry, index, kind)]
                if not dropped:
                    break
                for entry, index in dropped:
                    del assumed[(entry, index)]
                    del emitter.param_structs[entry][index]
                    if not emitter.param_structs[entry]:
                        del emitter.param_structs[entry]
            emitter.param_cycles_used = set(assumed)

    for writer in writers.values():
        writer.retype()
    # (a call a handback line types hands its pointer back into a variable of the caller's that has to be one
    # of that kind: a variable the caller keeps as a number would get the pointer's bytes)
    for writer in writers.values():
        for block in writer.function.blocks.values():
            for statement in block.statements + ([block.end] if block.end is not None else []):
                for index in sorted(writer.typed_handbacks(statement)):
                    writer.current = statement
                    name = writer.vars.def_name(statement, index)
                    struct = writer.handed_struct(statement, index)
                    if name is not None and writer.local_pointers.get(name) != struct:
                        target = emitter.resolve(statement.target & 0xFFFFFF, getattr(statement, "entry", None))[0]
                        raise SystemExit(f"handback {emitter.names.get(target)} {emit.register_name(index).upper()}: "
                                         f"{writer.function.name} keeps {name} as no pointer to {struct}")


def load_handbacks(emitter, known, entries_by_name):
    """symbols.txt's handback lines (sound_symbols.txt's for the sound program) into emitter.handbacks."""
    # a register a function takes as one value and hands back as another (symbols.txt's handback lines): what comes
    # in is a parameter by value, what goes out a result of its own, by the line's name, a pointer to its structure
    # where it gives one; the function has to write the register whole on every way back
    emitter.handbacks = {}
    emitter.page_handbacks = set()    # (functions a handback line's pointer to a paged record leaves in its field)
    results_only = 0    # (the lines of a result only: memory.RESULT_HANDBACKS)
    for (function, register), (name, struct) in sorted(known.handbacks.items()):
        place = emit.register_name(register).upper()    # (R13; the Z80's HL)
        if function not in entries_by_name:
            raise SystemExit(f"handback {function} {place}: no such function")
        entry = entries_by_name[function]
        signature = emitter.signatures[entry]
        taken = ("r", register) in signature.params
        if not taken and memory.RESULT_HANDBACKS and ("r", register) in signature.results:
            results_only += 1    # (a result only, typed: memory.RESULT_HANDBACKS)
        elif not taken or ("r", register) not in signature.results:
            raise SystemExit(f"handback {function} {place}: no value the function both takes and hands back")
        if struct is not None and struct not in pointers.STRUCTS:
            raise SystemExit(f"handback {function} {place}: {struct} is no structure")
        whole = emitter.always_written(entry, ("r", register)) and emitter.written_mask(entry, register) == 0xFFFFFFFF
        if not whole and memory.STATE_PAGE_STEPS and struct is not None and pointers.paged((struct, 0)) \
                and emitter.written_mask(entry, register) == 0xFFFFFF00 \
                and {("r", register, 1), ("r", register, 2)} <= emitter.always.get(entry, set()):
            whole = True    # (a pointer to a paged record moved by pages: the record's byte; the field's, the caller's)
            emitter.page_handbacks.add(entry)
        if not whole and memory.BOARD_PASSED_HANDBACKS and struct in memory.array_kinds() \
                and emitter.written_mask(entry, register) == 0xFFFFFFFF:
            # (where it is not written, the value that came in goes back: a pointer of the kind too; a way that writes
            # a half alone is a definition of no pointer, which the typing of its variable refuses)
            whole = True
            emitter.step7_used.add("BOARD_PASSED_HANDBACKS")
        if not whole and memory.STATE_ARRAY_COUNTS and struct in pointers.ELEMENTS \
                and struct not in pointers.ROM_STRUCTS and struct not in memory.array_kinds() \
                and known.param_structs.get((function, register)) == struct \
                and emitter.written_mask(entry, register) == 0xFFFFFFFF:
            whole = True    # (a pointer into an array of values of the state's: as the board's above)
        if not whole and memory.STATE_RING_OFFSETS and struct in set(pointers.RING_OFFSETS.values()) \
                and known.param_structs.get((function, register)) == struct \
                and emitter.written_mask(entry, register) == 0xFFFFFFFF:
            # (a pointer to a record of a ring that comes in as one and goes back moved on where the function moves it:
            # where it is not written, the record that came in, a pointer of the kind too)
            whole = True
            emitter.ring_offset_handbacks.add(entry)
        if not whole:
            raise SystemExit(f"handback {function} {place}: not written whole on every way back")
        # (the line's name is the param line's and the register is a scratch context register, which the callers hold
        # as a number: one variable in and out, a pointer to STRUCT inside the function, the number the original holds
        # outside it, converted where it comes in and goes out: race_car_put_sprite's piece, walked and left for the
        # next handler to read in R12. For any other register the value comes in by value, typed, and goes out typed)
        same = taken and known.params.get((function, register)) == name and register in signatures.SCRATCH_CONTEXT
        if same and struct is None:
            raise SystemExit(f"handback {function} {place}: {name} comes in and goes out as one variable: a structure "
                             "is needed")
        emitter.handbacks.setdefault(entry, {})[register] = (name, struct, same)
    if memory.RESULT_HANDBACKS and not results_only:
        raise SystemExit("RESULT_HANDBACKS: no handback line of a result the function does not take")


def board_link_walked(known):
    """The tables of the elements kinds of memory.BOARD_LINK_WALKS (symbols.txt's table lines of those kinds)."""
    return {name for name, kind in known.record_tables.values() if kind in memory.BOARD_LINK_WALKS}


def board_array_enum():
    """ram.h's enum of the arrays of the board's areas table.c's descriptors name by number
    (memory.BOARD_ARRAY_NUMBERS, step 9 v9c)."""
    return (["/* the arrays of the board's areas table.c's descriptors name by number (memory.BOARD_ARRAY_NUMBERS): their",
             "   addresses are projection.c's, game_board_arrays */", "enum board_array", "{", "\tBOARD_ARRAY_NONE,"]
            + [f"\tBOARD_ARRAY_{member}," for member in memory.board_array_named()] + ["};"])


def board_array_bounds():
    """projection.c's game_board_arrays: the first and last addresses of each array of enum board_array and the bytes
    of one of its values, which the loader holds the program data's links to (memory.BOARD_ARRAY_NUMBERS)."""
    blocks = {block[1]: block for block in memory.board_arrays() + memory.board_record_arrays()}
    lines = ["", "/* the arrays of the board's areas table.c's descriptors name by number (enum board_array): their first and",
             "   last values' addresses and the bytes of a value, what the loader holds a link of the program's data to */",
             "const game_board_array game_board_arrays[] =", "{"]
    for member in memory.board_array_named():
        start, _member, kind, count = blocks[member]
        size = memory.element_bytes(kind)
        lines.append(f"\t[BOARD_ARRAY_{member}] = {{ 0x{start:08X}u, 0x{start + size * (count - 1):08X}u, {size}u }},")
    return lines + ["};"]


def board_link_member(emitter, kind, name, offset, bits, signed, count, target):
    """The member of a native record (memory.ROM_LINK_RECORDS) that member 'name' of 'kind' is when it is one of
    memory.BOARD_LINK_MEMBERS: (name, offset, "board", (the array's member, its page's high half, the C type of a
    pointer to its values), None); or one of memory.BOARD_STEP_MEMBERS: (name, offset, "step", (the array's member,
    the bytes of one of its values), None); None for any other."""
    jump = board_jumps.member(emitter, kind, name, offset, bits, signed, count, target)
    if jump is not None:
        return jump    # (a jump word of a list of the board's records: memory.BOARD_JUMP_MEMBERS, step 9 v9f)
    member = memory.BOARD_LINK_MEMBERS.get(f"{kind}.{name}")
    step = memory.BOARD_STEP_MEMBERS.get(f"{kind}.{name}")
    if member is None and step is None:
        return None
    arrays = [(start, each, number) for start, array, each, number in memory.board_arrays() if array in (member, step)]
    if step is not None:
        if member is not None or bits != 32 or signed or count is not None or target is not None \
                or kind in variants.RECORDS or len(arrays) != 1 or memory.half_kind(arrays[0][1]):
            raise SystemExit(f"BOARD_STEP_MEMBERS: {kind}.{name}: no single unsigned 32-bit number of a record of one "
                             "size, of bytes of values of an array of the board's areas")
        return name, offset, "step", (step, memory.element_bytes(arrays[0][1])), None
    records = [block for block in memory.board_record_arrays() if block[1] == member] \
        if memory.BOARD_RECORD_ADDRESSES and bits == 32 and memory.BOARD_LINK_ADDRESSES else []
    if records:
        # (the whole address of a record of an array of BOARD_RECORD_ARRAYS: memory.BOARD_RECORD_ADDRESSES, v9c)
        if signed or count is not None or target is not None or kind in variants.RECORDS or len(records) != 1 \
                or f"{kind}.{name}" in memory.BOARD_LINK_CLOSINGS:
            raise SystemExit(f"BOARD_RECORD_ADDRESSES: {kind}.{name}: no single unsigned 32-bit value of a record of "
                             "one size that holds addresses of records of an array of the board's areas")
        memory.record_addresses_used.add(f"{kind}.{name}")
        return name, offset, "board", (member, None, emitter.pointer_ctype(records[0][2])), None
    if bits == 32 and memory.BOARD_LINK_ADDRESSES:
        # (the whole address of a value of the array: memory.BOARD_LINK_ADDRESSES; no page, no closing value)
        if signed or count is not None or kind in variants.RECORDS or len(arrays) != 1 \
                or memory.element_bytes(arrays[0][1]) != 2 or f"{kind}.{name}" in memory.BOARD_LINK_CLOSINGS:
            raise SystemExit(f"BOARD_LINK_ADDRESSES: {kind}.{name}: no single unsigned 32-bit value of a record of one "
                             "size that holds links into an array of halfwords of the board's areas")
        return name, offset, "board", (member, None, emitter.pointer_ctype(arrays[0][1])), None
    if bits != 16 or count is not None or target is not None or kind in variants.RECORDS or len(arrays) != 1 \
            or memory.element_bytes(arrays[0][1]) != 2 \
            or arrays[0][0] >> 16 != (arrays[0][0] + 2 * arrays[0][2] - 1) >> 16:
        raise SystemExit(f"BOARD_LINK_MEMBERS: {kind}.{name}: no single 16-bit value of a record of one size that "
                         "holds links into an array of halfwords of the board's areas in one page")
    start, each, _number = arrays[0]
    closing = board_link_closing(kind, name, start, _number)
    if closing is not None:
        return name, offset, "board", (member, start & 0xFFFF0000, emitter.pointer_ctype(each), closing,
                                       start & 0xFFFF, (start + 2 * _number - 2) & 0xFFFF), None
    return name, offset, "board", (member, start & 0xFFFF0000, emitter.pointer_ctype(each)), None


def state_bytes_taken(emitter):
    """Stops the decompile where memory.STATE_BYTE_MEMBERS takes nothing, or where a byte and the page added to it that
    state_bytes.py made one value is no member's place in the C."""
    for name, origins in sorted(state_bytes.MERGED.items()):
        for origin in sorted(origins, key=lambda each: each or 0):
            if (name, origin) not in emitter.state_bytes_used:
                raise SystemExit(f"STATE_BYTE_MEMBERS: {name}: a byte with the page added to it (at {origin or 0:06X}) "
                                 "that is no member's place")
    if memory.STATE_BYTE_MEMBERS and not emitter.state_bytes_used:
        raise SystemExit("STATE_BYTE_MEMBERS: no member read as a place of the state")


def state_byte_member(emitter, kind, name, offset, bits, signed, count, target):
    """The member of a native record that member 'name' of 'kind' is when it is one of memory.STATE_BYTE_MEMBERS: (name,
    offset, "state_byte", (the elements kind, the page's address, the C type of a pointer to its values), None); None
    for any other."""
    held = memory.STATE_BYTE_MEMBERS.get(f"{kind}.{name}")
    if held is None:
        return None
    elements, page = held
    if bits != 8 or signed or count is not None or target is not None or kind in variants.RECORDS \
            or elements not in pointers.ELEMENTS or elements in pointers.ROM_STRUCTS \
            or elements in pointers.BOARD_STRUCTS or not isinstance(page, int) or page & 0xFF \
            or not memory.WORK_RAM[0] <= page < memory.WORK_RAM[1]:
        raise SystemExit(f"STATE_BYTE_MEMBERS: {kind}.{name}: no single unsigned byte of a record of one size that "
                         "holds the low byte of a value of an elements kind of the state's in a page of the work RAM")
    return name, offset, "state_byte", (elements, page, emitter.pointer_ctype(elements)), None


def board_link_closing(kind, name, start, number):
    """memory.BOARD_LINK_CLOSINGS: the value of member 'name' of 'kind' that stands for no value, or None; one that is
    a link into its array (from 'start', 'number' halfwords), or no 16-bit value, stops the decompile."""
    closing = memory.BOARD_LINK_CLOSINGS.get(f"{kind}.{name}")
    if closing is not None and (not isinstance(closing, int) or not 0 < closing <= 0xFFFF
                                or start & 0xFFFF <= closing < (start + 2 * number) & 0xFFFF):
        raise SystemExit(f"BOARD_LINK_CLOSINGS: {kind}.{name}: {closing!r} is no 16-bit value outside its array")
    return closing


def closed_values_member(kind, name, offset, bits, count, last):
    """The member of a native record of memory.CLOSED_RECORDS that 'name' of 'kind' is when it is its values closed by
    0: (name, offset, "values", bits, 0); None for any other field. One such kind whose last field is no array with no
    count, of 8 or 16 bits, stops the decompile."""
    if kind not in memory.CLOSED_RECORDS or not last:
        return None
    if count != 0 or bits not in (8, 16) or kind in variants.RECORDS:
        raise SystemExit(f"CLOSED_RECORDS: {kind}'s last field {name} is no array of 8 or 16 bits with no count of a "
                         "record of one size")
    return name, offset, "values", bits, 0


def closed_record_walks(known, names):
    """memory.CLOSED_RECORD_WALKS as closed_nexts.rewrite takes it: function -> (kind, the values' offset in the record,
    their width in bytes, the name of the member the loader makes, memory.CLOSED_RECORD_NEXTS). A kind of no
    CLOSED_RECORDS, values with no ROM_FOLLOWING entry, a kind none walks or a walk of no kind's, a function the
    program does not have, stops the decompile."""
    walks = {}
    for kind, member in sorted(memory.CLOSED_RECORD_NEXTS.items()):
        if kind not in memory.CLOSED_RECORDS or kind not in memory.ROM_LINK_RECORDS:
            raise SystemExit(f"CLOSED_RECORD_NEXTS: {kind} is no kind of CLOSED_RECORDS")
        if not member.isidentifier() or any(name == member for (struct, _o), (name, _t) in known.fields.items()
                                            if struct == kind):
            raise SystemExit(f"CLOSED_RECORD_NEXTS: {kind}.{member} is no new name for struct {kind}")
        if kind not in memory.CLOSED_RECORD_WALKS.values():
            raise SystemExit(f"CLOSED_RECORD_NEXTS: no function of CLOSED_RECORD_WALKS walks {kind}")
    functions = set(names.values())
    for function, kind in sorted(memory.CLOSED_RECORD_WALKS.items()):
        if kind not in memory.CLOSED_RECORD_NEXTS:
            raise SystemExit(f"CLOSED_RECORD_WALKS: {function}: {kind} is no kind of CLOSED_RECORD_NEXTS")
        if function not in functions:
            raise SystemExit(f"CLOSED_RECORD_WALKS: {function} is no function of the program")
        values = [(offset, following) for (struct, offset), (_name, following) in pointers.RECORD_VALUES.items()
                  if struct == kind]
        if len(values) != 1:
            raise SystemExit(f"CLOSED_RECORD_WALKS: {function}: {kind}'s values have no entry of ROM_FOLLOWING")
        offset, following = values[0]
        bits = int(known.arrays[following][1:])
        registers = [register for (name, register), struct in known.param_structs.items()
                     if name == function and struct == kind]
        if len(registers) != 1:
            raise SystemExit(f"CLOSED_RECORD_WALKS: {function}: no parameter of its points at a {kind} (a param line)")
        walks[function] = (kind, offset, bits // 8, memory.CLOSED_RECORD_NEXTS[kind], registers[0])
    return walks


def table_walk_splits(known, names):
    """memory.TABLE_WALK_SPLITS as walk_splits.rewrite takes it: function -> the tables in order, each (name, start,
    end, the size of its records or elements, {offset in the record: width in bytes} of its members of values). A
    function the program does not have, fewer than two tables, a name of no table of records or elements of
    symbols.txt's, tables that are not back to back, stop the decompile."""
    tables = {name: (address, kind) for address, (name, kind) in known.record_tables.items()}
    symbols = sorted(set(known.record_tables) | set(known.tables) | set(names))
    functions = set(names.values())
    splits = {}
    for function, wanted in sorted(memory.TABLE_WALK_SPLITS.items()):
        if function not in functions:
            raise SystemExit(f"TABLE_WALK_SPLITS: {function} is no function of the program")
        if len(wanted) < 2:
            raise SystemExit(f"TABLE_WALK_SPLITS: {function}: fewer than two tables")
        made = []
        for name in wanted:
            if name not in tables:
                raise SystemExit(f"TABLE_WALK_SPLITS: {function}: {name} is no table of records or elements")
            start, kind = tables[name]
            members = {}
            for (struct, offset), (_field, kind_of) in known.fields.items():
                if struct != kind or kind_of not in disassemble.VALUE_TYPES:
                    continue
                width = int(kind_of[1:]) // 8
                count = known.field_arrays.get((struct, offset), 1)    # (an array's elements; none for one with no count)
                for element in range(count or 0):
                    members[offset + element * width] = width
            end = next((address for address in symbols if address > start), start + known.structs[kind])
            made.append((name, start, end, known.structs[kind], members))
        for one, two in zip(made, made[1:]):
            if one[2] != two[1]:
                raise SystemExit(f"TABLE_WALK_SPLITS: {function}: {two[0]} does not start where {one[0]} ends")
        splits[function] = tuple(made)
    return splits


def closed_next_member(kind, members):
    """The members of the native records of 'kind', a kind of memory.CLOSED_RECORD_NEXTS, with the one the loader makes
    (name, the values' offset, "next", kind, None): a pointer to the record after it, right before its values."""
    at = next(index for index, member in enumerate(members) if member[2] == "values")
    return members[:at] + [(memory.CLOSED_RECORD_NEXTS[kind], members[at][1], "next", kind, None)] + members[at:]
def nested_view_place(emitter, view, name, parts, fields_of, size, rom_fields):
    """memory.NESTED_ROM_VIEWS: a place of the view 'view' (ROM_VIEWS' 'name': "object.FAMILY.MEMBER") that is an array
    of the view's records nested in an object family's scoped fields (symbols.txt's "scoped object FAMILY OFFSET
    MEMBER VIEW[N]"): each record's fields of the view are the family's ROM fields there, as MEMBER[i].FIELD (added to
    'rom_fields', and to RAM_FIELDS' where the view's field is one), and the place (name, family, start, count) for
    view_places; None for a place that is no such array."""
    if not memory.NESTED_ROM_VIEWS or len(parts) != 3 or parts[0] != "object":
        return None
    family, member = parts[1], parts[2]
    found = next(((offset, count) for offset, (nested, struct, count)
                  in emitter.layouts.scoped_nested.get(pointers.OBJECT, {}).get(family, {}).items()
                  if nested == member and struct == view), None)
    if found is None:
        return None
    start, count = found
    if name != member or start % 4 or size % 4:
        raise SystemExit(f"NESTED_ROM_VIEWS: {view} {name}: object.{family}.{member} is no array of the view's records "
                         "on 4-byte slots by its own name")
    if any(f[0] == family and start <= f[2] < start + size * count for f in rom_fields):
        raise SystemExit(f"NESTED_ROM_VIEWS: {view} {name}: {family} has ROM fields of its own inside "
                         f"object.{family}.{member}")
    for number in range(count):
        for _view, field, offset, ctype, bias in fields_of:
            place = start + number * size + offset
            text = f"{member}[{number}].{field}"
            rom_fields.append((family, text, place, ctype, bias))
            pointers.SCOPED_TARGETS.setdefault((pointers.OBJECT, family, place), pointers.TARGETS[(view, offset)])
            if (view, field) in emitter.ram_fields:
                emitter.ram_fields.add((f"object.{family}", text))
    emitter.nested_views_used.add((family, member))
    return name, family, start, count


def object_board_field(emitter, family, member, kind):
    """memory.OBJECT_BOARD_FIELDS: field 'member' of object family 'family' (in RAM_FIELDS), a link of 'kind' (a
    pointers.link_kind), into an array of the board's areas: the array (its C) in emitter.board_fields, as a struct's
    field's (the key ("object.FAMILY", member)); nothing for a link into the state."""
    if kind[0] not in memory.array_kinds():
        return
    start, array, _kind, _count = memory.board_array_block(kind[0])
    emitter.board_fields[(f"object.{family}", member)] = f"{memory.block_owner(start)}->{array}"


def object_board_guards(emitter):
    """Stops the decompile where memory.OBJECT_BOARD_FIELDS, BOARD_LINK_ADDRESSES, BOARD_MOVED_POINTERS or
    BOARD_BYTE_STORES, BOARD_INDEXED_VALUES or BOARD_SLICE_MOVES is on and takes nothing."""
    if memory.OBJECT_BOARD_FIELDS and not any(owner.startswith("object.") for owner, _member in emitter.board_fields):
        raise SystemExit("OBJECT_BOARD_FIELDS: no field of an object family's in RAM_FIELDS is a link into an array of "
                         "the board's areas")
    if memory.BOARD_LINK_ADDRESSES and not any(what == "board" and len(detail) == 3 and detail[1] is None
                                               for members in emitter.link_records.values()
                                               for _name, _offset, what, detail, _count in members):
        raise SystemExit("BOARD_LINK_ADDRESSES: no 32-bit member of BOARD_LINK_MEMBERS holds an address of the board's")
    if memory.BOARD_MOVED_POINTERS and not emitter.moved_fills_used:
        raise SystemExit("BOARD_MOVED_POINTERS: no pointer into an array of the board's areas is moved by whole values")
    if memory.BOARD_INDEXED_VALUES and not memory.indexed_values_used:
        raise SystemExit("BOARD_INDEXED_VALUES: no access to an array of the board's areas is by a number of its "
                         "values the code works out")
    if memory.BOARD_SLICE_MOVES and not emitter.board_slices_used:
        raise SystemExit("BOARD_SLICE_MOVES: no copy between values of an array of the board's areas and values of the "
                         "state's or the program's data is a memcpy")
    if memory.BOARD_BYTE_STORES and not emitter.byte_stores_used:
        raise SystemExit("BOARD_BYTE_STORES: no byte is stored into a halfword of an array of the board's areas")


def board_link_members_taken(emitter):
    """Stops the decompile where an entry of memory.BOARD_LINK_MEMBERS or BOARD_STEP_MEMBERS is no member of a native
    record's."""
    for option, what in (("BOARD_LINK_MEMBERS", "board"), ("BOARD_STEP_MEMBERS", "step"),
                         ("STATE_BYTE_MEMBERS", "state_byte")):
        for entry in sorted(getattr(memory, option)):
            kind, _dot, name = entry.partition(".")
            if not any(member[0] == name and member[2] == what for member in emitter.link_records.get(kind, ())):
                raise SystemExit(f"{option}: {entry} is no member of a kind of ROM_LINK_RECORDS")
    for entry in sorted(memory.BOARD_LINK_CLOSINGS):
        if entry not in memory.BOARD_LINK_MEMBERS:
            raise SystemExit(f"BOARD_LINK_CLOSINGS: {entry} is no entry of BOARD_LINK_MEMBERS")
    for kind in sorted(memory.CLOSED_RECORDS):
        if not any(member[2] == "values" for member in emitter.link_records.get(kind, ())):
            raise SystemExit(f"CLOSED_RECORDS: {kind} is no kind of ROM_LINK_RECORDS")


def board_link_walks(emitter, known):
    """memory.BOARD_LINK_WALKS: each kind -> the kind of the board's array its tables' pointers point into
    (Emitter.board_link_walks), each kind's tables (board_link_walk_tables); a kind of other values, or with a table
    that is not one of memory.BOARD_LINK_TABLES' (all into one array), stops the decompile."""
    emitter.board_link_walks, emitter.board_link_walk_tables = {}, {}
    for kind in sorted(memory.BOARD_LINK_WALKS):
        tables = sorted(name for name, its in known.record_tables.values() if its == kind)
        members = {emitter.board_link_tables.get(name) for name in tables}
        if pointers.ELEMENTS.get(kind) != "u16" or not tables or len(members) != 1 or None in members:
            raise SystemExit(f"BOARD_LINK_WALKS: {kind}: no kind of 16-bit values all whose tables are "
                             "BOARD_LINK_TABLES' into one array")
        member = members.pop()
        emitter.board_link_walks[kind] = next(each for _start, name, each, _count in memory.board_arrays()
                                              if name == member)
        emitter.board_link_walk_tables[kind] = tables


def state_link_tables(program, emitter, named, known):
    """memory.STATE_LINK_TABLES: each a table of the program's of 32-bit addresses of places of the state, which the
    loader makes an array of pointers into the state of (ROM_RECORD_STATE), its links the pointers the C reads
    (pointers.LINK_TABLES, Emitter.link_tables). A table that is no table of 32-bit values with a count, links typed
    as no structure of the state's blocks nor elements kind of the work RAM's, or a value that is no place of that
    kind (a record of STATE_BLOCKS of the structure; a place of the work RAM), stops the decompile."""
    for name in sorted(memory.STATE_LINK_TABLES):
        found = [(address, item) for address, item in named.tables.items() if item.name == name]
        if not memory.LOADED_TABLES or len(found) != 1 or found[0][1].bits != 32 or not found[0][1].count:
            raise SystemExit(f"STATE_LINK_TABLES: {name} is no table of 32-bit values with a count that the game "
                             "loads (memory.LOADED_TABLES)")
        address, item = found[0]
        target = known.targets.get(("global", address))
        kind = pointers.link_kind(target[0]) if target is not None and target[1] == 32 else None
        if kind is None or len(kind) != 2 or kind[1] or kind[0] in pointers.ROM_STRUCTS \
                or kind[0] not in pointers.STRUCTS and kind[0] not in pointers.ELEMENTS:
            raise SystemExit(f"STATE_LINK_TABLES: {name}'s links lead to no place of the state's")
        if kind[0] in pointers.ELEMENTS:
            start, end = memory.WORK_RAM
            places = range(start, end, emitter.layouts.TYPES[pointers.ELEMENTS[kind[0]]][0] // 8)    # (its values')
        else:
            places = {block + index * pointers.STRUCTS[kind[0]] for block, _member, struct, count
                      in memory.STATE_BLOCKS if struct == kind[0] for index in range(count)}
        for index in range(item.count):
            value = rom_value(program, address + 4 * index, 32)
            if value not in places:
                raise SystemExit(f"STATE_LINK_TABLES: {name}[{index}] is {value:06X}, no {kind[0]} of the state's")
        pointers.LINK_TABLES[name] = emitter.pointer_ctype(kind[0])
        emitter.link_tables[name] = kind[0]


def write_c(program, out_dir, trace=False, variables_path=None, split_webs=False, fields_path=None):
    REPORTS.mkdir(parents=True, exist_ok=True)    # (the passes below write their reports there)
    variables.WEBS_APART, variables.SIBLINGS = memory.OBJECT_TYPES, {}
    variables.UNTYPED = memory.OBJECT_UNTYPED
    variables.LEFTOVERS, variables.HANDED = memory.OBJECT_LEFTOVERS, {}
    built, failures = build_functions(program)
    if failures:
        raise SystemExit(f"{len(failures)} functions do not lift, the first: {failures[0][0]:06X} {failures[0][1]}")
    stage("functions built")
    if memory.HELD_NUMBERS:
        # (a register some functions keep one address of the board's in, through their calls: memory.HELD_NUMBERS)
        held_numbers.rewrite(built, memory.HELD_NUMBERS)
    if memory.TEXT_SPRITE_CALLS:
        text_sprites.rewrite(built, memory.TEXT_SPRITE_CALLS)    # (the text's sprites as the layer's call, step 9 v9f)
    flow = analyse(program, built)
    stage("data flow")
    if memory.SCRATCH_MASKS_PROVED:
        context_masks.check(built, flow)
    elif memory.SCRATCH_LOW_PARTS:
        raise SystemExit("SCRATCH_LOW_PARTS: the scratch context registers' masks are not proved "
                         "(SCRATCH_MASKS_PROVED)")
    low_bytes.run(built, flow)    # (memory.STATE_LOW_BYTES, step 9 r9e: before anything is taken out)
    dead_parts.run(built, flow)    # (memory.DEAD_WRITTEN_PARTS, step 9 r9f: found here, taken out where cleaned)
    found = signatures.compute(flow)
    check_dropped_high_halves(program, flow, found)
    if memory.CELL_PAIR_PARAMETERS:
        cell_pairs.widen(built, flow, found, program.names)    # (a text cell handed whole as two parameters, step 9 t9f)
    if memory.PACKED_PLACE_PARAMS:
        packed_places.widen(built, flow, found, program.names)    # (a place packed in one register as two parameters, step 9 t9g)
    stage("signatures")
    if memory.SCRATCH_OWN_WEBS:
        # (once the signatures are made: in the data flow's summaries the functions write none of the locals)
        SCRATCH_OWN_MOVED.update(scratch_webs.split(built, flow, found, program.names))
        if not SCRATCH_OWN_MOVED:
            raise SystemExit("SCRATCH_OWN_WEBS: no web of a scratch context register only its function reads")
        if memory.SCRATCH_UNTESTED_WALKS and not scratch_webs.UNTESTED_MOVED:
            raise SystemExit("SCRATCH_UNTESTED_WALKS: no link a walk of slots reads into a scratch context register "
                             "moved to a local")
    names = c_names(program, built)
    if memory.WORD_RECORD_READS:    # (step 9, v9j)
        word_reads.check_options(function.name for function in built.values())

    before = sum(len(block.statements) for function in built.values() for block in function.blocks.values())
    # what each function takes by value (as emit.py's by_value): its callers work out what they pass it as
    # the original does
    arguments = {}
    for entry, signature in found.items():
        registers = {value[1] for value in signature.params - signature.results if value[0] == "r"}
        returned = next(iter(signature.results)) if len(signature.results) == 1 else None
        if returned is not None and returned[0] == "r" and returned in signature.params:
            registers.add(returned[1])
        arguments[entry] = registers
    whole = set(signatures.CONTEXT) - set(signatures.SCRATCH_CONTEXT)    # global variables in C
    # of the functions the C has every call of (knownbits.across)
    closed = set(code_table(program, flow)) | set(signatures.OPEN) | set(program.second_entries) | {RESET_ADDRESS}
    # (what they hand back: calls through slots, tasks and interrupts read none of it)
    cleanup.RESULT_BITS, cleanup.RESULT_PARTS = result_widths(
        built, found, flow, set(signatures.OPEN) | set(program.second_entries) | {RESET_ADDRESS})
    live_after = {}
    live_at_start = {}
    expressions.KEEP_SITES = {(spot, int(value[1:])) for (_, spot, value) in own_web_names(disassemble.load_names(SYMBOLS)).local_structs
                              if spot != "entry" and value.startswith("r")}
    counts = counted_places.places(disassemble.load_names(SYMBOLS).fields) if memory.STATE_COUNTS else {}
    for entry, function in built.items():
        if memory.PACKED_PLACE_PARAMS:
            packed_places.begin()    # (step 9 t9g: what a call of the option reads, until the function's web is split)
        dead_parts.drop(function)    # (memory.DEAD_WRITTEN_PARTS, step 9 r9f)
        expressions.drop_repacks(function, flow)
        after, start = cleanup.eliminate(flow, function, found[entry].results, signatures.CONTEXT, arguments)
        expressions.tidy(function, flow, after, whole)
        if register_halves.run(function, flow, found[entry], program.names.get(entry)):
            after, start = cleanup.eliminate(flow, function, found[entry].results, signatures.CONTEXT, arguments)
            expressions.tidy(function, flow, after, whole)
        if memory.PACKED_PLACE_PARAMS and packed_places.run(function, flow, found[entry], program.names.get(entry),
                                                            program.names):
            # (a place packed in one register as its two halves: memory.PACKED_PLACE_PARAMS, step 9 t9g)
            after, start = cleanup.eliminate(flow, function, found[entry].results, signatures.CONTEXT, arguments)
            expressions.tidy(function, flow, after, whole)
        if function.name in memory.PAGE_LOCAL_POINTERS and page_locals.run(function, flow, found[entry], function.name):
            # (pointers into one record copied by their low halves: memory.PAGE_LOCAL_POINTERS)
            after, start = cleanup.eliminate(flow, function, found[entry].results, signatures.CONTEXT, arguments)
            expressions.tidy(function, flow, after, whole)
        if memory.PAGE_KEPT_WRITES and page_locals.keep_page(function, function.name):
            # (a pointer's low half over a register another handler left its page in: memory.PAGE_KEPT_WRITES)
            after, start = cleanup.eliminate(flow, function, found[entry].results, signatures.CONTEXT, arguments)
            expressions.tidy(function, flow, after, whole)
        if counted_places.fold(function, counts):
            after, start = cleanup.eliminate(flow, function, found[entry].results, signatures.CONTEXT, arguments)
            expressions.tidy(function, flow, after, whole)
        if function.name in memory.FOLDED_STEP_PLACES \
                and expressions.fold_step_places(function, signatures.CONTEXT):
            # (a register moved on from a kept pointer plus a constant: memory.FOLDED_STEP_PLACES)
            after, start = cleanup.eliminate(flow, function, found[entry].results, signatures.CONTEXT, arguments)
            expressions.tidy(function, flow, after, whole)
        if memory.WORD_RECORD_READS and word_reads.run(function):
            # (a native record's 32-bit value taken apart by other masks: memory.WORD_RECORD_READS, step 9 v9j)
            after, start = cleanup.eliminate(flow, function, found[entry].results, signatures.CONTEXT, arguments)
            expressions.tidy(function, flow, after, whole)
        if memory.STATE_BYTE_MEMBERS and state_bytes.merge(function.name, function):
            # (a byte of a native record and the page added to it, one value: memory.STATE_BYTE_MEMBERS)
            after, start = cleanup.eliminate(flow, function, found[entry].results, signatures.CONTEXT, arguments)
            expressions.tidy(function, flow, after, whole)
        results_of_calls = call_results(function, found, flow)
        if expressions.propagate_constants(function, results_of_calls, signatures.CONTEXT) \
                | expressions.fold_kept_constants(function, results_of_calls, signatures.CONTEXT):
            after, start = cleanup.eliminate(flow, function, found[entry].results, signatures.CONTEXT, arguments)
            expressions.tidy(function, flow, after, whole)
        if expressions.inline_registers(function, flow, after, whole):
            expressions.simplify_function(function)
        if expressions.switch_values(function, flow):
            after, start = cleanup.eliminate(flow, function, found[entry].results, signatures.CONTEXT, arguments)
            expressions.tidy(function, flow, after, whole)
        if memory.CELL_PAIR_PARAMETERS:
            # (a text cell handed whole as its character and its colour: step 9 t9f)
            cell_pairs.run(function, flow, found[entry], program.names.get(entry), program.names)
        if memory.CELL_CHARACTER_BYTES and cell_bytes.run(function, flow, found[entry], program.names.get(entry),
                                                                    program.names):
            # (a text cell's character byte apart from what its register keeps: step 9 t9f)
            after, start = cleanup.eliminate(flow, function, found[entry].results, signatures.CONTEXT, arguments)
            expressions.tidy(function, flow, after, whole)
            if expressions.inline_registers(function, flow, after, whole):
                expressions.simplify_function(function)
        live_after[entry] = after
        live_at_start[entry] = start
    counted_places.check(counts)
    expressions.check_step_places()
    for name in sorted(set(memory.PAGE_LOCAL_POINTERS) - page_locals.DONE):
        raise SystemExit(f"PAGE_LOCAL_POINTERS: {name} copies no low half of a pointer into its record over another's")
    for function_name, register in sorted(memory.PAGE_KEPT_WRITES - page_locals.KEPT):
        raise SystemExit(f"PAGE_KEPT_WRITES: {function_name} writes no low half of another register's into R{register}")
    for function_name, register in sorted(memory.REGISTER_HALVES - {row[:2] for row in register_halves.SPLIT}):
        raise SystemExit(f"REGISTER_HALVES: {function_name}'s R{register} is no register of two halfwords split in two")
    if memory.PACKED_PLACE_PARAMS:
        packed_places.check_used()    # (step 9 t9g)
    if memory.CELL_CHARACTER_BYTES:
        cell_bytes.check_used(set(program.names.values()), built, program.names)    # (step 9 t9f)
    if memory.CELL_PAIR_PARAMETERS:
        cell_pairs.check_used(set(program.names.values()))    # (step 9 t9f)
    for function_name in sorted(memory.LOAD_HALF_MERGES - {row[0] for row in register_halves.MERGED}):
        raise SystemExit(f"LOAD_HALF_MERGES: {function_name} has no long load merged into the write of its low half "
                         "after it")
    # the bits known zero, with what every call passes and every way back hands back (knownbits.across):
    # of the functions the C has every call of
    results_of_calls = {entry: call_results(function, found, flow) for entry, function in built.items()}
    passed, handed = knownbits.across(built, found, signatures.CONTEXT, results_of_calls, closed)
    for entry, function in built.items():
        knownbits.simplify(function, found[entry], signatures.CONTEXT, results_of_calls[entry], passed.get(entry),
                           handed)
        expressions.simplify_function(function)
    if memory.DIVISION_REMAINDERS and not knownbits.REMAINDERS:
        raise SystemExit("DIVISION_REMAINDERS: no division by a constant in the functions the C writes")
    if memory.KEPT_CONSTANT_BITS:
        # (and the constant written there before, read only by the part now folded, left out)
        for entry in kept_bits.fold_all(built, found, signatures.CONTEXT, results_of_calls, passed, handed):
            live_after[entry], live_at_start[entry] = cleanup.eliminate(flow, built[entry], found[entry].results,
                                                                        signatures.CONTEXT, arguments)
            expressions.tidy(built[entry], flow, live_after[entry], whole)
    known = own_web_names(disassemble.load_names(SYMBOLS))
    # the native records of several sizes (memory.ROM_LINK_RECORDS with variant lines): each member of each case at a
    # place of its own, which the rewriting below gives the reads
    variants.lay_out(known, memory.ROM_LINK_RECORDS)
    # the variables, tables and registers are macros: a field by the same name would be taken for one of them
    macros = {name for name, _ in list(known.variables.values()) + list(known.tables.values())
              + list(known.hardware.values()) + list(known.record_tables.values())}
    macros |= {name for (struct, _, _), (name, _) in known.overlays.items() if struct == "global"}
    macros |= {name for (struct, _), found in known.scoped.items() if struct == "global" for name, _ in found.values()}
    fields = {name for name, _ in known.fields.values()} | {name for (struct, _), found in known.scoped.items()
                                                             if struct != "global" for name, _ in found.values()}
    clashes = sorted((fields | set(known.structs)) & macros)
    if clashes:
        raise SystemExit(f"{SYMBOLS.name}: fields or structures named like a variable, table or register: "
                         + ", ".join(clashes))
    # the structures: the game's (pointers.STRUCTS, game_profile.py), and any other symbols.txt declares
    built_in = set(pointers.STRUCTS)
    pointers.STRUCTS.update(known.structs)
    pointers.ROM_STRUCTS = set(known.rom_structs)
    pointers.BOARD_STRUCTS = set(known.board_structs)
    # the program ROM's arrays of plain values a pointer walks, and its tables of records by name
    pointers.ELEMENTS = dict(known.arrays)
    # (a byte of an array of a memory that keeps one for each halfword of address, memory.HALF_AREAS: two of the
    # original's addresses a value, its byte at the first)
    for kind in memory.half_kinds():
        pointers.STRUCTS[kind] = memory.element_bytes(kind)
    pointers.UNALIGNED = set(known.unaligned)    # (of those, the ones at addresses not a multiple of their width)
    pointers.RECORD_TABLES = dict(known.record_tables)
    pointers.STATE_RECORDS = rom_copies.state_records(program.symbols, known)
    pointers.FIELD_ARRAYS = {key: (int(known.fields[key][1][1:]), count) for key, count in known.field_arrays.items()}
    # (a member records[] only where C allows it: records with no array past their own end, of a structure no table,
    # array or other structure holds whole)
    held_whole = {struct for _name, struct in known.record_tables.values()} \
        | {inner for _name, inner, _count in known.members.values()}
    pointers.RECORD_ARRAYS = {
        key: (known.record_array_names[key], records) for key, records in known.record_arrays.items()
        if not any(s == records and count is None for (s, _o), count in known.field_arrays.items())
        and not any(s == records for (s, _o) in known.record_arrays)
        and key[0] not in held_whole}
    # (a kind the loader makes native, memory.ROM_LINK_RECORDS, keeps the records that follow its records as a pointer
    # member, which C allows anywhere: tables of fade lists, a list whose entries are lists themselves)
    pointers.RECORD_ARRAYS.update({key: (known.record_array_names[key], records)
                                   for key, records in known.record_arrays.items() if key[0] in memory.ROM_LINK_RECORDS})
    # the arrays of a record's the code moves a pointer on to (memory.ROM_FOLLOWING)
    pointers.RECORD_VALUES = {}
    for entry, following in sorted(memory.ROM_FOLLOWING.items()):
        kind, _dot, member = entry.partition(".")
        # (or a native one whose values closed by 0 are its last member, memory.CLOSED_RECORDS: they follow its struct
        # in the native records too)
        if kind not in known.rom_structs or kind in known.arrays \
                or kind in memory.ROM_LINK_RECORDS and kind not in memory.CLOSED_RECORDS:
            raise SystemExit(f"ROM_FOLLOWING: {kind} is no record of the program ROM's read in place")
        records = next((offset for (struct, offset), name in known.record_array_names.items()
                        if struct == kind and name == member), None)
        values = next((offset for (struct, offset), (name, _type) in known.fields.items()
                       if struct == kind and name == member and (struct, offset) in known.field_arrays), None)
        if records is not None and known.record_arrays[(kind, records)] == following:
            # (records after it: a member of its struct, whatever holds the structure, as only pointers reach it)
            pointers.RECORD_ARRAYS[(kind, records)] = (member, following)
            pointers.RECORD_VALUES[(kind, records)] = (member, following)
        elif values is not None and following in known.rom_structs \
                and known.arrays.get(following) == known.fields[(kind, values)][1]:
            pointers.RECORD_VALUES[(kind, values)] = (member, following)
        else:
            raise SystemExit(f"ROM_FOLLOWING: {entry} is no array of {following}")
    pointers.ANY_KINDS = {}
    for kind, others in sorted(memory.ROM_ANY.items()):
        if kind not in known.rom_structs or kind in known.arrays or kind in memory.ROM_LINK_RECORDS \
                or any(struct == kind for struct, _offset in known.fields) \
                or any(other not in known.rom_structs
                       or other in memory.ROM_LINK_RECORDS and not queue_kinds.native(kind, other)    # (step 9, v9k)
                       for other in others):
            raise SystemExit(f"ROM_ANY: {kind} is no structure of the program ROM's with no fields, or one of "
                             f"{', '.join(others)} none read in place")
        pointers.ANY_KINDS[kind] = tuple(others)
    for option in ("ROM_SLOTS", "ROM_OWN_POINTERS", "ROM_TEMPS"):
        for function, kind in sorted(getattr(memory, option)):
            if kind not in known.rom_structs and not (option == "ROM_TEMPS" and kind in {
                    struct for _start, _member, struct, _count in memory.STATE_BLOCKS} | memory.STATE_PASSED_RECORDS):
                # (or the state's records)
                raise SystemExit(f"{option}: ({function}, {kind}): {kind} is no kind of the program ROM's")
    for (function, kind), how in sorted(memory.ROM_BYTE_COUNTS.items()):
        if kind not in known.rom_structs or how not in ("proved", "data"):
            raise SystemExit(f"ROM_BYTE_COUNTS: ({function}, {kind}): {kind} is no kind of the program ROM's, or {how} is "
                             "neither \"proved\" nor \"data\"")
    if memory.STATE_ENTRY_OFFSETS and not memory.STATE_WALK_RECORDS:
        raise SystemExit("STATE_ENTRY_OFFSETS: without STATE_WALK_RECORDS")
    if memory.STATE_BELOW and (not pointers.BELOW or any(
            memory.below_pairs(above, size, under) is None for above, (size, under) in pointers.BELOW.items())):
        raise SystemExit("STATE_BELOW: a structure pointers.BELOW names has a block of memory.STATE_BLOCKS with no "
                         "block of one record of the structure below it at that distance, or BELOW is empty")
    pointers.RINGS = {}
    for (struct, member), how in sorted(memory.STATE_RINGS.items()):
        ring_members = [(offset, inner, count) for (owner, offset), (name, inner, count) in known.members.items()
                 if owner == struct and name == member]
        if how != "proved" or len(ring_members) != 1 or ring_members[0][2] < 2 or ring_members[0][2] & (ring_members[0][2] - 1) \
                or ring_members[0][1] in known.rom_structs or ring_members[0][1] in known.board_structs \
                or not any(kind[:2] == (struct, 0) for kind in pointers.CONTEXT_KINDS.values()):
            raise SystemExit(f"STATE_RINGS: ({struct}, {member}): no member of {struct}'s with a power of two records "
                             f"of the state's, that a register the whole program shares points at, or {how} is not "
                             "\"proved\"")
        pointers.RINGS[ring_members[0][1]] = (struct, ring_members[0][0], ring_members[0][2])
    pointers.RING_OFFSETS = {}
    for name, (member, _functions) in sorted(memory.STATE_RING_OFFSETS.items()):
        struct, _, field = name.partition(".")
        offsets = [offset for (owner, offset), (found, kind) in known.fields.items()
                   if owner == struct and found == field and kind in ("u16", "s16")]
        rings = [element for element, (owner, _start, _count) in pointers.RINGS.items()
                 if memory.STATE_RINGS.get((owner, member)) and known.members.get((owner, _start), ("",))[0] == member]
        if len(offsets) != 1 or len(rings) != 1:
            raise SystemExit(f"STATE_RING_OFFSETS: {name}: no 16-bit field of the state's, or {member} no ring of "
                             "STATE_RINGS")
        owner, start, count = pointers.RINGS[rings[0]]
        blocks = [block + record * pointers.STRUCTS[owner] for block, _member, block_struct, records
                  in memory.STATE_BLOCKS if block_struct == owner for record in range(records or 0)]
        if not blocks or any(((block + start) & 0xFFFF) + count * pointers.STRUCTS[rings[0]] > 0x10000
                             for block in blocks):
            raise SystemExit(f"STATE_RING_OFFSETS: {name}: a block of {owner}'s whose ring {member} crosses its 64 KB "
                             "page, or none")
        pointers.RING_OFFSETS[(struct, offsets[0])] = rings[0]
    for function, kind in sorted(memory.STATE_SLOTS):
        if kind not in known.structs or kind in known.rom_structs or kind in known.board_structs \
                or (function, kind) in memory.ROM_SLOTS:
            raise SystemExit(f"STATE_SLOTS: ({function}, {kind}): {kind} is no structure of the state's")
    pointers.SLOTS = memory.ROM_SLOTS | memory.STATE_SLOTS
    for (function, kind), how in sorted(memory.STATE_BYTE_COUNTS.items()):
        if kind not in known.structs or kind in known.rom_structs or kind in known.board_structs or how != "proved" \
                or (function, kind) in memory.ROM_BYTE_COUNTS:
            raise SystemExit(f"STATE_BYTE_COUNTS: ({function}, {kind}): {kind} is no structure of the state's, or {how} is "
                             "not \"proved\"")
    pointers.BYTE_COUNTS = {**memory.ROM_BYTE_COUNTS, **memory.STATE_BYTE_COUNTS}
    for kind, others in sorted(memory.ROM_KIN.items()):
        for other in others:
            if (kind, other) in word_arrays.kin_pairs() and other in known.arrays and other not in known.rom_structs:
                continue    # (a record kind's lists an object puts together, records in its host part: step 9, v9j)
            if kind not in memory.ROM_PARAM_KINDS or kind not in known.rom_structs or other in known.rom_structs \
                    or other in known.board_structs or kind not in known.arrays \
                    or known.arrays.get(other) != known.arrays[kind]:
                raise SystemExit(f"ROM_KIN: {other} is no elements kind of the state's with the values of {kind}, one of "
                                 "the program ROM's and of ROM_PARAM_KINDS")
    for kind in sorted(memory.ROM_BACK_LISTS):
        if kind not in known.rom_structs or known.arrays.get(kind, "u")[0] != "s" \
                and not any(entry.startswith(f"{kind}.") for entry in memory.ROM_LINK_MIXED):
            raise SystemExit(f"ROM_BACK_LISTS: {kind} is no array of signed values of the program ROM's, nor a record of "
                             "ROM_LINK_MIXED")
    # (the lists of links closed by 0 with one more record after it that follow the records of a native kind: the loader
    # makes them arrays of pointers, and closed_lists.rewrite the code that walks them)
    pointers.CLOSED_LISTS = {}
    for (outer, _offset), records in known.record_arrays.items():
        if records in known.closed_lists and outer in memory.ROM_LINK_RECORDS:
            pointers.CLOSED_LISTS[records] = pointers.link_kind(known.targets[(records, 0)][0])[0]
    for (outer, _offset), records in known.record_arrays.items():
        if records in pointers.CLOSED_LISTS and outer not in memory.ROM_LINK_RECORDS:
            raise SystemExit(f"ROM_LINK_RECORDS: the closed lists {records} follow {outer} too, which is not in it")
    for _address, (table, kind) in known.record_tables.items():
        if kind in pointers.CLOSED_LISTS:
            raise SystemExit(f"ROM_LINK_RECORDS: {table} is a table of the closed lists {kind}: not native yet")
    pointers.SCOPED_ARRAYS = {(struct, family, offset): (int(known.scoped[(struct, family)][offset][1][1:]), count)
                              for (struct, family, offset), count in known.scoped_arrays.items()}
    # (with native records, memory.ROM_LINK_RECORDS: a constant read past a record whose records follow it is a field
    # of one of them, frames->pieces[0].sprite; the notes of the accesses are made before the kinds are checked)
    pointers.RECORD_ARRAY_READS = bool(memory.ROM_LINK_RECORDS)
    pointers.MEMBERS = {}
    for (struct, offset), (name, inner, count) in known.members.items():
        pointers.MEMBERS.setdefault(struct, {})[offset] = (name, inner, count)
    # the names a "STRUCT@BASE" may give its base by: the program's data, tables and tables of records
    pointers.BASES = {symbol.name: address for address, symbol in program.symbols.items() if symbol.kind == "data"}
    pointers.BASES.update({name: address for address, (name, _) in list(known.tables.items())
                           + list(known.record_tables.items())})
    # records of their own (not the game's blocks) come one after another: a pointer moved past one points
    # into the next (SegaSonic's flood fill walks its queue a record at a time)
    pointers.RUNS = set(known.structs) - built_in
    # what symbols.txt says a parameter, or a local variable where an instruction writes it, points at
    entries_by_name = {program.names[entry]: entry for entry in built}
    hints = {}
    variant_hints, variant_sites = {}, {}    # (those that point into records of several sizes: variants.hinted)
    for (function, *_), struct in list(known.param_structs.items()) + list(known.local_structs.items()):
        kind, dot, _case = struct.partition(".")
        if dot and kind in known.variants and kind not in variants.RECORDS:
            # (with its kind not native, its cases say nothing: variants.lay_out)
            raise SystemExit(f"ROM_LINK_RECORDS: {function} has a {struct}, a case of a kind that is not in it")
    for (function, register), struct in known.param_structs.items():
        if function in entries_by_name:
            hints.setdefault(entries_by_name[function], {})[register] = pointers.link_kind(struct)
            if variants.hinted(struct) is not None:
                variant_hints.setdefault(entries_by_name[function], {})[register] = variants.hinted(struct)
                hints[entries_by_name[function]][register] = (variants.hinted(struct)[0], 0)
    site_hints = {}
    variable_addresses = {name: address for address, (name, _) in known.variables.items()}

    def hinted_kind(struct):
        # &NAME: a pointer to that variable (the test mode's R20 at its settings, settings_magic)
        if struct.startswith("&"):
            return "global", variable_addresses[struct[1:]]
        return pointers.link_kind(struct)
    for (function, spot, value), struct in known.local_structs.items():
        if not value.startswith("r"):
            continue    # (a temporary or a stack slot: the structure is for registers only)
        if spot == "entry" and function in entries_by_name:
            hints.setdefault(entries_by_name[function], {})[int(value[1:])] = hinted_kind(struct)
            if variants.hinted(struct) is not None:
                variant_hints.setdefault(entries_by_name[function], {})[int(value[1:])] = variants.hinted(struct)
                hints[entries_by_name[function]][int(value[1:])] = (variants.hinted(struct)[0], 0)
        elif spot != "entry":
            site_hints[(spot, int(value[1:]))] = hinted_kind(struct)
            if variants.hinted(struct) is not None:
                variant_sites[(spot, int(value[1:]))] = variants.hinted(struct)
                site_hints[(spot, int(value[1:]))] = (variants.hinted(struct)[0], 0)
    # the object a function of a family runs on is that family's: the longest family (scoped object lines)
    # whose name starts the function's (fire_front_chase is fire_front's), as emit.py reads its fields
    object_families = sorted({family for (struct, family) in known.scoped if struct == "object"}, key=len, reverse=True)
    global_names = sorted({family for (struct, family) in known.scoped if struct == "global"}, key=len, reverse=True)
    families, global_families = {}, {}
    for entry in built:
        name = program.names[entry]
        family = next((family for family in object_families if name == family or name.startswith(family + "_")), None)
        if family is not None:
            families[entry] = family
        family = next((family for family in global_names if name == family or name.startswith(family + "_")), None)
        if family is not None:
            global_families[entry] = family    # as emit.global_family_of
    # a family's own name for a variable that says nothing of what it points at: the family reads it as a
    # number, whatever the variable's own line says it points at (test_mode_blink_address holds a cell on the
    # cursor pages and a text record of the ROM on the prompt pages)
    scoped_targets = dict(known.scoped_targets)
    for (struct, family), found_names in known.scoped.items():
        if struct == "global":
            for address, (_, kind) in found_names.items():
                scoped_targets.setdefault(("global", family, address), (None, int(kind[1:])))
    # (the values of an array of the board's areas the C keeps typed pointers into: an address of one is one)
    pointers.BOARD_ARRAY_PLACES = tuple(
        (start, start + memory.element_bytes(kind) * count, kind, memory.element_bytes(kind))
        for start, _member, kind, count in memory.board_arrays()) if memory.BOARD_POINTERS else ()
    pointers.HALF_KINDS = memory.half_kinds() if memory.BOARD_POINTERS else frozenset()
    pointers.BOARD_PLACE_MOVES = memory.BOARD_PLACE_MOVES
    typing = pointers.Program(built, flow, found,
                              {entry: call_results(function, found, flow) for entry, function in built.items()},
                              signatures.CONTEXT, known.targets, hints, site_hints, scoped_targets, families,
                              global_families)
    if variants.RECORDS:
        variants.rewrite(built, flow, found, names, variant_hints, variant_sites, families, program.mem.r32)
    if pointers.CLOSED_LISTS:
        closed_lists.rewrite(built, names, found, site_hints)
    if memory.CLOSED_RECORD_WALKS or memory.CLOSED_RECORD_NEXTS:
        # (the walks of records of values closed by 0 that go on with the record after them: memory.CLOSED_RECORD_WALKS)
        closed_nexts.rewrite(built, names, found, closed_record_walks(known, names))
    if memory.STATE_PAGE_WALKS:
        # (a register's low byte replaced inside one page of the state: memory.STATE_PAGE_WALKS)
        page_walks.rewrite(built, names, memory.STATE_PAGE_WALKS)
    if memory.TABLE_WALK_SPLITS:
        # (one register over tables back to back: a variable for each table's part, memory.TABLE_WALK_SPLITS)
        walk_splits.rewrite(built, names, found, table_walk_splits(known, names),
                            lambda address, bits: rom_value(program, address, bits))
    for name, register in sorted(memory.SCRATCH_KEPT):
        if not kept_temporaries(next((each for entry, each in built.items() if names[entry] == name), None), register,
                                flow):
            raise SystemExit(f"SCRATCH_KEPT: {name} reads no temporary back from R{register}")
    if memory.STATE_INTERIOR_SETS:
        # (where a register holds a fixed address inside a structure of a record of the state's: that structure)
        pointers.STATE_PLACES = (pointers.Layouts((), known), memory.STATE_BLOCKS)
    fields, accesses = typing.run()
    pointers.STATE_PLACES = None
    for entry, function in built.items():
        structure.keep_noted(function, (live_after[entry], fields[entry]))
    through = [(hit[1], hit[2]) for found_fields in fields.values() for hit in found_fields.values()
               if hit[0] == "global"]
    data_names = {address: symbol.name for address, symbol in program.symbols.items() if symbol.kind == "data"}
    shared, own = family_accesses(built, names, known)
    layouts = pointers.Layouts(accesses, known)
    if memory.FIELD_VALUES or memory.FIELD_VALUE_SOURCES or memory.FIELD_VALUE_FOLDS or memory.FIELD_VALUE_DATA \
            or memory.VALUE_RANGE_FOLDS:    # (step 9, r9g; r9h)
        field_values.TABLES = field_values.table_places(known, names, data_names)
        field_values.run(built, found, signatures.CONTEXT,
                         {entry: call_results(function, found, flow) for entry, function in built.items()},
                         passed, handed, fields, layouts, lambda address: rom_value(program, address, 8))
    named = memory.Memory(known, shared + through, data_names, own, layouts)
    always = {entry: set(summary.always) for entry, summary in flow.summaries.items()}
    stage("before the emitter")
    emitter = emit.Emitter(built, found, names, signatures.CONTEXT, needs_return_address(built), named, always,
                           program.mem.r32, trace)
    emitter.layouts = layouts
    for kind, others in sorted(memory.ROM_STRUCT_KIN.items()):
        # (memory.ROM_STRUCT_KIN: a record of the program ROM's a parameter takes, and structures of the state's
        # with its first members: the same widths and signs at the same offsets, its array of values theirs)
        if kind not in memory.ROM_PARAM_KINDS or kind not in pointers.ROM_STRUCTS:
            raise SystemExit(f"ROM_STRUCT_KIN: {kind} is no record of the program ROM's of ROM_PARAM_KINDS")
        for other in others:
            if other not in pointers.STRUCTS or other in pointers.ROM_STRUCTS or other in pointers.BOARD_STRUCTS:
                raise SystemExit(f"ROM_STRUCT_KIN: {other} is no structure of the state's")
            for offset, bits in sorted(layouts.fields.get(kind, {}).items()):
                array, theirs = pointers.FIELD_ARRAYS.get((kind, offset)), pointers.FIELD_ARRAYS.get((other, offset))
                if layouts.fields.get(other, {}).get(offset) != bits \
                        or layouts.signed.get(other, {}).get(offset) != layouts.signed[kind].get(offset) \
                        or (array is None) != (theirs is None) \
                        or array is not None and array[1] is not None and array != theirs:
                    raise SystemExit(f"ROM_STRUCT_KIN: {other} has no member of {kind}'s at {offset:X} (the same "
                                     "width and sign, an array of the same values)")
    emitter.reroll_statements = True    # an unrolled copy or clear as the loop it does (emit.rerolled_statements)
    emitter.register_names = dict(known.registers)
    emitter.writes = {entry: set(summary.writes) for entry, summary in flow.summaries.items()}
    emitter.second_entries = dict(program.second_entries)
    emitter.param_pointers = {entry: set(kinds) for entry, kinds in hints.items()}
    emitter.referenced = referenced_addresses(program)
    table = code_table(program, flow)
    returns = {}    # (memory.CODE_RETURNS: the return addresses the program keeps, each a row with no function)
    if memory.CODE_RETURNS:
        keeping = needs_return_address(built)
        callers = {}
        for entry, function in built.items():
            for block in function.blocks.values():
                for statement in block.statements:
                    if isinstance(statement, ir.Call) and statement.target is not None \
                            and (statement.target & 0xFFFFFF) in keeping and statement.return_address is not None:
                        callers.setdefault(names[entry], set()).add(statement.return_address)
        for caller, addresses in sorted(callers.items()):
            for index, address in enumerate(sorted(addresses)):
                returns[address] = f"SPAWNED_BY_{caller}" + (f"_{index + 1}" if index else "")
        table = sorted(set(table) | set(returns))
    code_names = {**{address: names[address] for address in table if address in names}, **returns}
    if memory.CODE_FIELDS:
        # the state holds a function's number (its place in 'table' + 1: an index into game_functions[]), not its
        # address, which only the projection (world_project, src/projection.c) puts back
        if memory.HOST is None:
            raise SystemExit("CODE_FIELDS: the projection that puts the addresses back is HOST's (memory.HOST)")
        emitter.code_addresses = {address: "FUNCTION_" + code_names[address] for address in table
                                  if address >= 0x1000 and address in code_names}
    else:
        emitter.code_addresses = {address: names[address] + "_ADDRESS" for address in table
                                  if address >= 0x1000 and address in names}
    if memory.CODE_FIELDS and memory.HOST:
        nested = emitter.layouts.nested

        def loop_index(depth):
            return "index" if depth == 0 else f"index_{depth + 1}"

        def places(struct, target, text, count, loops):
            """(C expression, enclosing loop bounds) of each place 'struct' holds a 'target' in: an array at
            any level is a loop of its own."""
            if count and count > 1:
                text, loops = f"{text}[{loop_index(len(loops))}]", loops + [count]
            if struct == target:
                return [(text, loops)]
            found = []
            for _offset, (name, inner, inner_count) in sorted(nested.get(struct, {}).items()):
                found += places(inner, target, f"{text}.{name}", inner_count, loops)
            return found
    if memory.RAM_FIELDS and not memory.ROM_FIELDS:
        raise SystemExit("RAM_FIELDS: they are kept by ROM_FIELDS' machinery, which has none here")
    # (step 9 v9c: before BOARD_AREAS', whose guard needs CODE_FIELDS too, so that this one is reachable)
    if memory.BOARD_ARRAY_NUMBERS and not (memory.CODE_FIELDS and memory.board_array_named()):
        raise SystemExit("BOARD_ARRAY_NUMBERS: needs CODE_FIELDS (projection.c) and an array that BOARD_LINK_MEMBERS or "
                         "BOARD_LINK_TABLES names")
    for member in memory.board_array_named() if memory.BOARD_ARRAY_NUMBERS else ():
        if member not in {block[1] for block in memory.board_arrays() + memory.board_record_arrays()}:
            raise SystemExit(f"BOARD_ARRAY_NUMBERS: {member} is no array of BOARD_BLOCKS")
    if memory.BOARD_AREAS:
        if not memory.CODE_FIELDS:
            raise SystemExit("BOARD_AREAS: projection.c points the areas at the board's memories, and only "
                             "CODE_FIELDS writes it")
        for area in sorted(set(memory.BOARD_AREAS) - set(memory.PLAIN_HARDWARE)):
            raise SystemExit(f"BOARD_AREAS: {area} is no plain memory of the board (PLAIN_HARDWARE)")
    for area in sorted(memory.LANE_AREAS - set(memory.BOARD_AREAS)):
        raise SystemExit(f"LANE_AREAS: {area} is no area of BOARD_AREAS")
    for area in sorted(memory.HALF_AREAS - set(memory.BOARD_AREAS)):
        raise SystemExit(f"HALF_AREAS: {area} is no area of BOARD_AREAS")
    for area in sorted(memory.HALF_AREAS & memory.LANE_AREAS):
        raise SystemExit(f"HALF_AREAS: {area} is in LANE_AREAS too")
    for address, member, struct, count in memory.BOARD_BLOCKS:
        area = memory.hardware_area(address)
        if area not in memory.BOARD_AREAS:
            raise SystemExit(f"BOARD_BLOCKS: {member} is in no area of BOARD_AREAS")
        if struct not in pointers.STRUCTS and struct not in pointers.ELEMENTS:
            raise SystemExit(f"BOARD_BLOCKS: {member}'s {struct} is no structure of symbols.txt")
        size = memory.element_bytes(struct) if struct in pointers.ELEMENTS else pointers.STRUCTS[struct]
        if struct in pointers.ELEMENTS and area in memory.LANE_AREAS and size != 2:
            # (an array of plain values in a memory of lanes: each its word, so of 16 bits)
            raise SystemExit(f"BOARD_BLOCKS: {member} is an array of values of {size * 8} bits in a memory of 16-bit "
                             "words in the host's order (LANE_AREAS)")
        if area in memory.HALF_AREAS and (struct not in pointers.ELEMENTS or size != 2):
            # (a byte for each halfword of address: only arrays of bytes, a value every two addresses)
            raise SystemExit(f"BOARD_BLOCKS: {member} is no array of bytes, in a memory of a byte for each halfword "
                             "(HALF_AREAS)")
        if address + size * count > next(end for start, end, name in memory.HARDWARE if name == area):
            raise SystemExit(f"BOARD_BLOCKS: {member} runs past the end of {area}")
    for member in sorted(set(memory.ARRAY_INDEXES) - {block[1] for block in memory.board_arrays() + memory.board_record_arrays()}):
        raise SystemExit(f"ARRAY_INDEXES: {member} is no array of BOARD_BLOCKS")
    for member in sorted(memory.ARRAY_NAMES - {block[1] for block in memory.board_arrays()}):
        raise SystemExit(f"ARRAY_NAMES: {member} is no array of BOARD_BLOCKS")
    if memory.BOARD_RECORD_ARRAYS and not memory.BOARD_POINTERS:
        # (memory.BOARD_RECORD_ARRAYS: pointers of the host's to the records, which BOARD_POINTERS gives)
        raise SystemExit("BOARD_RECORD_ARRAYS: needs BOARD_POINTERS")
    for member in sorted(memory.BOARD_RECORD_ARRAYS - {block[1] for block in memory.BOARD_BLOCKS}):
        raise SystemExit(f"BOARD_RECORD_ARRAYS: {member} is no block of BOARD_BLOCKS")
    for _start, member, struct, _count in memory.board_record_arrays():
        if struct in pointers.ELEMENTS or struct not in pointers.STRUCTS:
            raise SystemExit(f"BOARD_RECORD_ARRAYS: {member} is no array of records ({struct})")
    for struct in sorted(set(memory.BOARD_RECORD_DISTANCES) - {block[2] for block in memory.board_record_arrays()}):
        raise SystemExit(f"BOARD_RECORD_DISTANCES: {struct} is no kind of BOARD_RECORD_ARRAYS")
    device_calls.check_options()    # (memory.DEVICE_CALLS, step 9 v9b)
    device_reads.check_options()    # (memory.DEVICE_READ_CALLS, step 9 v9h)
    device_scopes.check_options()    # (memory.DEVICE_SCOPES, step 9 v9h)
    slot_elements.check_options()    # (memory.SLOT_ELEMENT_POINTERS, step 9 v9h)
    device_arrays.check_options()    # (memory.DEVICE_FIELD_ARRAYS, step 9 v9i)
    device_moves.check_options()    # (memory.DEVICE_MOVES, step 9 v9i)
    draw_copies.check_options()    # (memory.DRAW_RECORD_COPIES, step 9 v9i)
    record_links.check_options()    # (memory.RECORD_LINKS, step 9 v9b)
    block_calls.check_options()    # (memory.BLOCK_CALLS, step 9 v9c)
    draw_calls.check_options()    # (memory.DRAW_CALLS, step 9 v9d)
    board_jumps.check_options()    # (memory.BOARD_JUMP_MEMBERS, step 9 v9f)
    text_cells.check_options()    # (memory.TEXT_CELL_CALLS, step 9 t9)
    cell_params.check_options()    # (memory.CELL_PARAMETERS, step 9 t9d)
    cell_records.check_options()    # (memory.CELL_RECORDS, step 9 t9e)
    cell_bytes.check_options()    # (memory.CELL_CHARACTER_BYTES, step 9 t9f)
    cell_pairs.check_options()    # (memory.CELL_PAIR_PARAMETERS, step 9 t9f)
    cell_reads.check_options()    # (memory.CELL_WORD_READS, step 9 t9h)
    cell_fills.check_options()    # (memory.CONSTANT_CELL_FILLS, step 9 t9h)
    cell_storage.check_options()    # (memory.TEXT_CELL_STORAGE, step 9 t9h)
    task_places.check_options()    # (memory.LEVEL_STACK_LOADS, TASK_START_PLACES, step 9 r9d)
    if memory.BOARD_RECORD_ADDRESSES and not (memory.BOARD_LINK_ADDRESSES and memory.board_record_arrays()):
        raise SystemExit("BOARD_RECORD_ADDRESSES: needs BOARD_LINK_ADDRESSES and an array of BOARD_RECORD_ARRAYS")
    for member in sorted(memory.ARRAY_NAMES & set(memory.ARRAY_INDEXES)):
        raise SystemExit(f"ARRAY_NAMES: {member} has its numbers from ARRAY_INDEXES already")
    if memory.DEVICE_NUMBERS and not memory.CODE_FIELDS:
        raise SystemExit("DEVICE_NUMBERS: projection.c keeps the registers' addresses, and only CODE_FIELDS writes it")
    emitter.ram_fields = set()
    emitter.board_fields = {}    # (struct, member) of ram_fields' links into an array of the board's areas -> the array
    emitter.state_low = set()    # (family, member) of memory.STATE_LOW_LINKS
    # (the variables symbols.txt gives a kind of the arrays of a memory of a byte for each halfword, memory.HALF_AREAS:
    # the only pointers into one the C keeps; any other place there stays on the bus, as the memory test's bytes)
    emitter.half_pointers = {(function, known.params.get((function, register))) for (function, register), struct
                             in known.param_structs.items() if struct in pointers.HALF_KINDS} \
        | {(key[0], known.locals[key]) for key, struct in known.local_structs.items() if struct in pointers.HALF_KINDS}

    def state_target(kind):
        # (a link into the state: to the start of one of its structures, or of an object of a family, whose
        # fields the pointer reads by the family's names, as symbols.txt's object.FAMILY says, or to a value of one of
        # its arrays of values)
        return kind[0] in pointers.STRUCTS and kind[0] not in pointers.ROM_STRUCTS \
            and kind[0] not in pointers.BOARD_STRUCTS and not kind[1] \
            or kind[0] in memory.array_kinds() and not kind[1]
    if memory.ROM_FIELDS:
        if memory.HOST is None:
            raise SystemExit("ROM_FIELDS: the projection that puts the addresses back is HOST's (memory.HOST)")
        if not memory.CODE_FIELDS:
            raise SystemExit("ROM_FIELDS: an object's family comes from its handler, a code field (memory.CODE_FIELDS)")
        rom_fields = []
        record_fields = []
        view_fields = []
        global_fields = []
        for entry in sorted(memory.STATE_LOW_LINKS - memory.RAM_FIELDS):
            raise SystemExit(f"STATE_LOW_LINKS: {entry} is not in RAM_FIELDS")
        for entry in sorted(memory.ROM_FIELDS | memory.RAM_FIELDS):
            parts = entry.split(".")
            state_link = entry in memory.RAM_FIELDS
            if entry in memory.ROM_FIELDS and state_link:
                raise SystemExit(f"RAM_FIELDS: {entry} is in ROM_FIELDS too")
            if state_link and (parts[0] == "global" or len(parts) != (3 if parts[0] == "object" else 2)):
                raise SystemExit(f"RAM_FIELDS: {entry} is no struct.member of a structure with no families, nor an "
                                 "object.family.member")
            if len(parts) == 2 and parts[0] == "global":
                # (a variable of the state, by its name or a scoped global's name for it: HOST->NAME)
                name = parts[1]
                address = next((a for a, (n, _t) in known.variables.items() if n == name), None)
                target = known.targets.get(("global", address)) if address is not None else None
                if address is None:
                    for (struct, family), found_names in known.scoped.items():
                        for a, (n, _t) in found_names.items():
                            if struct == "global" and n == name:
                                address, target = a, known.scoped_targets.get(("global", family, a))
                if address is None:
                    raise SystemExit(f"ROM_FIELDS: {entry} is no variable of the state")
                if address % 4 or target is None or target[1] != 32:
                    raise SystemExit(f"ROM_FIELDS: {entry} holds no 32-bit link")
                if name in memory.HOST_VARIABLES:
                    raise SystemExit(f"ROM_FIELDS: {entry} is a HOST variable already (memory.HOST_VARIABLES)")
                kind = pointers.link_kind(target[0])
                if kind[0] not in pointers.ROM_STRUCTS:
                    raise SystemExit(f"ROM_FIELDS: {entry} points at no ROM structure")
                global_fields.append((name, address, emitter.pointer_ctype(kind[0]), kind[1], kind[0]))
                # (every name the C may give its place: the variable's, and the scoped globals')
                place_names = {known.variables[address][0]} if address in known.variables else set()
                for (struct, family), found_names in known.scoped.items():
                    if struct == "global" and address in found_names:
                        place_names.add(found_names[address][0])
                for other in place_names:
                    emitter.global_place_names[other] = name
                continue
            if len(parts) == 2:
                # (a field of a structure with no families: the same in every record, struct car's; or of a view
                # of an object family's fields, memory.ROM_VIEWS)
                struct, member = parts
                if struct == "object" or struct not in emitter.layouts.names:
                    raise SystemExit(f"ROM_FIELDS: {entry} is no struct.member of a structure with no families")
                if state_link and (struct in pointers.ROM_STRUCTS or struct in pointers.BOARD_STRUCTS):
                    # (a record of the program's data or of the board's memories has no host part to keep it)
                    raise SystemExit(f"RAM_FIELDS: {entry} is no field of a structure of the state")
                offset = next((off for off, name in emitter.layouts.names[struct].items() if name == member), None)
                # (a 16-bit link into an array of the board's areas, whose page is its holder's: memory.BOARD_LINK_PAGES)
                low_link = state_link and entry in memory.BOARD_LINK_PAGES
                if offset is None or offset % (2 if low_link or entry in memory.RAM_FIELDS_HALFWORD_OFFSETS else 4):
                    raise SystemExit(f"ROM_FIELDS: {entry} is no field of struct {struct}")
                # (the C's text of a place names it: no other structure or family may have a member of its name)
                for other, names_of in emitter.layouts.names.items():
                    if other != struct and member in names_of.values():
                        raise SystemExit(f"ROM_FIELDS: {entry}: struct {other} has a member {member} too")
                for other, families in emitter.layouts.scoped.items():
                    for family, scoped in families.items():
                        if any(name == member for name, _bits, _signed in scoped.values()):
                            raise SystemExit(f"ROM_FIELDS: {entry}: {other}.{family} has a member {member} too")
                target = pointers.TARGETS.get((struct, offset))
                if target is None or target[1] != (16 if low_link else 32):
                    raise SystemExit(f"ROM_FIELDS: {entry} holds no {16 if low_link else 32}-bit link")
                kind = pointers.link_kind(target[0])
                if state_link:
                    if not state_target(kind) or (struct in memory.ROM_VIEWS and not memory.STATE_VIEW_LINKS):
                        raise SystemExit(f"RAM_FIELDS: {entry} points at no structure of the state, at its start")
                    if struct in memory.ROM_VIEWS:
                        # (a view's link into the state, the family's at each of its places: memory.STATE_VIEW_LINKS;
                        # the views' check below holds it to the family's fields there, kind and distance)
                        if kind[0] in memory.array_kinds():
                            raise SystemExit(f"STATE_VIEW_LINKS: {entry} is a link into an array of the board's areas")
                        emitter.view_links_used.add(entry)
                    emitter.ram_fields.add((struct, member))
                    if kind[0] in memory.array_kinds():
                        # (a link into an array of the board's areas: a pointer to one of its values)
                        start, array, _kind, _count = memory.board_array_block(kind[0])
                        emitter.board_fields[(struct, member)] = f"{memory.block_owner(start)}->{array}"
                    if low_link:
                        if kind[0] not in memory.array_kinds():
                            raise SystemExit(f"BOARD_LINK_PAGES: {entry} is no link into an array of the board's areas")
                        emitter.board_low[(struct, member)] = memory.BOARD_LINK_PAGES[entry]
                elif kind[0] not in pointers.ROM_STRUCTS:
                    raise SystemExit(f"ROM_FIELDS: {entry} points at no ROM structure")
                (view_fields if struct in memory.ROM_VIEWS else record_fields).append(
                    (struct, member, offset, emitter.pointer_ctype(kind[0]), kind[1]))
                continue
            if len(parts) != 3:
                raise SystemExit(f"ROM_FIELDS: {entry} is no struct.family.member")
            struct, family, member = parts
            if struct != "object":
                raise SystemExit(f"ROM_FIELDS: {entry} is no struct.family.member")
            scoped = emitter.layouts.scoped.get("object", {}).get(family, {})
            offset = None
            for off, (name, _bits, _signed) in scoped.items():
                if name == member:
                    offset = off
                    break
            if offset is None:
                raise SystemExit(f"ROM_FIELDS: {entry} is no scoped field")
            # (a 16-bit link into the object's own page: memory.STATE_LOW_LINKS)
            low_link = entry in memory.STATE_LOW_LINKS
            if low_link and not state_link:
                raise SystemExit(f"STATE_LOW_LINKS: {entry} is not in RAM_FIELDS")
            if offset % (2 if low_link else 4):
                raise SystemExit(f"ROM_FIELDS: {entry} is no scoped field")
            target = pointers.SCOPED_TARGETS.get(("object", family, offset))
            if target is None or target[1] != (16 if low_link else 32):
                raise SystemExit(f"ROM_FIELDS: {entry} holds no {16 if low_link else 32}-bit link")
            link = target[0]
            kind = pointers.link_kind(link)
            if state_link:
                if not state_target(kind) or kind[0] in memory.array_kinds() and (low_link or not memory.OBJECT_BOARD_FIELDS) \
                        or (low_link and kind[1]):
                    raise SystemExit(f"RAM_FIELDS: {entry} points at no structure of the state, at its start")
                if low_link and any(f[0] == family and f[2] // 4 == offset // 4 for f in rom_fields):
                    raise SystemExit(f"STATE_LOW_LINKS: {entry} shares its host part's slot with another field")
                object_board_field(emitter, family, member, kind)
                emitter.ram_fields.add((f"object.{family}", member))
                if low_link:
                    emitter.state_low.add((family, member))
            elif kind[0] not in pointers.ROM_STRUCTS:
                raise SystemExit(f"ROM_FIELDS: {entry} points at no ROM structure")
            bias = kind[1]
            ctype = emitter.pointer_ctype(kind[0])
            rom_fields.append((family, member, offset, ctype, bias))
        rom_fields.sort(key=lambda f: (f[0], f[2]))
        rom_families = sorted(set(f[0] for f in rom_fields))
        if memory.RAM_FIELDS_HALFWORD_OFFSETS:
            held_rule.check_offsets(emitter)
        record_fields.sort(key=lambda f: (f[0], f[2]))
        record_structs = sorted(set(f[0] for f in record_fields))
        view_fields.sort(key=lambda f: (f[0], f[2]))
        # the views' places: view -> [(name, family, offset of the place in the object)]
        view_places = {}
        for view, starts in sorted(memory.ROM_VIEWS.items()):
            fields_of = [f for f in view_fields if f[0] == view]
            if not fields_of or fields_of[0][2]:
                raise SystemExit(f"ROM_VIEWS: {view} has no field in ROM_FIELDS at its start")
            size = pointers.STRUCTS.get(view)
            if size is None:
                raise SystemExit(f"ROM_VIEWS: {view} is no structure")
            for name, start in sorted(starts.items()):
                parts = start.split(".")
                array_place = nested_view_place(emitter, view, name, parts, fields_of, size, rom_fields)
                if array_place is not None:
                    view_places.setdefault(view, []).append(array_place)
                    continue
                found = next((f for f in rom_fields if len(parts) == 3 and parts[0] == "object"
                              and (f[0], f[1]) == (parts[1], parts[2])), None)
                if found is None:
                    raise SystemExit(f"ROM_VIEWS: {view} {name}: {start} is no ROM field of an object family")
                family, place = found[0], found[2] - fields_of[0][2]
                inside = [f for f in rom_fields if f[0] == family and place <= f[2] < place + size]
                if len(inside) != len(fields_of) or any(
                        (f[2] - place, f[3], f[4]) != (v[2], v[3], v[4]) for f, v in zip(inside, fields_of)) or any(
                        ((f"object.{f[0]}", f[1]) in emitter.ram_fields) != ((v[0], v[1]) in emitter.ram_fields)
                        for f, v in zip(inside, fields_of)):
                    raise SystemExit(f"ROM_VIEWS: {view} {name}: {family}'s ROM fields from offset {place:X} are not "
                                     f"{view}'s ({', '.join(v[1] for v in fields_of)}) at the same distances and types")
                view_places.setdefault(view, []).append((name, family, place))
        for view in sorted({f[0] for f in view_fields} - set(view_places)):
            raise SystemExit(f"ROM_FIELDS: {view} is a structure the state does not hold, and no view "
                             "(memory.ROM_VIEWS)")
        if memory.NESTED_ROM_VIEWS:
            # (with the family's fields of the views' arrays nested in its own: NESTED_ROM_VIEWS)
            rom_fields.sort(key=lambda f: (f[0], f[2]))
            rom_families = sorted(set(f[0] for f in rom_fields))
        emitter.rom_fields = rom_fields
        emitter.record_fields = record_fields + view_fields
        emitter.record_structs = set(record_structs)
        global_fields.sort(key=lambda f: f[1])
        emitter.global_fields = global_fields
        # the fields that hold a link or a number (memory.ROM_MIXED): (struct, link member) or ("global", link name)
        # -> the number's name, a name symbols.txt gives the same place
        rom_mixed = {}
        for entry, number in sorted(memory.ROM_MIXED.items()):
            low_mixed = memory.STATE_LOW_MIXED and entry in memory.STATE_LOW_LINKS
            if entry not in memory.ROM_FIELDS and not low_mixed:
                raise SystemExit(f"ROM_MIXED: {entry} is no entry of ROM_FIELDS")
            parts = entry.split(".")
            if low_mixed:
                # (an object's 16-bit link into its own page or a number, memory.STATE_LOW_MIXED: the number a name of
                # its own, ram.h writes it beside the field's in a union of the family's)
                family_names = {name for name, _bits, _signed
                         in emitter.layouts.scoped.get("object", {}).get(parts[1], {}).values()}
                if not number.isidentifier() or number in family_names:
                    raise SystemExit(f"STATE_LOW_MIXED: {entry}: {number} is no new name for object.{parts[1]}")
                rom_mixed[(f"object.{parts[1]}", parts[2])] = number
                emitter.low_mixed_used.add(entry)
            elif parts[0] == "global":
                # (the number is the variable's own name, the link a scoped global's name for the same place)
                address = next(f[1] for f in global_fields if f[0] == parts[1])
                if known.variables.get(address, (None,))[0] != number:
                    raise SystemExit(f"ROM_MIXED: {entry}: {number} is not the name of its variable")
                rom_mixed[("global", parts[1])] = number
            elif len(parts) == 2 and parts[0] in record_structs:
                # (the number a name of its own: ram.h writes it beside the field's in a union)
                if not number.isidentifier() or number in emitter.layouts.names[parts[0]].values():
                    raise SystemExit(f"ROM_MIXED: {entry}: {number} is no new name for struct {parts[0]}")
                rom_mixed[(parts[0], parts[1])] = number
            else:
                raise SystemExit(f"ROM_MIXED: {entry} is no ROM field of a structure with no families, nor a variable")
        emitter.rom_mixed = rom_mixed
        # (a variable's number that symbols.txt types as a pointer to the values of an array of the board's areas,
        # memory.array_kinds: a pointer of its own in struct HOST, beside the link's; the bytes hold the one set)
        emitter.mixed_links = {}
        emitter.mixed_link_addresses = {}    # (the same, by the variable's address)
        for (holder, name), number in sorted(rom_mixed.items()):
            address = next((f[1] for f in global_fields if f[0] == name), None) if holder == "global" else None
            target = known.targets.get(("global", address)) if address is not None else None
            linked = pointers.link_kind(target[0])[0] if target is not None and target[1] == 32 else None
            if linked in memory.array_kinds():
                emitter.mixed_links[("global", name)] = (number, linked)
                emitter.mixed_link_addresses[address] = (number, linked)
        # the bits a queue's record keeps beside its link (memory.ROM_FLAGS)
        emitter.rom_flags = {}
        for entry, (number, bits) in sorted(memory.ROM_FLAGS.items()):
            struct, _dot, member = entry.partition(".")
            if entry not in memory.ROM_FIELDS or struct not in memory.ROM_QUEUES:
                raise SystemExit(f"ROM_FLAGS: {entry} is no ROM field of a structure of ROM_QUEUES")
            if not number.isidentifier() or number in emitter.layouts.names[struct].values():
                raise SystemExit(f"ROM_FLAGS: {entry}: {number} is no new name for struct {struct}")
            if not bits or bits & 0xFFFFFF:
                raise SystemExit(f"ROM_FLAGS: {entry}: {bits:X} are no bits above a link's")
            emitter.rom_flags[(struct, member)] = (number, bits)
        queue_kinds.setup(emitter.layouts)    # (step 9, v9k: memory.QUEUE_FLAG_KINDS)
        if memory.ROM_QUEUES_PAST - memory.ROM_QUEUES:
            raise SystemExit(f"ROM_QUEUES_PAST: {', '.join(sorted(memory.ROM_QUEUES_PAST - memory.ROM_QUEUES))}: not in "
                             "ROM_QUEUES")
        for struct in sorted(memory.ROM_QUEUES):
            if sum(f[0] == struct for f in record_fields) != 1 or any(f[0] == struct and f[4] for f in record_fields):
                raise SystemExit(f"ROM_QUEUES: struct {struct} has not one ROM field, with nothing before its record")
        # the objects' fields whose place the code also writes some other way (memory.ROM_OVERWRITTEN)
        emitter.rom_overwritten = set()
        for entry in sorted(memory.ROM_OVERWRITTEN):
            parts = entry.split(".")
            if entry not in memory.ROM_FIELDS or len(parts) != 3 or parts[0] != "object":
                raise SystemExit(f"ROM_OVERWRITTEN: {entry} is no object's field of ROM_FIELDS")
            emitter.rom_overwritten.add((parts[1], parts[2]))
        # the objects' fields whose place holds a link to another kind at other times (memory.ROM_ALIASES)
        emitter.rom_aliases = {}
        for entry, (first, what, values) in sorted(memory.ROM_ALIASES.items()):
            parts, others = entry.split("."), first.split(".")
            found_field = next((f for f in rom_fields if ["object", f[0], f[1]] == others), None)
            if found_field is None or found_field[4] or (found_field[0], found_field[1]) in emitter.rom_overwritten:
                raise SystemExit(f"ROM_ALIASES: {first} is no object's field of ROM_FIELDS that holds a link to the start "
                                 "of a record (nor one of ROM_OVERWRITTEN)")
            family, member, offset = found_field[:3]
            name, kind = known.aliases.get(("object", family, offset), (None, None))
            if parts != ["object", family, name] or (family, member) in emitter.rom_aliases:
                raise SystemExit(f"ROM_ALIASES: {entry} is no other name of {first} (symbols.txt's alias line), or not "
                                 "the only one")
            if kind == pointers.link_kind(pointers.SCOPED_TARGETS[("object", family, offset)][0])[0]:
                raise SystemExit(f"ROM_ALIASES: {entry} and {first} are links to the same kind")
            if what == "handler":
                functions = set(emitter.code_addresses.values())
                missing = [f for f in values if "FUNCTION_" + f not in functions]
                values = ["FUNCTION_" + f for f in values]
            else:
                missing = [] if what in emitter.layouts.names["object"].values() else [what]
                values = [f"{number}u" for number in values]
            if missing or not values:
                raise SystemExit(f"ROM_ALIASES: {entry}: no member of struct object or no function says when: "
                                 + ", ".join(missing))
            emitter.rom_aliases[(family, member)] = (
                name, kind, " || ".join(f"object->{what} == {value}" for value in values))
        if memory.STATE_LINK_ARRAYS:
            link_arrays.setup(emitter, rom_fields, rom_families)
        if memory.STATE_PAIR_LINKS:    # (step 9, r9c)
            pair_links.setup(emitter, rom_fields, rom_families)
        if memory.STATE_OBJECT_SLOTS:
            object_host_slots.setup(emitter, rom_fields)
        if memory.ROW_PLACES:
            row_places.setup(emitter)
    else:
        rom_fields = []
        rom_families = []
        record_fields = []
        record_structs = []
        view_fields = []
        view_places = {}
        global_fields = []
        emitter.rom_fields = []
        emitter.record_fields = []
        emitter.global_fields = []
        emitter.rom_mixed = {}
        if memory.ROM_ALIASES or memory.ROM_OBJECT_LINKS:
            raise SystemExit("ROM_ALIASES, ROM_OBJECT_LINKS: the objects' links are the pointers of ROM_FIELDS")
        if memory.STATE_LINK_ARRAYS:
            raise SystemExit("STATE_LINK_ARRAYS: the arrays are kept by ROM_FIELDS' machinery, which has none here")
        if memory.WORD_RECORD_ARRAYS:    # (step 9, v9j)
            raise SystemExit("WORD_RECORD_ARRAYS: the arrays are kept by ROM_FIELDS' machinery, which has none here")
        if memory.STATE_OBJECT_SLOTS:
            raise SystemExit("STATE_OBJECT_SLOTS: the slots are kept by ROM_FIELDS' machinery, which has none here")
    if memory.ROM_SPARES and not rom_fields:
        raise SystemExit("ROM_SPARES: there are no objects with ROM fields")
    # the tables of links the loader makes arrays of pointers of: each one's kind, from its line of symbols.txt
    pointers.LINK_TABLES = {}
    pointers.LINK_TABLE_KINDS = {}
    emitter.link_tables = {}
    for name in sorted(memory.ROM_LINK_TABLES):
        if not memory.LOADED_TABLES:
            raise SystemExit("ROM_LINK_TABLES: the game's loader makes them (memory.LOADED_TABLES)")
        key = next((("global", address) for address, item in named.tables.items() if item.name == name
                    and item.bits == 32), None)
        key = key or next(((kind, 0) for other, kind in known.record_tables.values()
                           if other == name and kind in known.arrays), None)
        target = known.targets.get(key) if key is not None else None
        if target is None or target[1] != 32:
            raise SystemExit(f"ROM_LINK_TABLES: {name} is no table of 32-bit links")
        kind = pointers.link_kind(target[0])
        if kind[0] not in pointers.ROM_STRUCTS or kind[1] or len(kind) != 2:
            raise SystemExit(f"ROM_LINK_TABLES: {name}'s links lead to no record of the program ROM's")
        pointers.LINK_TABLES[name] = emitter.pointer_ctype(kind[0])
        emitter.link_tables[name] = kind[0]
    # (the elements kinds that only tables of links have: a pointer that walks one of those tables)
    emitter.link_elements = {
        kind: emitter.link_tables[name] for name, kind in known.record_tables.values() if name in emitter.link_tables
        and all(other in emitter.link_tables for other, its in known.record_tables.values() if its == kind)}
    emitter.link_elements.update(pointers.CLOSED_LISTS)
    # the tables of links into an array of the board's areas the loader makes arrays of pointers of
    emitter.board_link_tables = {}
    named_tables = {item.name: item for item in named.tables.values()}
    for name, member in sorted(memory.BOARD_LINK_TABLES.items()):
        item = named_tables.get(name)
        arrays = [(start, kind, count) for start, each, kind, count in memory.board_arrays() if each == member]
        if not memory.LOADED_TABLES or (item is None or item.bits != 16) and name not in board_link_walked(known) \
                or name in pointers.LINK_TABLES \
                or len(arrays) != 1 or memory.element_bytes(arrays[0][1]) != 2 or arrays[0][0] >> 16 \
                != (arrays[0][0] + 2 * arrays[0][2] - 1) >> 16:
            raise SystemExit(f"BOARD_LINK_TABLES: {name}: no table of 16-bit links the game loads into an array of "
                             f"halfwords of the board's areas in one page")
        pointers.LINK_TABLES[name] = emitter.pointer_ctype(arrays[0][1])
        emitter.board_link_tables[name] = member
    board_link_walks(emitter, known)
    state_link_tables(program, emitter, named, known)
    # the record kinds whose records the loader makes as native structs (memory.ROM_LINK_RECORDS): each one's
    # members from symbols.txt's fields, a link's with the kind it leads to
    pointers.LINK_RECORDS = {}
    pointers.LINK_STATE = set()
    pointers.LINK_VARIANTS = dict(variants.RECORDS)
    pointers.LINK_MIXED = {}
    emitter.link_records = {}
    emitter.link_mixed = {}
    for kind in sorted(memory.ROM_LINK_RECORDS):
        if not memory.LOADED_TABLES:
            raise SystemExit("ROM_LINK_RECORDS: the game's loader makes them (memory.LOADED_TABLES)")
        if kind in pointers.ELEMENTS:
            # a list of functions (elements NAME u32 code): the loader makes an array of the functions' numbers, as
            # far as the piece holds 32-bit values one after another; the C reads them as it read the words
            target = pointers.TARGETS.get((kind, 0))
            if kind not in pointers.ROM_STRUCTS or target is None or target[0] != "code" or target[1] != 32:
                raise SystemExit(f"ROM_LINK_RECORDS: {kind} is no record of the program ROM's")
            members = [(None, 0, "function", None, 1)]
            emitter.link_records[kind] = members
            pointers.LINK_RECORDS[kind] = members
            continue
        if kind not in pointers.ROM_STRUCTS or kind not in emitter.layouts.names:
            raise SystemExit(f"ROM_LINK_RECORDS: {kind} is no record of the program ROM's")
        inside = {}
        for start, (name, inner, count) in emitter.layouts.nested.get(kind, {}).items():
            if inner in memory.NESTED_LINK_RECORDS:
                inside[start] = nested_records.member(emitter.layouts, kind, name, start, inner, count)
                continue
            # (a structure of plain values inside it, whole: the same structure, its values one by one)
            values = [(f"{name}.{each}", start + offset, emitter.layouts.fields[inner][offset])
                      for offset, each in sorted(emitter.layouts.names.get(inner, {}).items())]
            if count != 1 or inner in memory.ROM_LINK_RECORDS or emitter.layouts.nested.get(inner) \
                    or any((inner, offset - start) in pointers.TARGETS or (inner, offset - start) in pointers.FIELD_ARRAYS
                           for _path, offset, _bits in values) \
                    or [offset for _path, offset, _bits in values] + [start + pointers.STRUCTS[inner]] \
                    != [start] + [offset + bits // 8 for _path, offset, bits in values]:
                raise SystemExit(f"ROM_LINK_RECORDS: {kind} holds more than plain values in {name}: not native yet")
            inside[start] = (name, start, "inside", (inner, values), None)
        # (the records that follow a record of it, a member of its own: fades palette_fade_entry[]; a kind that is the
        # records after another is native only with that one, whose member gives the view)
        following = pointers.RECORD_ARRAYS.get((kind, pointers.STRUCTS[kind]))
        if any(outer == kind and offset != pointers.STRUCTS[kind] for outer, offset in pointers.RECORD_ARRAYS):
            raise SystemExit(f"ROM_LINK_RECORDS: {kind} is followed by records before its end: not native yet")
        # (as symbols.txt declares them: RECORD_ARRAYS leaves out the ones that are no flexible member in C)
        if any(records == kind and outer not in memory.ROM_LINK_RECORDS
               for (outer, _offset), records in known.record_arrays.items()) \
                or any(inner == kind and not nested_records.held_natively(outer, kind)
                       for outer, found in pointers.MEMBERS.items() for _name, inner, _count in found.values()):
            raise SystemExit(f"ROM_LINK_RECORDS: {kind} is held inside, or after, another structure: not native yet")
        # (of records of several sizes the code reads only their members: variants.rewrite gives each its place)
        if kind in variants.RECORDS:
            laid = {member.place for member in variants.RECORDS[kind].fields()}
            others = sorted(set(emitter.layouts.names[kind]) - laid)
            if others:
                raise SystemExit(f"ROM_LINK_RECORDS: {kind}, records of several sizes, read {others[0]:X} bytes from its "
                                 "start where nothing follows the register")
        members = list(inside.values())
        for offset, name in sorted(emitter.layouts.names[kind].items()):
            bits = emitter.layouts.fields[kind][offset]
            signed = emitter.layouts.signed[kind][offset]
            count = emitter.layouts.array_count(kind, offset)
            target = pointers.TARGETS.get((kind, offset))
            if f"{kind}.{name}" in memory.DEVICE_FIELDS:
                # (a device's address: the loader puts its place there, ROM_MEMBER_DEVICE)
                if bits != 32 or count is not None or target is not None and target[0] != "io" \
                        or kind in variants.RECORDS:
                    raise SystemExit(f"DEVICE_FIELDS: {kind}.{name} is no single 32-bit value of a record of one size")
                members.append((name, offset, "device", None, None))
                continue
            state_byte = state_byte_member(emitter, kind, name, offset, bits, signed, count, target)
            if state_byte is not None:
                members.append(state_byte)
                continue
            board = board_link_member(emitter, kind, name, offset, bits, signed, count, target)
            if board is not None:
                members.append(board)
                continue
            values = closed_values_member(kind, name, offset, bits, count, offset == max(emitter.layouts.names[kind]))
            if values is not None:
                members.append(values)
                continue
            taken = memory.ROM_OBJECT_LINKS.get(f"{kind}.{name}")
            if taken is not None:
                # (the link an object takes from it, as its function's family keeps it: beside the number, or alone)
                if target is not None or count is not None or bits != 32:
                    raise SystemExit(f"ROM_OBJECT_LINKS: {kind}'s {name} is no 32-bit number")
                if taken != name:
                    if not taken.isidentifier() or taken in emitter.layouts.names[kind].values():
                        raise SystemExit(f"ROM_OBJECT_LINKS: {kind}.{name}: {taken} is no new name for struct {kind}")
                    members.append((name, offset, "value", (bits, signed), count))
                members.append((taken, offset, "object", name if taken != name else None, None))
                continue
            if (kind, offset) in known.selfs:
                # (how many bytes from its own place what it leads to is: the pointer alone)
                if kind in variants.RECORDS:
                    raise SystemExit(f"ROM_LINK_RECORDS: {kind}, records of several sizes, has a self line")
                members.append((known.selfs[(kind, offset)][0], offset, "self", known.selfs[(kind, offset)][1], None))
                continue
            if target is None:
                if count == 0:
                    raise SystemExit(f"ROM_LINK_RECORDS: {kind}'s {name} runs past the record and holds no links")
                members.append((name, offset, "value", (bits, signed), count))
                continue
            if bits != 32 or target[1] != 32:
                raise SystemExit(f"ROM_LINK_RECORDS: {kind}'s {name} is no 32-bit link")
            if target[0] == "code":
                # (a function member: the loader puts the function's number there, enum game_function)
                if count is not None:
                    raise SystemExit(f"ROM_LINK_RECORDS: {kind}'s {name} is no single function")
                members.append((name, offset, "function", None, count))
                continue
            if target[0] == "rom":
                # (a link to data of any kind, const void *: object_list_pair's data, of its handler's family's kind)
                members.append((name, offset, "link", None, count))
                continue
            pointed = pointers.link_kind(target[0])
            if pointed[0] in pointers.STRUCTS and pointed[0] not in pointers.ROM_STRUCTS \
                    and pointed[0] not in pointers.BOARD_STRUCTS and not pointed[1] and len(pointed) == 2:
                # (a link into the state: to the start of one of its structures, or into an array of its values; the
                # loader makes it with ram(), none where the value is no address of the work RAM)
                if count is not None or kind in variants.RECORDS or (kind, offset) in known.tops:
                    raise SystemExit(f"ROM_LINK_RECORDS: {kind}'s {name}, a link into the state, is no single link of "
                                     "a record of one size")
                members.append((name, offset, "link", pointed[0], count))
                pointers.LINK_STATE.add((kind, name))
                continue
            if pointed[0] not in pointers.ROM_STRUCTS or pointed[1] or len(pointed) != 2:
                raise SystemExit(f"ROM_LINK_RECORDS: {kind}'s {name} leads to no record of the program ROM's")
            if (kind, offset) in known.tops:
                # (a 24-bit link with a byte on top: two members)
                if count is not None or kind in variants.RECORDS:
                    raise SystemExit(f"ROM_LINK_RECORDS: {kind}'s {name} is no single link: {known.tops[(kind, offset)]} "
                                     "cannot be on top of it")
                members.append((name, offset, "word", pointed[0], None))
                members.append((known.tops[(kind, offset)], offset, "top", None, None))
                continue
            members.append((name, offset, "link", pointed[0], count))
        if following is not None:
            if following[1] not in pointers.ROM_STRUCTS:
                raise SystemExit(f"ROM_LINK_RECORDS: {kind}'s {following[0]} are no records of the program ROM's")
            members.append((following[0], pointers.STRUCTS[kind], "closed", pointers.CLOSED_LISTS[following[1]], 0)
                           if following[1] in pointers.CLOSED_LISTS else
                           (following[0], pointers.STRUCTS[kind], "records", following[1], 0))
        members.sort(key=lambda each: each[1])    # (two at one place stay as they are: a number, then its link)
        members = cell_records.split(kind, pointers.STRUCTS[kind], members)    # (two cells, step 9 t9e)
        if not any(what not in ("value", "inside", "top") for _n, _o, what, _d, _c in members):
            raise SystemExit(f"ROM_LINK_RECORDS: {kind} has no link member: nothing of it is a pointer")
        for name, offset, what, _detail, _count in members:
            # (the object's link goes by the function of its record: of its case, in a kind of several sizes)
            together = {m[1] for m in members} if kind not in variants.RECORDS else next(
                ({each.place for each in own} for own in variants.RECORDS[kind].members.values()
                 if any(each.place == offset for each in own)), set())
            if what == "object" and sum(m[2] == "function" and m[1] in together for m in members) != 1:
                raise SystemExit(f"ROM_OBJECT_LINKS: {kind}'s {name} is not beside its record's one function")
        if kind in memory.CLOSED_RECORD_NEXTS:
            members = closed_next_member(kind, members)
        if memory.TEXT_CELL_CALLS:
            members = text_cells.split_members(kind, members)    # (attribute bytes as two members, step 9 t9b)
        emitter.link_records[kind] = members
        pointers.LINK_RECORDS[kind] = members
    board_link_members_taken(emitter)
    nested_records.check_taken(pointers.LINK_RECORDS)
    native_halves.check(emitter.layouts)    # (step 9, v9k: memory.NATIVE_HALF_READS)
    if memory.WORD_RECORD_ARRAYS and rom_families:    # (step 9, v9j: once the native records are known)
        word_arrays.setup(emitter, rom_families)
    if memory.HOST_RECORD_LISTS:    # (step 9, v9k)
        host_records.setup(emitter, rom_families)
    emitter.device_fields, emitter.device_tables = {}, set()
    if memory.DEVICE_FIELDS and not (memory.DEVICE_PLACES and memory.DEVICES):
        raise SystemExit("DEVICE_FIELDS: the C keeps a device's place only with DEVICE_PLACES and DEVICES")
    tables_by_name = {item.name: item for item in emitter.memory.tables.values()}
    for entry in sorted(memory.DEVICE_FIELDS):
        # (what holds a device's place: a table's values, a native record's member, a field of the state's)
        parts = entry.split(".")
        if len(parts) == 1:
            item = tables_by_name.get(entry)
            if not memory.LOADED_TABLES or item is None or item.bits != 32 or entry in pointers.LINK_TABLES:
                raise SystemExit(f"DEVICE_FIELDS: {entry} is no table of 32-bit values the game loads")
            emitter.device_tables.add(entry)
            continue
        if len(parts) == 2 and parts[0] in memory.ROM_LINK_RECORDS:
            found = next((m for m in emitter.link_records.get(parts[0], ()) if m[0] == parts[1] and m[2] == "device"), None)
            if found is None:
                raise SystemExit(f"DEVICE_FIELDS: {entry} is no single 32-bit value of a record of one size")
            emitter.device_fields[(parts[0], found[1])] = entry
            continue
        if not memory.HOST or not memory.CODE_FIELDS:
            raise SystemExit(f"DEVICE_FIELDS: {entry}: the projection that puts the addresses back is HOST's, and an "
                             "object's family is its handler's (memory.HOST, memory.CODE_FIELDS)")
        if len(parts) == 3 and parts[0] == "object":
            family, member = parts[1:]
            scoped = emitter.layouts.scoped.get("object", {}).get(family, {})
            offset = next((place for place, (name, _bits, _signed) in scoped.items() if name == member), None)
            if offset is None or offset % 4 or scoped[offset][1] != 32:
                raise SystemExit(f"DEVICE_FIELDS: {entry} is no 32-bit field of object family {family}")
            target = pointers.SCOPED_TARGETS.get(("object", family, offset))
            if target is not None and target[0] != "io" or entry in memory.ROM_FIELDS | memory.RAM_FIELDS:
                raise SystemExit(f"DEVICE_FIELDS: {entry} holds a link already")
            emitter.device_fields[(f"object.{family}", offset)] = entry
            continue
        struct = parts[0]
        if len(parts) != 2 or struct == "object" or struct not in emitter.layouts.names \
                or struct in pointers.ROM_STRUCTS or struct in pointers.BOARD_STRUCTS:
            raise SystemExit(f"DEVICE_FIELDS: {entry} is no struct.member of the state's, object.family.member, "
                             "member of a kind of ROM_LINK_RECORDS, nor a table")
        offset = next((place for place, name in emitter.layouts.names[struct].items() if name == parts[1]), None)
        if offset is None or offset % 4 or emitter.layouts.fields[struct][offset] != 32 \
                or emitter.layouts.array_count(struct, offset) is not None:
            raise SystemExit(f"DEVICE_FIELDS: {entry} is no single 32-bit field of struct {struct}")
        target = pointers.TARGETS.get((struct, offset))
        if target is not None and target[0] != "io" or entry in memory.ROM_FIELDS | memory.RAM_FIELDS | memory.CODE_FIELDS:
            raise SystemExit(f"DEVICE_FIELDS: {entry} holds a link already")
        emitter.device_fields[(struct, offset)] = entry
    device_arrays.register(emitter)    # (an array's elements: memory.DEVICE_FIELD_ARRAYS, step 9 v9i)
    if any(key[0].startswith("object.") for key in emitter.device_fields) and not memory.ROM_FIELDS:
        raise SystemExit("DEVICE_FIELDS: an object's fields go by its family, which ROM_FIELDS' projection gives")
    for entry, number in sorted(memory.ROM_LINK_MIXED.items()):
        kind, _dot, member = entry.partition(".")
        found = next((m for m in emitter.link_records.get(kind, ()) if m[0] == member), None)
        if found is None or found[2] != "link" or found[4] not in (None, 0) or kind in variants.RECORDS:
            raise SystemExit(f"ROM_LINK_MIXED: {entry} is no array of links past a record of ROM_LINK_RECORDS, nor a "
                             "link in one")
        if not number.isidentifier() or number in emitter.layouts.names[kind].values():
            raise SystemExit(f"ROM_LINK_MIXED: {entry}: {number} is no new name for struct {kind}")
        emitter.link_mixed[(kind, member)] = number
        pointers.LINK_MIXED[(kind, member)] = number
    for entry in sorted(memory.ROM_OBJECT_LINKS):
        kind, _dot, member = entry.partition(".")
        if not any(m[2] == "object" and (m[3] or m[0]) == member for m in emitter.link_records.get(kind, ())):
            raise SystemExit(f"ROM_OBJECT_LINKS: {entry} is no member of a kind of ROM_LINK_RECORDS")
    for name, kind in emitter.link_tables.items():
        pointers.LINK_TABLE_KINDS[name] = kind if kind in emitter.link_records else None
    if memory.CODE_TABLES:
        # (a table of code holds functions' numbers: nothing of it is ROM data the assets supply)
        if not memory.CODE_FIELDS:
            raise SystemExit("CODE_TABLES: a table of code holds functions' numbers (memory.CODE_FIELDS)")
        named.code_tables = rom_code_tables(program, named, emitter.code_addresses)
        emitter.code_table_names = frozenset(name for name, _ in named.code_tables.values())
    if memory.CODE_LIST_ELEMENTS is not None:
        if not memory.CODE_TABLES:
            raise SystemExit("CODE_LIST_ELEMENTS: a list of code holds functions' numbers (memory.CODE_TABLES)")
        # (every function of the code table: code_addresses leaves out the ones below 0x1000)
        emitter.code_lists = rom_code_lists(program, {address: "FUNCTION_" + names[address] for address in table
                                                      if address in names})
    emitter.flow = flow
    emitter.result_bits = dict(cleanup.RESULT_BITS)
    emitter.split_webs = split_webs
    emitter.trampolines = trampolines(built)
    emitter.data_labels = {address: name for address, name in data_names.items()
                           if address not in named.tables and address not in known.record_tables}
    emitter.code_labels = {address: symbol.name for address, symbol in program.symbols.items() if symbol.kind == "code"}
    emitter.comments = dict(known.comments)
    emitter.constants = dict(known.constants)
    emitter.windows = dict(known.windows)
    emitter.replaced = replaced_functions([(ROOT / "runtime" / "replaced.txt", "BOARD_ORIGINAL")])
    entries_by_name = {name: entry for entry, name in names.items()}
    unknown = sorted(function for function, _ in known.params if function not in entries_by_name)
    if unknown:
        print(f"symbols.txt names parameters of {len(unknown)} functions that are not in the program: "
              + ", ".join(unknown[:5]))
    emitter.param_names = {(entries_by_name[function], register): name
                           for (function, register), name in known.params.items() if function in entries_by_name}
    emitter.result_names = {(entries_by_name[function], register): name
                            for (function, register), name in known.results.items() if function in entries_by_name}
    load_handbacks(emitter, known, entries_by_name)
    # a local is found by the instruction that writes it, wherever that code now is; what a register holds
    # when a function starts, by the function
    emitter.local_sites = {(spot, value): name for (function, spot, value), name in known.locals.items()
                           if spot != "entry"}
    emitter.local_names = {(entries_by_name[function], spot, value): name
                           for (function, spot, value), name in known.locals.items()
                           if spot == "entry" and function in entries_by_name}
    unknown = sorted({function for function, spot, _ in known.locals if function not in entries_by_name})
    if unknown:
        print(f"symbols.txt names locals of {len(unknown)} functions that are not in the program (the "
              "instructions still find them): " + ", ".join(unknown[:5]))

    if memory.TEXT_CELL_WORDS:    # (step 9, t9h)
        cell_words.check_options(set(entries_by_name))
        cell_words.check_unused(call_graph(built, flow)[0], entries_by_name, set(code_table(program, flow)))
    # (the board's tests, memory.BOARD_TESTS: the runtime's own, with none of the functions only they call)
    tests = {entries_by_name[name]: [entries_by_name[other] for other in others] for name, others in memory.BOARD_TESTS.items()}
    if tests:
        callers, _ = call_graph(built, flow)
        own = set(tests) | {entry for others in tests.values() for entry in others}
        for entry in sorted(own - set(tests)):
            if not callers[entry] or callers[entry] - own:
                raise SystemExit(f"BOARD_TESTS: {names[entry]} is not only the board's tests'")
        for entry in own:
            del built[entry]
    texts = {}
    problems = []
    # every function's variables first: a call casts what it passes to the width of the callee's parameter
    # a function that hands results back through pointers is written both ways: with its small exits written
    # where they are jumped to (each copy can leave out the results that come back unchanged), and with all its
    # ways back going on to one end (join_exits), where it writes them once; the C keeps the second when it
    # writes them back again before fewer returns, with no more control variables
    # a state machine whose cases jump into another case right after storing its number is written both
    # ways too: with the jumps (the case's code copied where it is small) and with the switch running again
    # (redispatch_states); the C keeps the second when it is shorter, with no more control variables
    joined = {}
    redispatched = {}
    read = lambda address, bits: rom_value(program, address, bits)    # noqa: E731
    for entry, function in built.items():
        notes = (live_after[entry], fields[entry])
        if structure.redispatch_states(function, notes, read, apply=False):
            way = twin(function, notes)
            structure.redispatch_states(way, notes, read)
            if emitter.by_pointer(entry):
                structure.split_small_exits(way, notes)
            structure.split_loop_entries(way, notes)
            redispatched[entry] = way
        if emitter.by_pointer(entry):
            joined[entry] = []
            for tail_calls, meet in ((False, False), (True, False), (False, True), (True, True)):
                way = twin(function, notes)
                structure.join_exits(way, notes, tail_calls)
                way.meet_at_exit = meet    # (the short ways to the one way back meet the others there)
                structure.split_loop_entries(way, notes)
                joined[entry].append(way)
            structure.split_small_exits(function, notes)
        structure.split_loop_entries(function, notes)
    stage("the emitter's setup")
    writers = {entry: emit.FunctionWriter(emitter, function, live_after[entry], fields[entry], live_at_start[entry])
               for entry, function in built.items()}
    stage("writers")
    if memory.CONTEXT_CONSTANTS:
        # a context register's reads where, as the C has it, it holds one number of the board's: that number
        # (context_constants.py); the functions it changes are written from their folded code, so that what the
        # writer works out (its pointers, the places it keeps) starts from the number
        for entry in context_constants.fold(emitter, writers, set(code_table(program, flow)) | set(signatures.OPEN)
                                            | set(program.second_entries) | {RESET_ADDRESS}):
            if entry in joined or entry in redispatched:
                raise SystemExit(f"CONTEXT_CONSTANTS: {built[entry].name} has other ways, which are not folded")
            writers[entry] = emit.FunctionWriter(emitter, built[entry], live_after[entry], fields[entry],
                                                 live_at_start[entry])
    if memory.STATE is not None:
        state_signatures(emitter, writers, hints)
        held_rule.check_link_params()    # (the game's: the sound program has no structure of these)
    # (memory.STATE_ELEMENT_PARAMS: the game's program's kinds, not the sound program's)
    for kind in sorted(memory.STATE_ELEMENT_PARAMS):
        # (values of the state's RAM: an "elements" kind of neither the program ROM nor the board)
        if kind not in pointers.ELEMENTS or kind in pointers.ROM_STRUCTS or kind in pointers.BOARD_STRUCTS:
            raise SystemExit(f"STATE_ELEMENT_PARAMS: {kind} is no kind of values of the state's RAM")
        if not any(kind in kinds.values() for kinds in emitter.param_structs.values()):
            raise SystemExit(f"STATE_ELEMENT_PARAMS: no parameter points at values of {kind}")
    if memory.DEVICE_PLACES:
        # the places of the board's devices the C keeps, the parameters and results among them (device_places.py): a
        # function some caller of which the C does not have takes and hands back addresses
        device_places.choose_all(emitter, writers, set(code_table(program, flow)) | set(signatures.OPEN)
                                 | set(program.second_entries) | {RESET_ADDRESS})
    emitter.check_any_parameters()
    emitter.check_wide_parameters()
    stage("the writers' setup")
    for entry, writer in writers.items():
        try:
            texts[entry] = writer.write()
        except emit.EmitError as problem:
            problems.append((entry, str(problem)))
    stage("writes")
    # a result some call gives the same variable as another one keeps a copy of its own: written again
    emitter.shared_results = emit.shared_results(texts.values())
    for entry in texts:
        if emitter.shared_results.get(emitter.names.get(entry)):
            texts[entry] = writers[entry].write()
    # (the second way, once the shared results are known; then those of the C kept)
    for entry in joined:
        for way in joined[entry] if entry in texts else ():
            other = emit.FunctionWriter(emitter, way, live_after[entry], fields[entry], live_at_start[entry])
            try:
                text = other_way(other)
            except (emit.EmitError, GotoError, OtherWayRefused):
                continue    # (a way of writing it the structure cannot take: the other one stays)
            if fewer_write_backs(text, texts[entry]):
                writers[entry], texts[entry] = other, text
    for entry, way in redispatched.items():
        if entry not in texts:
            continue
        other = emit.FunctionWriter(emitter, way, live_after[entry], fields[entry], live_at_start[entry])
        try:
            text = other_way(other)
        except (emit.EmitError, GotoError, OtherWayRefused):
            continue
        _, controls, lines = write_backs(text)
        _, usual_controls, usual_lines = write_backs(texts[entry])
        shared = {emitter.context_name(index) for index in signatures.CONTEXT}    # (globals of the C)
        if set(re.findall(r"\br\d+\b", text)) - set(re.findall(r"\br\d+\b", texts[entry])) - shared:
            continue    # (a register the copy's notes do not find a variable for: not the same C)
        if controls < usual_controls or controls == usual_controls and lines < usual_lines:
            writers[entry], texts[entry] = other, text
    stage("other ways")
    split = fewer_controls(
        texts, writers,
        lambda entry, way: emit.FunctionWriter(emitter, way, live_after[entry], fields[entry], live_at_start[entry]),
        lambda entry: (live_after[entry], fields[entry]), read)
    stage("fewer controls")
    if os.environ.get("SONIC_HOLD"):    # (what follows, again after each fault, without the stages before it: held)
        return hold_rest(dict(locals()), Path(os.environ["SONIC_HOLD"]))
    emitter.shared_results = emit.shared_results(texts.values())
    for entry in set(joined) | set(redispatched) | split:
        if entry in texts and emitter.shared_results.get(emitter.names.get(entry)):
            texts[entry] = writers[entry].write()
    if memory.STATE_RING_WALKS:
        # (a parameter taken as a record inside its ring: every call of the function passes one so proved)
        passed = {}
        for entry in texts:
            for key, proved in writers[entry].ring_walk_calls().items():
                passed.setdefault(key, []).extend(proved)
        for entry, index in sorted(emitter.ring_walk_entries):
            failed = [caller for caller, proved in passed.get((entry, index), ()) if not proved]
            if failed or not passed.get((entry, index)):
                raise SystemExit(f"STATE_RING_WALKS: {emitter.names.get(entry, hex(entry))}: R{index} is taken as a "
                                 f"record inside its ring, which {failed[0] if failed else 'no call'} does not pass")
        if not emitter.ring_walks_used:
            raise SystemExit("STATE_RING_WALKS: no record of a ring is proved inside it by a walk of it")
    if memory.STATE_LOW_MIXED and not emitter.low_mixed_used:
        raise SystemExit("STATE_LOW_MIXED: no field of STATE_LOW_LINKS is in ROM_MIXED")
    if memory.NESTED_ROM_VIEWS and not emitter.nested_views_used:
        raise SystemExit("NESTED_ROM_VIEWS: no place of a view of ROM_VIEWS is an array of its records nested in an object "
                         "family's fields")
    if memory.STATE_VIEW_LINKS and not emitter.view_links_used:
        raise SystemExit("STATE_VIEW_LINKS: no field of a view of ROM_VIEWS is a link into the state")
    if memory.STATE_NESTED_ELEMENTS and not emitter.nested_elements_used:
        raise SystemExit("STATE_NESTED_ELEMENTS: no pointer to values of an array is a field of a nested structure's")
    object_board_guards(emitter)
    if memory.STATE_LINKED_FIELD_INDEXES and not emitter.linked_indexes_used:
        raise SystemExit("STATE_LINKED_FIELD_INDEXES: no element of an array of an object's family is reached through a "
                         "link a field of the state holds")
    if memory.STATE_UNREAD_TEMPS and not emitter.unread_temps_used:
        raise SystemExit("STATE_UNREAD_TEMPS: no temporary's assignment is the only line that names it")
    if memory.STATE_POINTER_COMPARES and not emitter.pointer_compares_used:
        raise SystemExit("STATE_POINTER_COMPARES: no two pointers to records of one structure are compared")
    if memory.STATE_RECORD_NUMBERS and not emitter.record_numbers_used:
        raise SystemExit("STATE_RECORD_NUMBERS: no record's address masked in a page its array starts at")
    if memory.STATE_RECORD_NUMBERS:
        # (a record's number masked by a parameter: every call passes a constant 2^n - 1 below the array's alignment)
        passed = {}
        for entry in texts:
            for key, values in writers[entry].record_number_calls().items():
                passed.setdefault(key, []).extend(values)
        for (entry, index), alignment in sorted(emitter.record_number_masks.items()):
            failed = [caller for caller, value in passed.get((entry, index), ())
                      if value is None or value & (value + 1) or value >= alignment]
            if failed or not passed.get((entry, index)):
                raise SystemExit(f"STATE_RECORD_NUMBERS: {emitter.names.get(entry, hex(entry))}: R{index} masks a "
                                 f"record's number, which {failed[0] if failed else 'no call'} does not pass as a "
                                 f"constant 2^n - 1 below 0x{alignment:X}")
    if memory.STATE_RING_EVIDENCE_PLACES and not emitter.ring_evidence_places:
        raise SystemExit("STATE_RING_EVIDENCE_PLACES: no pointer to a ring's first record is moved by an offset the "
                         "function stores on the profile's evidence")
    for name in sorted(set(memory.STATE_RING_SHIFTS) - emitter.ring_shifts_used):
        raise SystemExit(f"STATE_RING_SHIFTS: {name}: no pointer to a ring's record moved by whole records and "
                         "brought back by the ring's own bits")
    for option, used in (("ROM_OWN_POINTERS", emitter.own_pointers_used), ("ROM_TEMPS", emitter.temps_used)):
        for function, kind in sorted(getattr(memory, option) - used):
            raise SystemExit(f"{option}: {function} has no such pointer to {kind}")
    link_temps.check_used()
    if memory.STATE_BELOW and not emitter.below_used:
        raise SystemExit("STATE_BELOW: no place below a structure of the state's is reached from a pointer the C keeps")
    if memory.STATE_ENTRY_OFFSETS and not emitter.param_offsets:
        raise SystemExit("STATE_ENTRY_OFFSETS: no parameter comes in past the start of its record")
    if memory.SCRATCH_LOW_PARTS and not emitter.low_parts_used:
        raise SystemExit("SCRATCH_LOW_PARTS: no partial write of a scratch context register is a local of its own")
    if memory.SCRATCH_HANDED and not emitter.scratch_handed_used:
        raise SystemExit("SCRATCH_HANDED: no web of a scratch context register is a local for a call that takes or "
                         "hands it back in C")
    if memory.STATE_WALK_RECORDS and not emitter.walk_records_used:
        raise SystemExit("STATE_WALK_RECORDS: no field is read behind a pointer that walks its records")
    if memory.STATE_WALK_HANDBACKS and not any(name in writers[entry].walks
                                               for entry, name in emitter.walk_handbacks_used if entry in writers):
        raise SystemExit("STATE_WALK_HANDBACKS: no call sets a pointer that walks its records")
    if memory.STATE_FIELD_INDEXES and not emitter.field_indexes_used:
        raise SystemExit("STATE_FIELD_INDEXES: no element of an array of a structure of the state's is written by "
                         "its name and index")
    if memory.BOARD_ARRAY_COUNTS and not emitter.array_counts_used:
        raise SystemExit("BOARD_ARRAY_COUNTS: no value of an array of the board's areas is written by its name and a "
                         "number of values the code works out")
    passed = {kind for _entry, _name, kind in emitter.passed_elements_used}
    if memory.STATE_PASSED_ELEMENTS and not passed & memory.STATE_ELEMENT_PARAMS:
        raise SystemExit("STATE_PASSED_ELEMENTS: no variable only handed to calls points at such a value")
    if memory.ROM_PASSED_RECORDS and not emitter.passed_records_used:
        raise SystemExit("ROM_PASSED_RECORDS: no variable that only goes on points at a record a table of links leads to")
    held_rule.check_results()    # (memory.STATE_RESULT_LOCALS)
    for kind in sorted(memory.STATE_PASSED_RECORDS - passed):
        raise SystemExit(f"STATE_PASSED_RECORDS: no variable only handed to calls points at a {kind}")
    unwalked = sorted(set(memory.STATE_RECORD_WALKS) - emitter.record_walks_used)
    if unwalked:
        raise SystemExit(f"STATE_RECORD_WALKS: {unwalked[0]} moves no pointer on by a record in its page")
    if memory.STATE_ARRAY_COUNTS and not emitter.state_array_counts_used:
        raise SystemExit("STATE_ARRAY_COUNTS: no value of an array of the state's is written by its name and a number "
                         "of values the code works out")
    if memory.BOARD_ARRAY_HELD_COUNTS and not emitter.held_counts_used:
        raise SystemExit("BOARD_ARRAY_HELD_COUNTS: no value of an array of the board's areas is written by its name and "
                         "a number of values the code keeps in a register")
    for index, (union, _member, kinds) in sorted(memory.CONTEXT_VIEWS.items()):
        if index not in signatures.CONTEXT or emitter.pointer_struct(index) is None or any(
                kind not in pointers.STRUCTS and kind not in pointers.ELEMENTS for kind, _view in kinds):
            raise SystemExit(f"CONTEXT_VIEWS: R{index}: not a register the C keeps a pointer in, or a view of no "
                             "kind symbols.txt describes")
        unused = [view for _kind, view in kinds if (index, view) not in emitter.context_views_used]
        if unused:
            raise SystemExit(f"CONTEXT_VIEWS: R{index}: no value is written through {union}.{unused[0]}")
    if memory.CONTEXT_VIEW_READS and not emitter.context_view_reads_used:
        raise SystemExit("CONTEXT_VIEW_READS: no read of a register of CONTEXT_VIEWS goes through one of its views")
    if memory.STATE_RING_OFFSETS and not emitter.ring_offset_places:
        raise SystemExit("STATE_RING_OFFSETS: no record of a ring is reached by a byte offset of it")
    for name, (_member, functions) in sorted(memory.STATE_RING_OFFSETS.items()):
        if name not in emitter.ring_offset_stores and not any(field == name for field, _function
                                                              in emitter.ring_offset_evidence):
            raise SystemExit(f"STATE_RING_OFFSETS: {name}: the code makes no store of it")
        for function in sorted(set(functions) - {found for field, found in emitter.ring_offset_evidence
                                                 if field == name}):
            raise SystemExit(f"STATE_RING_OFFSETS: {name}: {function} makes no store of it the code does not prove")
    if memory.STATE_RING_RECORDS and not emitter.ring_records_used:
        raise SystemExit("STATE_RING_RECORDS: no record of a ring of the state's is reached by its index")
    state_bytes_taken(emitter)
    task_places.check_state_pages(known)    # (memory.STATE_BYTE_PAGES, step 9 r9d: after STATE_BYTE_MEMBERS' own checks)
    emitter.wide_parameters_taken()
    if set(memory.BOARD_LINK_TABLES) - emitter.board_links_used:
        raise SystemExit("BOARD_LINK_TABLES: no pointer of "
                         f"{', '.join(sorted(set(memory.BOARD_LINK_TABLES) - emitter.board_links_used))} is read")
    for name in sorted(memory.STATE_LINK_TABLES):
        if not any(re.search(rf"\b{name}\[", text) for text in texts.values()):
            raise SystemExit(f"STATE_LINK_TABLES: no pointer of {name} is read")
    for name in sorted(set(memory.BOARD_LINK_TABLES) - board_link_walked(known)):
        # (the C reads their pointers one by one: a table's or a pointer's place taken, to walk it or to read it by
        # another way, would read the loader's pointers as the links)
        if any(re.search(rf"&{name}\b|\b{name}\b(?!\[)" if named_tables[name].indexed else rf"&{name}\b", text)
               for text in texts.values()):
            raise SystemExit(f"BOARD_LINK_TABLES: {name}: its place is taken, not its pointers read one by one")
    if memory.TYPED_ZERO_SLICES and not getattr(emitter, "zero_slices_used", None):
        raise SystemExit("TYPED_ZERO_SLICES: no fill with 0 of values of an array the C names, or of a record it "
                         "syncs after, is written as a memset")
    if memory.TYPED_ARRAY_COPIES and not getattr(emitter, "array_copies_used", None):
        raise SystemExit("TYPED_ARRAY_COPIES: no copy of the program's data into values of an array of an object's "
                         "family is written as a memcpy")
    if memory.STRING_END_POINTERS and not getattr(emitter, "string_ends_used", None):
        raise SystemExit("STRING_END_POINTERS: no move of bytes along an array of bytes of the state's is written "
                         "through the pointer the C keeps")
    if memory.DEVICE_PAGE_PLACES and not getattr(emitter, "device_page_places_used", None):
        raise SystemExit("DEVICE_PAGE_PLACES: no place of a device with its low byte replaced is in one page of one "
                         "device")
    native_halves.check_used()    # (step 9, v9k)
    field_values.check_printed()    # (step 9, r9g)
    if memory.DEVICE_LINKED_PLACES and not getattr(emitter, "device_linked_places_used", None):    # (step 9, v9j)
        raise SystemExit("DEVICE_LINKED_PLACES: no place of a device has its low halfword replaced")
    if memory.KEPT_POINTER_COPIES and not getattr(emitter, "pointer_copies_used", None):
        raise SystemExit("KEPT_POINTER_COPIES: no copy of halfwords into values of an array of the board's areas through "
                         "a pointer the C keeps is written as the loop of its values")
    if memory.STATE_ARRAY_SLICES and not getattr(emitter, "state_slices_used", None):
        raise SystemExit("STATE_ARRAY_SLICES: no values of an array of the state's at a constant address are written "
                         "through the array's name")
    if memory.MEMBER_CLEARS and not getattr(emitter, "member_clears_used", None):
        raise SystemExit("MEMBER_CLEARS: no fill with 0 over members of a structure of the state's is written as its "
                         "members")
    if memory.HOST_CLEARS and not getattr(emitter, "host_clears_used", None):
        raise SystemExit("HOST_CLEARS: no fill with 0 over variables the host keeps is written as the assignments of "
                         "its variables")
    if memory.COPIES_INTO_DEVICES and not emitter.device_copies_used:
        raise SystemExit("COPIES_INTO_DEVICES: no copy of an array the C names into a device's places is written as "
                         "copy_values_at")
    if memory.TYPED_TABLE_COPIES and not emitter.table_copies_used:
        raise SystemExit("TYPED_TABLE_COPIES: no copy of the program's data into values of an array the C names is "
                         "written as a memcpy")
    if memory.BOARD_ARRAY_PARTS and not emitter.array_parts_used:
        raise SystemExit("BOARD_ARRAY_PARTS: no access of another width than its values' to an array of halfwords "
                         "of the board's areas is written as its values")
    state_tables.check_used(emitter)
    if memory.STATE_BLOCK_NUMBERS:
        block_numbers.check_used()
    made_places.check_used()
    made_places.check_number_places()
    made_places.check_linked_copies()
    rom_copies.check_record_copies()
    made_places.check_linked_families()
    if memory.STATE_OBJECT_SETTERS and not emitter.ram_fields:
        raise SystemExit("STATE_OBJECT_SETTERS: host_set_MEMBER writes the address as the projection writes a state "
                         "link's (ram_link_address), which only RAM_FIELDS' links have")
    for other in sorted({other for others in memory.ROM_STRUCT_KIN.values() for other in others}
                        - emitter.struct_kin_used):
        raise SystemExit(f"ROM_STRUCT_KIN: no variable that points at a {other} is handed to a parameter that takes "
                         "the record it is kin of")
    for member in sorted(memory.STATE_OBJECT_SETTERS):
        # (memory.STATE_OBJECT_SETTERS: each member a link into the state goes into, through its host_set_MEMBER)
        if member in emitter.host_setters:
            raise SystemExit(f"STATE_OBJECT_SETTERS: {member} takes links of the program's data too "
                             "(ROM_LINK_RECORDS' host_set_{member})")
        if member not in emitter.state_setters:
            raise SystemExit(f"STATE_OBJECT_SETTERS: {member}: no link into the state is stored into it, with the "
                             "sync of a family's slot after it")
    if pointers.PLACE_MOVES_USED:
        emitter.step7_used.add("BOARD_PLACE_MOVES")
    for option, what in (("BOARD_POINTER_COMPARES", "no two pointers into an array of the board's areas are compared"),
                         ("BOARD_PASSED_HANDBACKS", "no handback line of a pointer into an array of the board's areas "
                                                    "is left as it came in on a way back"),
                         ("BOARD_PLACE_MOVES", "no pointer into an array of the board's areas is moved by a constant"),
                         ("TABLE_CALL_HANDBACKS", "no call through a table of functions hands back a pointer into an "
                                                  "array of the board's areas"),
                         ("STATE_LINK_STEPS", "no pointer to a record of the state is moved in its page by records"),
                         ("BOARD_STEP_NUMBERS", "no pointer into an array of the board's areas is shifted into the "
                                                "step it is in"),
                         ("POINTER_SELF_MOVES", "no pointer is moved from itself")):
        if getattr(memory, option) and option not in emitter.step7_used:
            raise SystemExit(f"{option}: {what}")
    for member in sorted(memory.BOARD_RECORD_ARRAYS - memory.record_arrays_used):
        raise SystemExit(f"BOARD_RECORD_ARRAYS: the C writes none of {member}'s records")
    for struct, distances in sorted(memory.BOARD_RECORD_DISTANCES.items()):
        for distance, name in sorted(distances.items()):
            if (struct, distance) not in memory.record_distances_used:
                raise SystemExit(f"BOARD_RECORD_DISTANCES: no {struct} is written {name} records on")
    device_calls.check_used()    # (memory.DEVICE_CALLS, step 9 v9b)
    device_reads.check_used()    # (memory.DEVICE_READ_CALLS, step 9 v9h)
    device_offsets.check_used()    # (memory.DEVICE_OFFSET_PLACES, step 9 v9h)
    device_scopes.check_used()    # (memory.DEVICE_SCOPES, DEVICE_PARAMETERS, step 9 v9h)
    slot_elements.check_used()    # (memory.SLOT_ELEMENT_POINTERS, step 9 v9h)
    device_arrays.check_used()    # (memory.DEVICE_FIELD_ARRAYS, step 9 v9i)
    device_moves.check_used()    # (memory.DEVICE_MOVES, step 9 v9i)
    draw_copies.check_used()    # (memory.DRAW_RECORD_COPIES, step 9 v9i)
    record_links.check_used()    # (memory.RECORD_LINKS, step 9 v9b)
    block_calls.check_used()    # (memory.BLOCK_CALLS, step 9 v9c)
    draw_calls.check_used()    # (memory.DRAW_CALLS, step 9 v9d)
    board_jumps.check_used()    # (memory.BOARD_JUMP_MEMBERS, step 9 v9f)
    text_cells.check_used()    # (memory.TEXT_CELL_CALLS, step 9 t9)
    field_counts.check_used()    # (memory.BOARD_ARRAY_FIELD_COUNTS, step 9 t9b)
    handback_returns.check_used(emitter.names)    # (memory.HANDBACK_RETURNS, step 9 t9c)
    cell_params.check_used()    # (memory.CELL_PARAMETERS, step 9 t9d)
    cell_records.check_used()    # (memory.CELL_RECORDS, step 9 t9e)
    cell_reads.check_used()    # (memory.CELL_WORD_READS, step 9 t9h)
    cell_words.check_used()    # (memory.TEXT_CELL_WORDS, step 9 t9h)
    cell_fills.check_used()    # (memory.CONSTANT_CELL_FILLS, step 9 t9h)
    cell_storage.check_used()    # (memory.TEXT_CELL_STORAGE, step 9 t9h)
    if memory.BOARD_RECORD_ADDRESSES and not memory.record_addresses_used:
        raise SystemExit("BOARD_RECORD_ADDRESSES: no member of BOARD_LINK_MEMBERS holds the address of a record of an "
                         "array of the board's areas")
    for name in sorted(memory.BOARD_SCALED_MOVES - emitter.scaled_moves_used):
        raise SystemExit(f"BOARD_SCALED_MOVES: {name} moves no pointer into the board back by a variable's quotient")
    for struct, offset, _count in sorted(set(pointers.RINGS.values()) - emitter.rings_used):
        raise SystemExit(f"STATE_RINGS: no pointer into {struct}'s member at {offset:X} is masked as a ring's")
    for function, kind in sorted(pointers.SLOTS - emitter.slots_used):
        option = "ROM_SLOTS" if (function, kind) in memory.ROM_SLOTS else "STATE_SLOTS"
        raise SystemExit(f"{option}: {function} keeps no pointer to {kind} on its stack")
    for function, kind in sorted(set(pointers.BYTE_COUNTS) - emitter.byte_counts_used):
        option = "ROM_BYTE_COUNTS" if (function, kind) in memory.ROM_BYTE_COUNTS else "STATE_BYTE_COUNTS"
        raise SystemExit(f"{option}: {function} moves no pointer to {kind} by such a count")
    for function, name in sorted(memory.ROM_LINK_NUMBERS - emitter.link_numbers_used):
        raise SystemExit(f"ROM_LINK_TABLES: ({function}, {name}) of ROM_LINK_NUMBERS is no read of the C")
    # the routines the C switches on as function numbers (emit.FunctionWriter.function_labels: a switch, or a computed
    # call, on a function's number read out of the program's data, which the loader made from the address it holds
    # with function_number) join the table of functions: enum game_function names them, game_functions[] holds them,
    # and function_number() finds them
    if emitter.function_switches - set(table):
        table = sorted(set(table) | emitter.function_switches)
    for function, name in sorted(memory.ROM_FIELD_SYNCS):
        # (a pair that syncs nothing: a name misspelt, or a clear the C writes another way)
        lines = next((texts[entry] for entry in texts if emitter.names.get(entry) == function), "").splitlines()
        syncs = ("object_sync", "host_sync_at") + tuple(f"{struct}_sync(" for struct in record_structs)
        # (a fill TYPED_ZERO_SLICES writes as a memset of the record, with the sync after it)
        cleared = ("memset(",) if memory.TYPED_ZERO_SLICES and name in ("set_bytes", "set_halfwords") else ()
        if not any((name in line or line.strip().startswith(cleared)) and after.strip().startswith(syncs)
                   for line, after in zip(lines, lines[1:])):
            raise SystemExit(f"ROM_FIELD_SYNCS: ({function}, {name}): {function} has no {name} with a sync after it")
    if variables_path is not None:
        write_variables(variables_path, writers, names, texts)
    if fields_path is not None:
        lines = ["# FAMILY (or function NAME)  OFFSET  BITS  FUNCTIONS: object fields the C reads through the",
                 "# function's own object without a name from its family (symbols.txt scoped lines)"]
        for (family, offset, bits), users in sorted(emitter.missing_fields.items()):
            lines.append(f"{family}  {offset:02X}  {bits}  {' '.join(sorted(users))}")
        Path(fields_path).write_text("\n".join(lines) + "\n", encoding="ascii")
    left = sum(len(block.statements) for function in built.values() for block in function.blocks.values())
    removed = before - left
    if problems:
        for entry, problem in problems[:20]:
            print(f"  {entry:06X}  {problem}")
        raise SystemExit(f"{len(problems)} functions could not be written")

    out_dir.mkdir(parents=True, exist_ok=True)
    # a jump to another function needs no C of its own: its callers call that one (code reached through
    # memory slots keeps it, for table.c)
    entries = sorted(entry for entry in built
                     if entry not in emitter.trampolines or entry in table or entry == RESET_ADDRESS)
    # (a register the C keeps a pointer in is declared with its structure's type, the rest as numbers)
    context_shared = task_places.context_kept(signatures.CONTEXT, emitter, texts, names)    # (step 9, r9d: CONTEXT_LEFT_OUT)
    numbers = [index for index in context_shared if emitter.pointer_struct(index) is None]
    kept = [index for index in context_shared if emitter.pointer_struct(index) is not None]
    def declared(index):
        """The declaration of a register the C keeps a pointer in, for game.h: a union of its views where it has
        them (memory.CONTEXT_VIEWS), its name the member of its own kind."""
        if index not in memory.CONTEXT_VIEWS:
            return f"\nextern {emitter.context_type(index)}{emitter.context_name(index)};"
        union, member, kinds = memory.CONTEXT_VIEWS[index]
        members = " ".join(f"{emitter.pointer_ctype(kind)}{view};" for kind, view in kinds)
        return (f"\nextern union {union}_views {{ {emitter.context_type(index)}{member}; {members} }} {union};"
                f"\n#define {emitter.context_name(index)} ({union}.{member})")

    context = ", ".join(emitter.context_name(index) for index in numbers) + ";" + "".join(
        declared(index) for index in kept)
    defined = ", ".join(emitter.context_name(index) + (f" = 0x{signatures.INITIAL[index]:X}u" if index in signatures.INITIAL else "")
                        for index in numbers) + ";" + "".join(
        f"\nunion {memory.CONTEXT_VIEWS[index][0]}_views {memory.CONTEXT_VIEWS[index][0]};"
        if index in memory.CONTEXT_VIEWS else f"\n{emitter.context_type(index)}{emitter.context_name(index)};"
        for index in kept)
    context_pointers = ", ".join(f"{{ &{emitter.context_name(index)}, {int(emitter.pointer_struct(index) is not None)} }}"
                                 for index in context_shared)
    context_numbers = ", ".join(str(index) for index in context_shared)
    files = game_files(sorted([*entries, *tests]))    # (the tests: game.h declares what the runtime defines)
    # (a function something else replaces is declared twice: as the game calls it and as its original)
    prototypes = grouped_prototypes(files, lambda entry: emitter.prototype(entry) + (
        ";\n" + emitter.definition(entry) if names[entry] in emitter.replaced else ""))
    if memory.CODE_FIELDS:
        # (the state holds a function's number: an index into game_functions[], which holds the C function)
        code_lines = ["/* the number of each function the game's state holds in a slot: an index into game_functions[] */",
                      "enum game_function", "{", "\tNO_FUNCTION,"]
        for address in table:
            code_lines.append(f"\tFUNCTION_{code_names[address]},")
        code_lines += ["\tFUNCTION_COUNT    /* (how many numbers there are) */", "};",
                       "uint32_t function_number(uint32_t address);     /* the number of the function at a V70 address read",
                       "                                                   out of the program ROM's tables (the projection's) */"]
        for entry in sorted(memory.CODE_ACCESSORS):    # (projection.c writes them: memory.CODE_ACCESSORS)
            struct, member = entry.split(".", 1)
            code_lines += [f"uint32_t {struct}_{member}(const struct {struct} *{struct});",
                           f"void {struct}_set_{member}(struct {struct} *{struct}, uint32_t function);"]
            if entry in memory.CODE_STATE_OFFSET_SETTERS:
                code_lines.append(code_state.offset_declaration(struct, member))
        if named.code_tables:
            code_lines.append("")
            code_lines.append("/* the program's tables of code: the numbers (enum game_function) of the functions they hold */")
            for address, (name, words) in sorted(named.code_tables.items()):
                code_lines.append(f"extern const uint32_t {name}[{len(words)}];")
        if emitter.code_lists:
            code_lines.append("")
            code_lines.append("/* the program's lists of code: a count, then the numbers (enum game_function) of the functions */")
            for address, (name, count, words) in sorted(emitter.code_lists.items()):
                code_lines.append(f"extern const uint32_t {name}[{count + 1}];")
        if memory.CODE_STATE:    # (the lists of 16-bit offsets from a function, as the functions themselves)
            code_lines += code_state.declarations(program, code_names)
        if memory.CODE_OFFSET_FUNCTIONS or memory.CODE_STATE:
            code_lines.append("uint32_t function_address(uint32_t number);    /* where the original has a function (projection.c) */")
        for address in table:
            if address not in returns and emitter.wrapper(address) is not None:
                code_lines.append(f"void call_{names[address]}(void);")
        code_section = "\n".join(code_lines)
    else:
        addresses = [f"#define {name} 0x{address:06X}u" for address, name in sorted(emitter.code_addresses.items())]
        code_section = ("/* where the code the program keeps in memory slots (objects' handlers, hooks) is, as the game's own\n"
                        "   addresses: what it stores and compares, and what call_code() runs */\n"
                        + "\n".join(addresses))
    task_start_code, start_prototypes = task_starts.start_functions(program, emitter, named, names, rom_value) \
        if memory.TASK_START_FRAMES else ("", [])
    if memory.FRAME_WAIT_PLACES and not getattr(emitter, "frame_wait_places_used", None):
        raise SystemExit("FRAME_WAIT_PLACES: no wait for a frame polls a byte of the state the C names")
    (out_dir / "game.h").write_text(
        file_header("game.h", "prototypes of the game's functions and the addresses of the code it keeps in "
                    "memory slots")
        + f"#ifndef {game_profile.GUARD}_GAME_H\n#define {game_profile.GUARD}_GAME_H\n\n"
        + "#include \"game/support.h\"\n#include \"ram.h\"\n\n"
        f"/* what the whole program shares */\nextern uint32_t {context}\n\n"
        + code_section + "\n\n" + "".join(each + "\n" for each in start_prototypes)
        + "\n".join(prototypes) + "\n\n#endif\n", encoding="ascii")
    labels = [f"#define {name}_ADDRESS 0x{address:06X}u" for address, name in sorted(emitter.data_labels.items())
              if address not in emitter.code_lists and address - 4 not in emitter.code_lists]
    # (the board's tests are not written, memory.BOARD_TESTS: their numbers stay named, for the program's ROM)
    board_tests = set(memory.BOARD_TESTS) | {name for others in memory.BOARD_TESTS.values() for name in others}
    unused = sorted([f"{function} {value:X} {name}" for (function, value), name in emitter.constants.items()
                     if (function, value) not in emitter.constants_used and function not in board_tests]
                    + [f"window {function} {low:X} {high:X}" for function, low, high in emitter.windows
                       if (function, low, high) not in emitter.windows_used])
    if unused:
        raise SystemExit("symbols.txt names numbers the C does not use: " + ", ".join(unused))
    # (a macro of the runtime's, NAME(ARGS), is the runtime's to define)
    numbers = [f"#define {name} 0x{value:X}u" for value, name in sorted({(value, name) for (_, value), name
                                                                          in emitter.constants.items()})
               if "(" not in name]
    if named.code_tables:
        # (a table of code read any other way is not its elements' numbers: its name must not be in the C)
        fields = {entry.rpartition(".")[2] for entry in memory.CODE_FIELDS}
        for name, _ in named.code_tables.values():
            for text in texts.values():
                for line in re.sub(r"/\*.*?\*/", "", text, flags=re.S).splitlines():
                    if not re.search(rf"\b{re.escape(name)}\b", line) \
                            or line.strip() == f"set_interrupt_table({memory.INTERRUPT_TABLE});":
                        continue
                    found = re.fullmatch(r"^\s*(.+?) = " + re.escape(name) + r"\[[^;]*\];$", line)
                    if found is None or found.group(1).strip().rpartition("->")[2].rpartition(".")[2] not in fields:
                        raise SystemExit(f"CODE_TABLES: {name} holds functions' numbers, read other than into a "
                                         f"code field: {line.strip()}")
    state_tables.drop_unread(named, texts.values())
    named.drop_unread(texts.values())
    emitter.layouts.drop_unread(texts.values())
    object_places = []
    spares = set()    # (the objects of memory.ROM_SPARES)
    if rom_fields and memory.HOST:
        object_roots = [(block_struct, f"{memory.STATE}->{name}", count)
                        for _address, name, block_struct, count in memory.STATE_BLOCKS
                        if block_struct is not None]
        object_roots += [(inner, f"{memory.STATE}->{name}", count)
                         for _offset, (name, inner, count) in sorted(nested.get(memory.STATE, {}).items())]
        for block_struct, text, count in object_roots:
            object_places += places(block_struct, "object", text, count, [])
        spares = spare_objects(places, object_roots, object_places)
    if memory.STATE_LOW_LINKS and not emitter.state_low_used:
        raise SystemExit("STATE_LOW_LINKS: no read of a 16-bit link into the page of a pointer to the state")
    if memory.STATE_LOW_LINK_ARRAYS:
        if not (memory.ROM_FIELDS and memory.HOST):
            raise SystemExit("STATE_LOW_LINK_ARRAYS: the arrays are kept by ROM_FIELDS' machinery, which has none here")
        low_link_arrays.setup(emitter, nested, record_fields, record_structs)
    if memory.STATE_LOW_LINK_CURSORS:
        list_cursors.setup(emitter, record_fields)
    record_places = {}
    queue_places = {}    # (the arrays of a structure of memory.ROM_QUEUES: their C, how many records)
    held_records = {}    # (a structure whose records are an array inside another's that has a host part, as
    #                      memory.BOARD_LINK_PAGES' are: struct -> (the holder, its array's member, how many records)
    if record_fields and memory.HOST:
        record_roots = [(block_struct, f"{memory.STATE}->{name}", count)
                        for _address, name, block_struct, count in memory.STATE_BLOCKS
                        if block_struct is not None]
        record_roots += [(inner, f"{memory.STATE}->{name}", count)
                         for _offset, (name, inner, count) in sorted(nested.get(memory.STATE, {}).items())]
        for struct in record_structs:
            found = []
            for block_struct, text, count in record_roots:
                found += places(block_struct, struct, text, count, [])
            if not found:
                raise SystemExit(f"ROM_FIELDS: no struct {struct} in the state")
            if struct in memory.HELD_RECORDS:
                # (records inside its holder's, each member an array of them or one: memory.HELD_RECORDS)
                held_rule.hold(emitter, struct, found)
                record_places[struct] = []
                continue
            if struct in low_link_arrays.structs(emitter):
                # (an array of links into its holder's page: memory.STATE_LOW_LINK_ARRAYS)
                held_records[struct] = low_link_arrays.holder(emitter, struct, found)
                record_places[struct] = []
                continue
            if any(emitter.board_low.get((f[0], f[1])) for f in record_fields if f[0] == struct):
                # (memory.BOARD_LINK_PAGES: the records an array inside one holder structure's, which has a host part)
                holders = [(owner, name, count) for owner in record_structs if owner != struct
                           for _offset, (name, inner, count) in sorted(nested.get(owner, {}).items()) if inner == struct]
                if len(holders) != 1 or any(len(loops) != 1 or not text.endswith(f".{holders[0][1]}[index]")
                                            for text, loops in found):
                    raise SystemExit(f"BOARD_LINK_PAGES: struct {struct} is not in an array of one structure of "
                                     "RAM_FIELDS alone")
                if not all(emitter.board_low.get((f[0], f[1])) for f in record_fields if f[0] == struct):
                    raise SystemExit(f"BOARD_LINK_PAGES: struct {struct} has other links than 16-bit ones")
                owner, _name, _count = holders[0]
                for (_struct, _member), page in emitter.board_low.items():
                    if _struct == struct and emitter.board_fields.get((owner, page)) != emitter.board_fields[_struct, _member]:
                        raise SystemExit(f"BOARD_LINK_PAGES: {struct}.{_member}: {owner}.{page} is no link of "
                                         "RAM_FIELDS into the same array")
                held_records[struct] = holders[0]
                record_places[struct] = []
                continue
            if any(loops for _text, loops in found) and struct not in memory.ROM_QUEUES:
                raise SystemExit(f"ROM_FIELDS: arrays of struct {struct} are not supported")
            if struct in memory.ROM_QUEUES:
                if any(len(loops) != 1 for _text, loops in found):
                    raise SystemExit(f"ROM_QUEUES: struct {struct} is not in arrays alone in the state")
                queue_places[struct] = [(text.rpartition("[")[0], loops[0]) for text, loops in found]
                found = []    # (their host parts, their projection and their host_of are apart)
            record_places[struct] = [text for text, _loops in found]
        if memory.HELD_RECORDS:
            held_rule.members(emitter, record_structs, record_places)
    host_lines = named.host_declaration() if memory.HOST else []
    # (where an object keeps the links it takes, memory.ROM_OBJECT_LINKS)
    object_slots = object_link_slots(emitter) if memory.ROM_OBJECT_LINKS or memory.ROM_OBJECT_PLACES else []
    if (rom_fields or record_fields) and memory.HOST:
        generic = []
        declarations = []
        world_members = []
        union_lines = []
    if rom_fields and memory.HOST:
        union_lines = [
            "/* an object's fields that hold an address in the program ROM, as the pointers the C keeps (memory.ROM_FIELDS):",
            "   each family's in the slot of its offset in the object (offset / 4), so that two families' fields at the",
            "   same bytes share a slot as they share the bytes; host_of(object) is the object's, and the projection puts",
            "   the addresses into the object's bytes by its handler's family */",
            "union object_host",
            "{",
        ]
        view_lines = []
        for view in sorted(view_places):
            families = sorted({place[1] for place in view_places[view]})
            place_names = [place[0] for place in view_places[view]]
            places_text = " and ".join(part for part in (", ".join(place_names[:-1]), place_names[-1]) if part)
            view_lines += [f"/* the host part of a struct {view}, a view of {' and '.join(families)}'s ROM fields at "
                           f"its {places_text}",
                           f"   (memory.ROM_VIEWS): host_of({view}) is its object's at its place */",
                           f"struct {view}_host", "{"]
            prev_end = 0
            for _view, member, offset, ctype, _bias in (f for f in view_fields if f[0] == view):
                slot = offset // 4
                if slot > prev_end:
                    view_lines.append(f"\tconst void *unused_{prev_end:X}[0x{slot - prev_end:X}];")
                view_lines.append(f"\t{ctype}{member};")
                prev_end = slot + 1
            if any(len(place) == 4 for place in view_places[view]) and prev_end < pointers.STRUCTS[view] // 4:
                # (a slot for each 4 bytes of the record: the host parts of an array of them, memory.NESTED_ROM_VIEWS)
                view_lines.append(f"\tconst void *unused_{prev_end:X}[0x{pointers.STRUCTS[view] // 4 - prev_end:X}];")
            view_lines += ["};", ""]
        union_lines[0:0] = view_lines
        starts = {(place[1], place[2]): (view, place[0]) for view, found in view_places.items()
                  for place in found if len(place) == 3}
        # (the views' arrays nested in a family's fields: their host parts an array in the family's, NESTED_ROM_VIEWS)
        arrays = {(place[1], place[2]): (view, place[0], place[3]) for view, found in view_places.items()
                  for place in found if len(place) == 4}
        for family in rom_families:
            family_fields = sorted(((m, o, c) for f, m, o, c, b in rom_fields if f == family), key=lambda x: x[1])
            family_fields = link_arrays.host_fields(emitter, family, family_fields)
            family_fields = pair_links.host_fields(emitter, family, family_fields)
            family_fields = word_arrays.host_fields(emitter, family, family_fields)    # (step 9, v9j)
            family_fields = host_records.host_fields(family, family_fields)    # (step 9, v9k)
            union_lines.append("\tstruct")
            union_lines.append("\t{")
            prev_end = 0
            shared = None     # (the view whose place the fields are in: its end, the lines that close it, several)
            inside_end = 0    # (the end of a views' array the fields are in: its host parts', written)
            for member, offset, ctype in family_fields:
                if offset < inside_end:
                    continue
                if (family, offset) in arrays:
                    view, name, count = arrays[(family, offset)]
                    slot = offset // 4
                    if slot > prev_end:
                        union_lines.append(f"\t\tconst void *unused_{prev_end:X}[0x{slot - prev_end:X}];")
                    union_lines.append(f"\t\tstruct {view}_host {name}[0x{count:X}];")
                    inside_end = offset + pointers.STRUCTS[view] * count
                    prev_end = inside_end // 4
                    continue
                if shared is not None and offset >= shared[0]:
                    union_lines += shared[1]
                    shared = None
                slot = offset // 4
                indent = "\t\t" if shared is None else "\t\t\t\t" if shared[2] else "\t\t\t"
                if (family, offset) in starts:
                    view, name = starts[(family, offset)]
                    end = offset + pointers.STRUCTS[view]
                    several = sum(1 for _m, o, _c in family_fields if offset <= o < end) > 1
                    if slot > prev_end:
                        union_lines.append(f"\t\tconst void *unused_{prev_end:X}[0x{slot - prev_end:X}];")
                        prev_end = slot
                    union_lines += ["\t\tunion", "\t\t{"] + (["\t\t\tstruct", "\t\t\t{"] if several else [])
                    shared = (end, (["\t\t\t};"] if several else [])
                              + [f"\t\t\tstruct {view}_host {name};", "\t\t};"], several)
                    indent = "\t\t\t\t" if several else "\t\t\t"
                if slot > prev_end:
                    union_lines.append(f"{indent}const void *unused_{prev_end:X}[0x{slot - prev_end:X}];")
                if (family, member) in emitter.rom_aliases:
                    # (the same slot by its other name, a link to another kind: memory.ROM_ALIASES)
                    name, kind, _when = emitter.rom_aliases[(family, member)]
                    union_lines += [f"{indent}union", f"{indent}{{", f"{indent}\t{emitter.pointer_ctype(kind)}{name};",
                                    f"{indent}\t{ctype}{member};", f"{indent}}};"]
                elif (family, member) in link_arrays.arrays(emitter):
                    union_lines += link_arrays.host_lines(emitter, family, member, ctype, indent, rom_fields)
                elif word_arrays.host_slots(emitter, family, member):    # (step 9, v9j)
                    union_lines.append(word_arrays.host_line(emitter, family, member, indent))
                elif host_records.host_slots(family, member):    # (step 9, v9k)
                    union_lines.append(host_records.host_line(family, indent))
                elif pair_links.host_slots(emitter, family, member):    # (step 9, r9c)
                    union_lines.append(f"{indent}{ctype}{member}[0x{pair_links.host_slots(emitter, family, member):X}];")
                else:
                    union_lines.append(f"{indent}{ctype}{member};")
                prev_end = slot + (word_arrays.host_slots(emitter, family, member)
                                   or host_records.host_slots(family, member)
                                   or pair_links.host_slots(emitter, family, member)
                                   or link_arrays.slots(emitter, family, member))
            if shared is not None:
                union_lines += shared[1]
            union_lines.append("\t} " + family + ";")
        if object_slots:
            # (the slots of the links an object takes from what starts it, whatever its family: memory.ROM_OBJECT_LINKS)
            union_lines += ["\tstruct", "\t{"]
            for (start, _name), (place, name) in zip([(-4, None)] + object_slots, object_slots):
                if place - start > 4:
                    union_lines.append(f"\t\tconst void *unused_{start // 4 + 1:X}[0x{(place - start) // 4 - 1:X}];")
                union_lines.append(f"\t\tconst void *{name};")
            union_lines.append("\t};")
        if memory.STATE_OBJECT_SLOTS:
            object_host_slots.check_links(emitter, object_slots)
            union_lines += object_host_slots.host_lines(emitter)
        union_lines.append("};")
        for text, loops in object_places:
            if len(loops) > 1:
                raise SystemExit("ROM_FIELDS: nested object arrays are not supported")
            base = text.split("[")[0]
            name = base.partition("->")[2].replace(".", "_")
            if loops:
                world_members.append(f"\tunion object_host {name}[0x{loops[0]:X}];")
            else:
                world_members.append(f"\tunion object_host {name};")
        declarations += [
            "union object_host *object_host(const struct object *object);",
            "void object_sync(const struct object *object);",
            "void object_sync_field(const struct object *object, const void *place);",
        ]
        for member in sorted(emitter.host_setters):
            declarations.append(f"void host_set_{member}(struct object *object, const void *{member});")
        for member in sorted(emitter.state_setters):
            declarations.append(f"void host_set_{member}(struct object *object, const void *{member});")
        for family, member, _offset, ctype, _bias in sorted(rom_fields):
            if (family, member) in emitter.rom_overwritten:
                declarations.append(f"void host_set_{family}_{member}(struct object *object, {ctype}{member});")
        generic.append("struct object *: object_host, const struct object *: object_host")
        for view in sorted(view_places):
            declarations.append(f"struct {view}_host *{view}_host(const struct {view} *{view});")
            generic.append(f"struct {view} *: {view}_host, const struct {view} *: {view}_host")
    if record_fields and memory.HOST:
        record_structs.sort(key=lambda struct: (struct not in held_records and struct not in memory.HELD_RECORDS, struct))
        for struct in record_structs:
            union_lines += [
                "",
                f"/* a struct {struct}'s fields that hold an address in the program ROM, as the pointers the C keeps",
                f"   (memory.ROM_FIELDS): host_of({struct}) is the {struct}'s, and the projection puts the addresses into its bytes */",
                f"struct {struct}_host",
                "{",
            ]
            for _struct, member, _offset, ctype, _bias in (f for f in record_fields if f[0] == struct):
                union_lines.append(f"\t{ctype}{member}{low_link_arrays.count_text(emitter, struct, member)};")
                if (struct, member) in emitter.rom_flags:
                    union_lines.append(f"\tuint32_t {emitter.rom_flags[(struct, member)][0]};")
            for held, (owner, name, count) in sorted(held_records.items()):
                if owner == struct:
                    union_lines.append(f"\tstruct {held}_host {name}[0x{count:X}];")
            union_lines += held_rule.host_lines(emitter, struct)    # (memory.HELD_RECORDS)
            union_lines.append("};")
            for text in record_places[struct]:
                world_members.append(f"\tstruct {struct}_host {text.partition('->')[2].replace('.', '_')};")
            for text, count in queue_places.get(struct, ()):
                world_members.append(f"\tstruct {struct}_host {text.partition('->')[2].replace('.', '_')}[0x{count:X}];")
            declarations.append(f"struct {struct}_host *{struct}_host(const struct {struct} *{struct});")
            if struct in queue_places:
                ctype = next(f[3] for f in record_fields if f[0] == struct)
                bits = any(key[0] == struct for key in emitter.rom_flags)
                declarations.append(f"void host_set_{struct}(struct {struct} *{struct}, {ctype}link"
                                    + (", uint32_t bits);" if bits else ");"))
            if struct not in queue_places and struct not in memory.HELD_RECORDS \
                    and (struct not in held_records or struct in low_link_arrays.structs(emitter)):
                declarations.append(f"void {struct}_sync(const struct {struct} *{struct});")
            generic.append(f"struct {struct} *: {struct}_host, const struct {struct} *: {struct}_host")
    if global_fields and memory.HOST:
        if not record_fields:
            raise SystemExit("ROM_FIELDS: a variable's link needs a ROM field of a structure with no families beside "
                             "it (the projection's rom_link)")
        # (the state's variables that hold an address in the program ROM: a pointer each in struct HOST)
        world_members += [f"\t{ctype}{name};" for name, _address, ctype, _bias, _kind in global_fields]
        # (and the number of one that holds a pointer into an array of the board's areas at other times)
        world_members += [f"\t{emitter.pointer_ctype(kind)}{number};"
                          for number, kind in (emitter.mixed_links[key] for key in sorted(emitter.mixed_links))]
    if (rom_fields or record_fields) and memory.HOST:
        declarations += [
            "#define host_of(record) _Generic((record), " + ", ".join(generic) + ")(record)",
            "void host_sync_at(uint32_t address);",
        ]
        host_lines = (union_lines[1:] if union_lines[:1] == [""] else union_lines) + [""] + host_lines
        struct_idx = host_lines.index(f"struct {memory.HOST}")
        close_idx = host_lines.index("};", struct_idx)
        host_lines[close_idx:close_idx] = world_members
        clear_idx = host_lines.index(f"void {memory.HOST}_clear(void);")
        host_lines[clear_idx + 1:clear_idx + 1] = declarations
    ram_h = (
        file_header("ram.h", "the game's variables, tables, board registers and structures")
        + f"#ifndef {game_profile.GUARD}_RAM_H\n#define {game_profile.GUARD}_RAM_H\n\n"
        + "\n".join(named.declarations()) + "\n\n/* data in the program ROM symbols.txt labels */\n"
        + "\n".join(labels) + "\n\n/* numbers the code uses, by name (symbols.txt constant lines) */\n"
        + "\n".join(numbers) + "\n\n/* the game's structures in work RAM */\n"
        + "\n".join(emitter.layouts.declarations()) + "\n\n"
        + ("\n".join(memory.NOTES.get("state", []) + named.state_declaration()) + "\n\n" if memory.STATE else "")
        + ("\n".join(memory.NOTES.get("areas", []) + named.area_declarations()) + "\n\n" if memory.BOARD_AREAS else "")
        + ("\n".join(host_lines) + "\n\n" if memory.HOST else "")
        + "#endif\n")
    for (struct, member), number in sorted(emitter.rom_mixed.items()) if memory.ROM_FIELDS else ():
        if struct == "global":
            continue
        if struct.startswith("object."):
            # (an object family's field, memory.STATE_LOW_MIXED: in the family's structure of struct object's union)
            family = struct.partition(".")[2]
            end = ram_h.index(f"}} {family};\n")
            start = ram_h.rindex("\tstruct\n", 0, end)
            found = re.findall(rf"^(\t+)((?:u?int16_t) ){member};$", ram_h[start:end], re.M)
            if len(found) != 1:
                raise SystemExit(f"STATE_LOW_MIXED: object.{family}'s {member} is no 16-bit member of its own in ram.h")
            tabs, ctype = found[0]
            ram_h = ram_h[:start] + re.sub(rf"^{tabs}{ctype}{member};$",
                                           f"{tabs}union\n{tabs}{{\n{tabs}\t{ctype}{member};\n{tabs}\t{ctype}{number};"
                                           f"\n{tabs}}};", ram_h[start:end], count=1, flags=re.M) + ram_h[end:]
            continue
        # (a field that holds a link or a number: its bytes by the number's name too, in a union with the field's)
        start = ram_h.index(f"\nstruct {struct}\n{{\n") + 1
        end = ram_h.index("\n};\n", start)
        found = re.findall(rf"^\t((?:u?int32_t) ){member};$", ram_h[start:end], re.M)
        if len(found) != 1:
            raise SystemExit(f"ROM_MIXED: struct {struct}'s {member} is no 32-bit member of its own in ram.h")
        ram_h = ram_h[:start] + re.sub(rf"^\t({found[0]}){member};$",
                                       f"\tunion\n\t{{\n\t\t\\g<1>{member};\n\t\t\\g<1>{number};\n\t}};",
                                       ram_h[start:end], count=1, flags=re.M) + ram_h[end:]
    if not memory.UNREAD_ADDRESSES:
        # (an address no C text, game.h or ram.h's other lines read by its name: no #define NAME_ADDRESS for it)
        define = re.compile(r"^#define (\w+_ADDRESS) 0x[0-9A-F]+u$")
        lines = ram_h.splitlines()
        words = set(re.findall(r"\w+", "\n".join(line for line in lines if not define.match(line))))
        for text in [*texts.values(), (out_dir / "game.h").read_text(encoding="ascii")]:
            words.update(re.findall(r"\w+", text))
        ram_h = "\n".join(line for line in lines if not (found := define.match(line)) or found.group(1) in words) + "\n"
    order_lines = []
    if memory.V70_ORDER_WALKS:
        # (the structures the program moves by halfwords in the V70's order: their halfwords and bytes made of their
        # fields, in projection.c, and the second forms of the functions that read them)
        game_h = (out_dir / "game.h").read_text(encoding="ascii")
        prototypes = []
        for struct in memory.V70_ORDER_WALKS:
            found_prototypes, found_lines = v70_order_accessors(emitter.layouts, struct)
            prototypes += found_prototypes
            order_lines += found_lines
        for function, (struct, *_) in memory.V70_ORDER_FORMS.items():
            found = re.search(rf"^(.+?)\b{function}\((.*)\);$", game_h, re.M)
            if found is None:
                raise SystemExit(f"V70_ORDER_FORMS: no prototype of {function} in game.h")
            prototypes.append(f"{found.group(1)}{function}_{struct}(const struct {struct} *record, {found.group(2)});")
        end = ram_h.rindex("\n#endif")
        ram_h = ram_h[:end] + "\n" + "\n".join(prototypes) + "\n" + ram_h[end:]
    if memory.STATE_RECORD_BYTES:
        # (the readers of the records the program fills from the bytes the V70 keeps of them, in projection.c)
        found_prototypes, found_lines = record_copies.readers(emitter.layouts)
        order_lines += found_lines
        end = ram_h.rindex("\n#endif")
        ram_h = ram_h[:end] + "\n" + "\n".join(found_prototypes) + "\n" + ram_h[end:]
    if memory.STATE_HALFWORD_COPIES:    # (a record's halfwords to and from an array of halfwords: step 9 r9b)
        halfword_copies.check(ram_h)
        found_prototypes, found_lines = halfword_copies.converters(emitter.layouts)
        order_lines += found_lines
        end = ram_h.rindex("\n#endif")
        ram_h = ram_h[:end] + "\n" + "\n".join(found_prototypes) + "\n" + ram_h[end:]
    if memory.STATE_PAIR_LINKS:    # (the setters of the links of halfword pairs: step 9 r9c)
        found_prototypes, found_lines = pair_links.setters(emitter)
        order_lines += found_lines
        end = ram_h.rindex("\n#endif")
        ram_h = ram_h[:end] + "\n" + "\n".join(found_prototypes) + "\n" + ram_h[end:]
    if memory.BOARD_ARRAY_NUMBERS:    # (the arrays table.c's descriptors name by number: step 9 v9c)
        end = ram_h.rindex("\n#endif")
        ram_h = ram_h[:end] + "\n" + "\n".join(board_array_enum()) + "\n" + ram_h[end:]
    (out_dir / "ram.h").write_text(board_outside.header(ram_h), encoding="ascii")
    if memory.HOST:
        # (a variable read or written with the next ones at once, AS16(world->x), would take another's bytes in
        # the host's memory: it stays in the work RAM)
        wide = sorted({found for text in texts.values()
                       for found in re.findall(rf"\b(?:AS|AT)\d+S?\(\s*{memory.HOST}->(\w+)", text)})
        if wide:
            raise SystemExit("HOST_VARIABLES: reached with the next variables at once: " + ", ".join(wide))
    missing = sorted(set(memory.HOST_SYNCED_WALKS) - {names.get(entry) for entry in texts})
    if missing:
        raise SystemExit("HOST_SYNCED_WALKS: no function " + ", ".join(missing))
    missing = sorted(set(memory.LOOP_CLEARS) - {names.get(entry) for entry in texts})
    if missing:
        raise SystemExit("LOOP_CLEARS: no function " + ", ".join(missing))
    missing = sorted((set(memory.STATE_RECORD_COPIES) | set(memory.STATE_RECORD_BYTES))
                     - {names.get(entry) for entry in texts})
    if missing:
        raise SystemExit("STATE_RECORD_COPIES, STATE_RECORD_BYTES: no function " + ", ".join(missing))
    missing = sorted(set(memory.REPEATED_TESTS) - {names.get(entry) for entry in texts})
    if missing:
        raise SystemExit("REPEATED_TESTS: no function " + ", ".join(missing))
    if memory.STATE_WHICH_BLOCKS:
        which_blocks.check(emitter)
    for entry, text in texts.items():
        if memory.HOST and names.get(entry) in memory.HOST_SYNCED:
            texts[entry] = host_synced(text, names[entry])
        if memory.HOST and names.get(entry) in memory.HOST_SYNCED_WALKS:
            texts[entry] = host_synced_walks(texts[entry], names[entry], memory.HOST_SYNCED_WALKS[names[entry]])
        if names.get(entry) in memory.LOOP_CLEARS:
            texts[entry] = loop_clears.loop_clears(texts[entry], names[entry], emitter)
        if memory.STATE_LINK_ARRAYS:
            texts[entry] = link_arrays.rewrite(texts[entry], names.get(entry, hex(entry)), set(link_arrays.arrays(emitter)))
        if memory.WORD_RECORD_ARRAYS:    # (step 9, v9j)
            texts[entry] = word_arrays.rewrite(texts[entry], names.get(entry, hex(entry)), emitter)
        if memory.HOST_RECORD_LISTS:    # (step 9, v9k)
            texts[entry] = host_records.rewrite(texts[entry], names.get(entry, hex(entry)), emitter)
        if names.get(entry) in row_places.functions():
            texts[entry] = row_places.rewrite(texts[entry], names[entry], emitter)
        if memory.STATE_LOW_LINK_CURSORS:
            texts[entry] = list_cursors.rewrite(texts[entry], names.get(entry, hex(entry)), emitter)
        if memory.STATE_LOW_LINK_ARRAYS:
            texts[entry] = low_link_arrays.rewrite(texts[entry], names.get(entry, hex(entry)), emitter)
        if memory.STATE_WHICH_BLOCKS:
            texts[entry] = which_blocks.rewrite(texts[entry], names.get(entry, hex(entry)), emitter)
        if memory.STATE_OBJECT_SLOTS:
            texts[entry] = object_host_slots.rewrite(texts[entry], names.get(entry, hex(entry)), emitter)
        if names.get(entry) in memory.STATE_RECORD_COPIES:
            texts[entry] = record_copies.record_copies(texts[entry], names[entry], ram_h)
        if names.get(entry) in memory.STATE_RECORD_BYTES:
            struct, length = memory.STATE_RECORD_BYTES[names[entry]]
            texts[entry] = record_copies.record_bytes(texts[entry], names[entry], struct, length, emitter.layouts)
        if names.get(entry) in memory.REPEATED_TESTS:
            texts[entry] = repeated_tests.repeated_tests(texts[entry], names[entry])
        if memory.STATE_HALFWORD_COPIES:
            texts[entry] = halfword_copies.rewrite(texts[entry], names.get(entry, hex(entry)), ram_h)
        if names.get(entry) in memory.STATE_COUNT_HEADS:
            texts[entry] = count_heads.rewrite(texts[entry], names[entry], ram_h)
        if memory.STATE_PAIR_LINKS:    # (step 9, r9c)
            texts[entry] = pair_links.rewrite_all(emitter, texts[entry], names.get(entry, hex(entry)))
        if names.get(entry) in memory.STATE_WHOLE_RECORD_COPIES:    # (step 9, r9c)
            texts[entry] = whole_copies.rewrite_function(texts[entry], names[entry], ram_h)
        if memory.LEVEL_STACK_LOADS or memory.TASK_START_PLACES:    # (step 9, r9d)
            texts[entry] = task_places.rewrite(texts[entry], names.get(entry, hex(entry)))
    if memory.STATE_HALFWORD_COPIES:
        halfword_copies.check_used()
    if memory.STATE_PAIR_LINKS:
        pair_links.check_used(emitter, texts)
    if memory.STATE_WHOLE_RECORD_COPIES:
        whole_copies.check_used({names.get(entry) for entry in texts})
    task_places.check_used()    # (memory.LEVEL_STACK_LOADS, TASK_START_PLACES, step 9 r9d)
    if memory.STATE_OFFSET_PARAMETERS:    # (a parameter that is an offset into a record, a pointer: step 9 r9c)
        offset_params.apply(texts, names, out_dir / "game.h", ram_h)
    missing = sorted(set(memory.STATE_COUNT_HEADS) - {names.get(entry) for entry in texts})
    if missing:
        raise SystemExit("STATE_COUNT_HEADS: no function " + ", ".join(missing))
    if memory.STATE_LINK_ARRAYS:
        link_arrays.check_used(emitter, texts)
    if memory.WORD_RECORD_ARRAYS:    # (step 9, v9j)
        word_arrays.check_used(emitter)
    if memory.HOST_RECORD_LISTS:    # (step 9, v9k)
        host_records.check_used()
    if memory.STATE_LOW_LINK_ARRAYS:
        low_link_arrays.check_used(emitter, texts)
    if memory.STATE_LOW_LINK_CURSORS:
        list_cursors.check_used(texts)
    if memory.STATE_WHICH_BLOCKS:
        which_blocks.check_used(emitter)
    if memory.STATE_OBJECT_SLOTS:
        object_host_slots.check_used(emitter, texts)
    if memory.ROW_PLACES:
        row_places.check_used(emitter, texts, names)
    order_texts(texts, names)
    board_outside.code(texts)    # (what the game asks the sound for: memory.BOARD_OUTSIDE)
    if memory.TABLES_BY_NAME:
        print(f"by name:    {data_layout.by_name(texts, named.loaded_tables())} tables reached by their pointer")
    webs_together = None
    if memory.OBJECT_TYPES:    # (the first pass over the C's text; the webs are put together below)
        header_text, counts, webs_together = object_types.rewrite(
            texts, (out_dir / "game.h").read_text(encoding="ascii"),
            "".join(path.read_text(encoding="utf-8", errors="ignore")
                    for path in sorted((ROOT / "runtime").rglob("*.c"))),
            variables.SIBLINGS, memory.OBJECT_ALLOCATORS, memory.OBJECT_UNTYPED,
            (out_dir / "ram.h").read_text(encoding="ascii"))
        (out_dir / "game.h").write_text(header_text, encoding="ascii")
    if webs_together:    # (but those data_cursors.py types on their own stay apart)
        apart = set()
        if memory.DATA_CURSORS:
            found = (out_dir / "ram.h").read_text(encoding="ascii")
            data = {name for name, address in re.findall(r"^#define (\w+)_ADDRESS 0x([0-9A-F]+)u$", found, re.M)
                    if int(address, 16) < 0x200000} | set(emitter.data_labels.values())
            made = data_cursors.Pass(
                {entry: texts[entry] for _, _, part in game_files(entries) for entry in part},
                dict(re.findall(r"^#define (\w+)\(address\) \(\(const ([^)]*?) \*\)data_at\(address\)\)", found, re.M)),
                data, {names[address] for address in table if address not in returns and emitter.wrapper(address)},
                set(memory.ROM_ACCESSORS_KEPT) | memory.OBJECT_UNTYPED)
            apart = made.run()[0]
        print("objects:    " + ", ".join(f"{what} {count}" for what, count in sorted(webs_together(apart).items())))
    if memory.SOURCE_REWRITE:
        texts.update({entry: memory.SOURCE_REWRITE.rewrite(names[entry], texts[entry]) for entry in entries})
        memory.SOURCE_REWRITE.check()
    accessor_tables = []    # (memory.ROM_ACCESSORS: the labels the C comes to reach by a pointer)
    if memory.ROM_ACCESSORS:
        casts = dict(re.findall(r"^#define (\w+)\(address\) \(\(const ([^)]*?) \*\)data_at\(address\)\)", ram_h, re.M))
        sizes = {f"struct {name}": size for name, size in pointers.STRUCTS.items()}
        sizes.update({"int8_t": 1, "uint8_t": 1, "int16_t": 2, "uint16_t": 2, "int32_t": 4, "uint32_t": 4})
        loaded_names = {name for _, name in named.loaded_tables()}
        labels = {name: int(address, 16) for name, address
                  in re.findall(r"^#define (\w+)_ADDRESS 0x([0-9A-F]+)u$", ram_h, re.M) if int(address, 16) < 0x200000}
        labels.update({name: address for address, name in emitter.data_labels.items()})
        counts = field_accessors.rewrite(texts, memory.ROM_ACCESSORS, casts, sizes, loaded_names | set(labels),
                                         memory.ROM_ACCESSORS_KEPT)
        header_text = (out_dir / "game.h").read_text(encoding="ascii")
        if memory.DATA_CURSORS:    # (what only walks the program's data, const pointers: data_cursors.py)
            wrapped = {names[address] for address in table if address not in returns and emitter.wrapper(address)}
            written = {entry: texts[entry] for _, _, part in game_files(entries) for entry in part}
            kept_files = {entry for path, _, part in game_files(entries)
                          if Path(path).name in memory.DATA_CURSORS_KEPT for entry in part}
            kept = set(memory.OBJECT_UNTYPED) | {names[entry] for entry in kept_files}
            if not memory.DATA_CURSOR_SITES:
                kept |= set(memory.ROM_ACCESSORS_KEPT)
            # (and every rom_pointer of a name of the data alone, the label)
            open_texts = {entry: text for entry, text in written.items() if names.get(entry) not in kept}
            print(f"by label:   {data_layout.by_name(open_texts, [(address, name) for name, address in labels.items()])}")
            written.update(open_texts)
            header_text, counts_cursors, left = data_cursors.rewrite(written, casts, set(labels), wrapped, kept,
                                                                      header_text, REPORTS / "data_cursor_groups.txt",
                                                                      sites=memory.DATA_CURSOR_SITES,
                                                                      places=memory.DATA_CURSOR_PLACES,
                                                                      bounds=kept | memory.DATA_CURSOR_BOUNDS
                                                                      if memory.DATA_CURSOR_SITES else frozenset(),
                                                                      numbers=memory.DATA_CURSOR_NUMBERS)
            texts.update(written)
            print(f"cursors:    {counts_cursors['variables']} variables, {counts_cursors['parameters']} parameters, "
                  f"{counts_cursors['cursors at a call']} made at a call, {counts_cursors['numbers at a call']} "
                  "calls of numbers")
            (REPORTS / "data_cursors.txt").write_text("".join(f"{count:5} {why}\n" for why, count in left.most_common()),
                                                      encoding="ascii")
        if memory.ROM_RECORD_TABLES:
            print(f"records:    {field_accessors.records(texts, casts, memory.ROM_RECORD_TABLES)} by their pointer")
        accessor_tables = field_accessors.added(texts, labels, loaded_names)
        end = header_text.rindex("\n#endif")
        (out_dir / "game.h").write_text(header_text[:end] + "\n" + "\n".join(
            ["/* (labels of the data the C reaches by a pointer: the loader gives them as it gives the tables) */"]
            + [f"extern const void *{name}_data;" for _, name in accessor_tables] + [""]
            + field_accessors.definitions(memory.ROM_ACCESSORS, counts, texts,
                                           split=memory.STATE_HOST_SPLIT)) + header_text[end:], encoding="ascii")
        print("accessors:  " + ", ".join(f"{entry} {count}" for entry, count in counts.items()))
    if memory.SOURCE_TYPES is not None:
        header_text = (out_dir / "game.h").read_text(encoding="ascii")
        wrapped = {names[address] for address in table if address not in returns and emitter.wrapper(address)}
        # (only the functions that are written: not those merged into another)
        written = {entry: texts[entry] for _, _, part in game_files(entries) for entry in part}
        header_text, counts = memory.SOURCE_TYPES(written, header_text, wrapped)
        texts.update(written)
        (out_dir / "game.h").write_text(header_text, encoding="ascii")
        print("types:      " + ", ".join(f"{what} {count}" for what, count in sorted(counts.items())))
    if memory.OBJECT_LINKS:
        header_text = (out_dir / "game.h").read_text(encoding="ascii")
        lines, counts = object_links.rewrite(texts, (out_dir / "ram.h").read_text(encoding="ascii"), header_text)
        end = header_text.rindex("\n#endif")
        (out_dir / "game.h").write_text(header_text[:end] + "\n" + "\n".join(lines) + header_text[end:], encoding="ascii")
        print("links:      " + ", ".join(f"{what} {count}" for what, count in sorted(counts.items())))
    if memory.ROM_OR_RAM:
        print(f"either:     {field_accessors.either(texts, memory.ROM_OR_RAM)} pointers of the data or the RAM")
    program_joins.rewrite(texts, emitter.names, memory.PROGRAM_JOINS)
    program_joins.rewrite(texts, emitter.names, memory.STATE_REWRITES)
    def state_pointers(among):
        return state_cursors.rewrite(among, memory.STATE_CURSORS, memory.STATE_PLACES, memory.STATE_PLACES_MOVED,
                                     memory.STATE_WRITERS, memory.STATE_OBJECTS, memory.STATE_RECORDS,
                                     memory.STATE_COPIES)

    if memory.STATE_CURSORS or memory.STATE_PLACES or memory.STATE_WRITERS:    # (after the address rewrites)
        counts = state_pointers(texts)
        print(f"state:      {counts['variables']} pointers over its arrays, {counts['places']} places by their member")
    if memory.STATE_HEAD_ARRAYS or memory.OBJECT_LINK_PAIR:
        counts = named_state.rewrite(texts, memory.STATE_HEAD_ARRAYS, memory.OBJECT_LINK_PAIR)
        print("named:      " + ", ".join(f"{what} {count}" for what, count in sorted(counts.items())))
    if memory.STATE_NATURAL_LAYOUT:
        print(f"literals:   {natural_layout.literals(texts)} of the state's structures set name by name")
    state_split.rewrite(texts, memory.STATE_HOST_SPLIT)
    if memory.OBJECT_TYPES:    # (after the links' accessors, which take some conversions away)
        header_text, counts = object_types.safe_conversions(
            texts, (out_dir / "game.h").read_text(encoding="ascii"), memory.OBJECT_UNTYPED)
        (out_dir / "game.h").write_text(header_text, encoding="ascii")
        print("pointers:   " + ", ".join(f"{what} {count}" for what, count in sorted(counts.items())))
    if memory.NARROW_RMW:
        for entry in texts:
            texts[entry] = narrow_rmw(texts[entry], memory.NARROW_RMW_BITS)
    if memory.LAST_REWRITES:    # (rules on the functions' last text, each of which must take something)
        dump = os.environ.get("SONIC_DUMP_LAST_TEXTS")    # (the texts the rules see, to try a rule without a run)
        if dump:
            Path(dump).write_text("".join(f"\n@@@ {names.get(entry)}\n{texts[entry]}" for entry in texts),
                                  encoding="utf-8")
        missed = []
        for function, pattern, replacement in memory.LAST_REWRITES:
            found = 0
            for entry in texts:
                if function is None or names.get(entry) == function:
                    texts[entry], taken = re.subn(pattern, replacement, texts[entry])
                    found += taken
            if not found:
                missed.append(f"LAST_REWRITES: {function}: nothing is {pattern}")
        if missed:
            raise SystemExit("\n".join(missed))
    if memory.SOURCE_REWRITE and hasattr(memory.SOURCE_REWRITE, "late"):
        # (late: the rewrite's rules for the C as the accesses' own rewrites leave it. DROPPED: functions they leave
        # no caller of; HEADER: hand-written C they call, at the end of game.h)
        texts.update({entry: memory.SOURCE_REWRITE.late(names[entry], texts[entry]) for entry in entries})
        memory.SOURCE_REWRITE.late_check()
        gone = {entry for entry in entries if names[entry] in memory.SOURCE_REWRITE.DROPPED}
        entries = [entry for entry in entries if entry not in gone]
        header_text = (out_dir / "game.h").read_text(encoding="ascii")
        for entry in gone:
            del texts[entry]
            header_text = re.sub(rf"^[^\n(/*]*\b{names[entry]}\([^;{{]*\);[^\n]*\n", "", header_text, flags=re.M)
        end = header_text.rindex("#endif")
        header_text = header_text[:end] + f'#include "{memory.SOURCE_REWRITE.HEADER}"\n\n' + header_text[end:]
        (out_dir / "game.h").write_text(header_text, encoding="ascii")
    state_cursors.definitions(texts, [part for _, _, part in game_files(entries)], memory.STATE_WRITERS)
    write_sources(out_dir, game_files(entries), texts, "game.h", keep=("sound",))

    wrappers = []
    rows = []
    func_rows = []
    for address in table:
        if address in returns:
            rows.append(f"\t{{ 0x{address:06X}u, NULL }},")
            func_rows.append("\tNULL,")
            continue
        wrapper = emitter.wrapper(address)
        if wrapper is None:
            rows.append(f"\t{{ 0x{address:06X}u, {names[address]} }},")
            func_rows.append(f"\t{names[address]},")
        else:
            wrappers.append(wrapper)
            if memory.CODE_FIELDS:
                rows.append(f"\t{{ 0x{address:06X}u, call_{names[address]} }},")
                func_rows.append(f"\tcall_{names[address]},")
            else:
                rows.append(f"\t{{ 0x{address:06X}u, call_{address:06X} }},")
    if emitter.wrapper(RESET_ADDRESS) is not None:
        raise SystemExit("the reset code takes parameters")
    entry_text = f"/* the code at the reset vector */\nvoid game_entry(void)\n{{\n\t{names[RESET_ADDRESS]}();\n}}\n"
    loaded = sorted(named.loaded_tables() + accessor_tables)
    registry = ("\n".join(memory.table_registry(loaded, 6)) + "\n\n") if loaded else ""
    if memory.CODE_FIELDS:
        # (game_code[] and the projection live in projection.c: the only file with code addresses)
        code_tables = ("/* the C function for each number: a slot's handler, which the runtime's call_function runs (0,\n"
                       "   NO_FUNCTION, is none: call_function refuses it, as a number past the table) */\n"
                       "void (*const game_functions[])(void) =\n{\n\tNULL,\n" + "\n".join(func_rows) + "\n};\n\n"
                       "const size_t game_function_count = FUNCTION_COUNT;\n\n")
        if named.code_tables:
            code_tables += ("/* the program's tables of code, as the numbers of the functions they hold (enum game_function) */\n")
            for address, (name, words) in sorted(named.code_tables.items()):
                code_tables += f"const uint32_t {name}[{len(words)}] =\n{{\n"
                if name == memory.INTERRUPT_TABLE:
                    words = [", ".join(words[row:row + 4]) for row in range(0, len(words), 4)]
                for word in words:
                    code_tables += f"\t{word},\n"
                code_tables += "};\n\n"
        if emitter.code_lists:
            code_tables += ("/* the program's lists of code: a count, then the numbers of the functions (enum game_function) */\n")
            for address, (name, count, words) in sorted(emitter.code_lists.items()):
                code_tables += f"const uint32_t {name}[{count + 1}] =\n{{\n"
                code_tables += f"\t{count}u,\n"
                for word in words:
                    code_tables += f"\t{word},\n"
                code_tables += "};\n\n"
        if memory.CODE_STATE:
            code_tables += code_state.tables(program, code_names)
        host_lines = ""
    else:
        code_tables = ("/* the code calls through memory slots and the board's signals can reach, by address */\n"
                       "const game_code_entry game_code[] =\n{\n" + "\n".join(rows) + "\n};\n\n"
                       f"const size_t game_code_count = {len(rows)};\n\n")
        host_lines = ("\n".join(named.host_projection()) + "\n\n") if memory.HOST else ""
    unread_tables = []
    if memory.READ_TABLES_ONLY is not None:
        # (the tables no C reads: named in symbols.txt, neither declared nor loaded, read_tables.py)
        ram_text = (out_dir / "ram.h").read_text(encoding="ascii")
        unread_tables = read_tables.unread(loaded, ram_text, [*texts.values(), (out_dir / "game.h").read_text(
            encoding="ascii"), *wrappers, task_start_code, code_tables, host_lines, entry_text], ROOT)
        (out_dir / "ram.h").write_text(read_tables.header(ram_text, unread_tables), encoding="ascii")
        loaded = [(address, name) for address, name in loaded if name not in unread_tables]
        registry = ("\n".join(memory.table_registry(loaded, 6)) + "\n\n") if loaded else ""
    if memory.DATA_LAYOUT:
        (out_dir / "data_layout.h").write_text(
            file_header("data_layout.h", "what the program's data holds, for the game's loader") + "\n"
            + data_layout.HEADER, encoding="ascii")
        registry += data_layout.generate(known, named, loaded)
    registry_of = (known if memory.DATA_LAYOUT else None, loaded, named)    # (for a table named after the file)
    (out_dir / "table.c").write_text(
        file_header("table.c", "the registers the whole program shares, the code calls through memory "
                    "slots reach (by address), and the reset entry")
        + '#include "game.h"\n' + ('#include "data_layout.h"\n' if memory.DATA_LAYOUT else "") + "\n"
        f"uint32_t {defined}\n\n"
        "/* the same, for the runtime to keep a copy for each of the game's tasks (1: a pointer into the game's\n"
        "   state, where the original holds its address) */\n"
        f"const game_register game_context[] = {{ {context_pointers} }};\n"
        f"const uint8_t game_context_registers[] = {{ {context_numbers} }};\n"
        f"const size_t game_context_count = {len(context_shared)};\n\n" + "\n".join(wrappers) + "\n" + task_start_code
        + code_tables + registry + host_lines + entry_text, encoding="ascii")
    if memory.CODE_FIELDS:
        # (the only file with code addresses: game_code[] for the runtime, and the projection that puts the
        # state's function numbers back into the work RAM for the state's hash)
        proj = [file_header("projection.c", "where the game's state is put back into the original's memory for "
                            "the state's hash: the code addresses the C keeps as function numbers, and the "
                            "variables kept in the host's memory"),
                '#include "game.h"', "",
                "/* the code calls through memory slots and the board's signals can reach, by address */",
                "const game_code_entry game_code[] =\n{\n" + "\n".join(rows) + "\n};", "",
                f"const size_t game_code_count = {len(rows)};", "",
                "/* the number of the function at a V70 address (its row of game_code, which is in address order, + 1):",
                "   what the C keeps for an address read out of the program ROM's tables; NO_FUNCTION for an address",
                "   no code was found at, which call_function refuses */",
                "uint32_t function_number(uint32_t address)",
                "{",
                "\tconst uint32_t rows = FUNCTION_COUNT - 1;",
                "\tuint32_t low = 0, high = rows;",
                *(["\tif (address <= rows)", "\t\treturn address;    /* (a number already: no code is so low) */"]
                  if memory.CODE_RETURNS else []),
                "\twhile (low < high)",
                "\t{",
                "\t\tconst uint32_t middle = (low + high) / 2;",
                "\t\tif (game_code[middle].address < address)",
                "\t\t\tlow = middle + 1;",
                "\t\telse",
                "\t\t\thigh = middle;",
                "\t}",
                "\tif (low < rows && game_code[low].address == address)",
                "\t\treturn low + 1;",
                "\treturn NO_FUNCTION;",
                "}", "",
                "/* a function's number as the original's address, for the state's hash; anything else (NO_FUNCTION",
                "   and what records not in use or other union members hold there) as it is */",
                ("" if memory.CODE_OFFSET_FUNCTIONS or memory.CODE_STATE else "static ") + "uint32_t function_address(uint32_t number)",
                "{",
                "\tconst uint32_t rows = FUNCTION_COUNT - 1;",
                "\tif (number != NO_FUNCTION && number <= rows)",
                "\t\treturn game_code[number - 1].address;",
                "\treturn number;",
                "}", "",
                "/* and back: the address of a function as its number, anything else as it is */",
                "static uint32_t address_function(uint32_t address)",
                "{",
                "\tconst uint32_t number = function_number(address);",
                "\treturn number != NO_FUNCTION ? number : address;",
                "}", ""]
        if memory.BOARD_AREAS and all(storage.startswith("s32_board.") for _p, _s, storage in memory.BOARD_AREAS.values()):
            proj += ["/* the board's plain memories as the areas of the game's video and sound layer (memory.BOARD_AREAS):",
                     "   their bytes are the board's, which its devices read as the program runs */"]
        elif memory.BOARD_AREAS:
            # (an area of a layer's own, outside s32_board: the video layer's, which its back-end hands to the board)
            proj += ["/* the areas of the game's video and sound layer (memory.BOARD_AREAS): the board's plain memories, whose",
                     "   bytes its devices read as the program runs, and the layer's own memories (outside s32_board), which",
                     "   the layer's back-end hands to the board's devices when they read them */"]
        if memory.BOARD_AREAS:
            proj += named.area_definitions() + [""]
        if memory.DEVICE_NUMBERS:
            proj += named.device_table()
        if memory.DEVICE_PLACES and memory.DEVICES:
            proj += named.device_windows()
        if emitter.device_fields:
            proj += ["/* a device's place in a field of the state's as the address the original holds there, for the state's",
                     "   hash, and back (memory.DEVICE_FIELDS); anything else, 0 and what other members of a union hold",
                     "   there, as it is */",
                     "static uint32_t device_field_address(uint32_t place)",
                     "{",
                     "\tconst uint32_t address = device_address_if_any(place);",
                     "\treturn address != 0u ? address : place;",
                     "}", "",
                     "/* and back: a device's address as its place, anything else as it is */",
                     "static uint32_t device_field_place(uint32_t address)",
                     "{",
                     "\tconst uint32_t place = device_place_if_any(address);",
                     "\treturn place != 0u ? place : address;",
                     "}", ""]
        if memory.HOST:
            def conversions(function, entries=None):
                """C lines converting each code field of the state's records through 'function' (or each of
                'entries', fields of the state's records)."""
                lines = []
                for entry in sorted(memory.CODE_FIELDS - memory.CODE_ACCESSORS if entries is None else entries):
                    if "." not in entry:
                        if entry not in memory.HOST_VARIABLES:
                            raise SystemExit(f"CODE_FIELDS: no HOST variable {entry}")
                        continue    # (world_project and world_unproject convert it)
                    struct, member = entry.split(".", 1)
                    if member not in emitter.layouts.names.get(struct, {}).values():
                        raise SystemExit(f"CODE_FIELDS: struct {struct} has no member {member}")
                    roots = [(block_struct, f"{memory.STATE}->{name}", count)
                             for _address, name, block_struct, count in memory.STATE_BLOCKS
                             if block_struct is not None]
                    roots += [(inner, f"{memory.STATE}->{name}", count)
                              for _offset, (name, inner, count) in sorted(nested.get(memory.STATE, {}).items())]
                    seen = set()
                    for block_struct, text, count in roots:
                        for place, loops in places(block_struct, struct, text, count, []):
                            if place in seen:
                                continue
                            seen.add(place)
                            indent = "\t"
                            for depth, bound in enumerate(loops):
                                index = loop_index(depth)
                                lines.append(f"{indent}for (size_t {index} = 0; {index} < 0x{bound:X}; {index}++)")
                                indent += "\t"
                            lines.append(f"{indent}{place}.{member} = {function}({place}.{member});")
                return lines

            # (a ROM field whose kind the loader makes native records of, memory.ROM_LINK_RECORDS: the view at the
            # address, not the piece's bytes)
            rom_view_link_lines = [
                "/* a link to a record of a kind the loader makes native records of (memory.ROM_LINK_RECORDS, rom_view):",
                "   the record at the address, 'bias' bytes before it; none for 0 or where no such record is */",
                "static const void *rom_view_link(unsigned kind, uint32_t address, uint32_t bias)",
                "{",
                "\treturn address == 0u ? NULL : rom_view(kind, address - bias);",
                "}",
                "",
            ] if emitter.link_records else []

            def linked_text(function, kind, expression, bias):
                # the C that gives a ROM field's pointer from the address 'expression': rom_place or rom_link (the
                # 'function'), or rom_view_link for a kind the loader makes native records of
                if kind in emitter.link_records:
                    return f"rom_view_link(ROM_RECORD_{kind}, {expression}, {bias}u)"
                return f"{function}({expression}, {bias}u)"

            ram_link_lines = [
                "/* a record's or an object's link into the state (memory.RAM_FIELDS): the pointer for an exact address",
                "   of the work RAM's state; none for 0 or for any other value */",
                "static void *ram_link(uint32_t address)",
                "{",
                "\tvoid *pointer = NULL;",
                "",
                "\tif ((address >> 20 & 0xFu) != 2u)    /* (the work RAM's, as place_if_any tells it) */",
                "\t\treturn NULL;",
                "\tpointer = ram(address);",
                "\treturn address_of(pointer) == address ? pointer : NULL;",
                "}",
                "",
                "/* the address for such a link: the pointer's; for none, what the bytes hold */",
                "static uint32_t ram_link_address(const void *pointer, uint32_t held)",
                "{",
                "\treturn pointer != NULL || ram_link(held) != NULL ? address_of(pointer) : held;",
                "}",
                "",
            ] if emitter.ram_fields else []
            ram_link_lines += [
                "/* a variable's pointer into an array of the board's areas (a number of memory.ROM_MIXED's): the value",
                "   at an address inside the array; none for any other */",
                "static void *board_array_link(uint32_t address, void *array, size_t bytes)",
                "{",
                "\tconst uint32_t offset = address - address_of(array);",
                "",
                "\treturn address != 0u && offset < bytes ? (uint8_t *)array + offset : NULL;",
                "}",
                "",
            ] if emitter.mixed_links or emitter.board_fields else []
            if any(holder.startswith("object.") for holder, _member in emitter.rom_mixed):
                # (memory.STATE_LOW_MIXED: the bytes a link only where an object of the state's starts)
                ram_link_lines += ["/* the object of the state's that starts at 'address', or none (a field that holds the low half",
                                   "   of an object's address or a number, memory.STATE_LOW_MIXED) */",
                                   "static struct object *object_starting(uint32_t address)",
                                   "{",
                                   "\tconst uintptr_t at = (uintptr_t)ram_link(address);",
                                   ""]
                for text, loops in object_places:
                    if loops:
                        base = text.split("[")[0]
                        ram_link_lines += [f"\tif (at - (uintptr_t){base} < sizeof {base} "
                                           f"&& (at - (uintptr_t){base}) % sizeof (struct object) == 0u)",
                                           "\t\treturn (struct object *)at;"]
                    else:
                        ram_link_lines += [f"\tif (at == (uintptr_t)&{text})", "\t\treturn (struct object *)at;"]
                ram_link_lines += ["\treturn NULL;", "}", ""]

            def unprojected(family, member, offset, bias, indent):
                # the C that makes a ROM field's slot from the object's bytes: for one that holds a link to another kind
                # at other times (memory.ROM_ALIASES), by its name of the moment, as the object's bytes say
                bytes_text = f"object->{family}.{member}"
                if (family, member) in link_arrays.shares(emitter):
                    return link_arrays.shared_unprojected(emitter, family, member, indent, [
                        f"{indent}host->{family}.{member} = "
                        f"{linked_text('rom_place', object_field_kind(family, offset), bytes_text, bias)};"])
                if (f"object.{family}", member) in emitter.rom_mixed:
                    # (a link or a number, memory.STATE_LOW_MIXED: a link only where an object starts)
                    return [f"{indent}host->{family}.{member} = object_starting((address_of(object) & 0xFFFF0000u) | "
                            f"{bytes_text});"]
                if (family, member) in emitter.state_low:
                    # (the low half of an address in the object's own page; 0 is none)
                    return [f"{indent}host->{family}.{member} = {bytes_text} != 0u ? "
                            f"ram_link((address_of(object) & 0xFFFF0000u) | {bytes_text}) : NULL;"]
                if (f"object.{family}", member) in emitter.board_fields:
                    array = emitter.board_fields[f"object.{family}", member]
                    return [f"{indent}host->{family}.{member} = board_array_link({bytes_text}, {array}, sizeof {array});"]
                if (f"object.{family}", member) in emitter.ram_fields:
                    return [f"{indent}host->{family}.{member} = ram_link({bytes_text});"]
                placed = linked_text("rom_place", object_field_kind(family, offset), bytes_text, bias)
                if (family, member) not in emitter.rom_aliases:
                    return [f"{indent}host->{family}.{member} = {placed};"]
                name, kind, when = emitter.rom_aliases[(family, member)]
                found = [f"rom_exact_link({'ROM_RECORD_' + each if each in emitter.link_records else 'ROM_RECORD_NONE'}, "
                         f"{bytes_text})" for each in (kind, object_field_kind(family, offset))]
                return [f"{indent}if ({when})", f"{indent}\thost->{family}.{name} = {found[0]};",
                        f"{indent}else", f"{indent}\thost->{family}.{member} = {found[1]};"]

            def object_field_kind(family, offset):
                return pointers.link_kind(pointers.SCOPED_TARGETS[("object", family, offset)][0])[0]

            def record_field_kind(struct, offset):
                return pointers.link_kind(pointers.TARGETS[(struct, offset)][0])[0]

            # a state link (memory.RAM_FIELDS) the C reaches by its bytes, not its host part's pointer (its place
            # taken, an array of links walked from it): the projection would write the pointer's address over them
            for owner, member in sorted(emitter.ram_fields):
                place = f"{owner[len('object.'):]}.{member}" if owner.startswith("object.") else member
                byte_place = re.compile(rf"\b\w+(?:->|\.){re.escape(place)}\b")
                for entry in sorted(texts):
                    found = byte_place.search(texts[entry])
                    if found is not None:
                        raise SystemExit(f"RAM_FIELDS: {owner}.{member}: {names.get(entry, hex(entry))} reaches "
                                         f"{found.group(0)} by its bytes")

            family_callees.check_options(names, rom_families)    # (memory.FAMILY_CALLEES, step 9 v9i)
            if rom_fields:
                proj_block = [
                    "/* the families of the objects' fields that hold an address in the program ROM (memory.ROM_FIELDS), and the one",
                    "   of each function of game_functions[]: the family its name starts with, or, when that one holds no ROM",
                    "   field, the one whose ROM fields the functions it calls use on its object (scenery_update's object is",
                    "   road_row's: road_row_start reads its record; flashing_scenery_update, which calls only road_row_draw",
                    "   and road_row_crash_check, has none); a family the function also reaches holds its fields at the same",
                    "   offsets (step_palette's palette_list under the letters' and panels') */",
                    "enum object_family",
                    "{",
                    "\tOBJECT_FAMILY_NONE,",
                ]
                for family in rom_families:
                    proj_block.append(f"\tOBJECT_FAMILY_{family},")
                proj_block.append("};")
                proj_block.append("")
                proj_block.append("static const uint8_t function_families[FUNCTION_COUNT] =")
                proj_block.append("{")
                _, callees = call_graph(built, flow)

                def unsynced_store(entry, family):
                    # (a store into the function's own object over a slot of 'family''s ROM field that the
                    # emitter left with no sync, because the family it knew for the object holds none there:
                    # emit.object_store_sync's notes, from the IR, whatever names the C gives the bytes)
                    for place, offset, size, own in emitter.unsynced_stores.get(entry, ()):
                        if not own:
                            continue
                        for f_family, f_member, f_offset, _ctype, _bias in rom_fields:
                            if f_family == family and offset < f_offset + 4 and offset + size > f_offset:
                                return place, f_member, f_offset
                    return None

                for address in table:
                    if address in names:
                        # the families whose ROM fields the function and the functions it calls run on
                        visited, stack, reached, used = {address}, [address], set(), set()
                        own = emitter.family_of(address, "object")
                        while stack:
                            current = stack.pop()
                            for found, member in re.findall(r"host_of\(current_object\)->(\w+)\.(\w+)",
                                                            texts.get(current, "")):
                                if found in rom_families:
                                    reached.add(found)
                                    used.add((found, member))
                            for target in callees.get(current, ()):
                                if target not in visited and (not memory.FAMILY_CALLEES
                                                              or family_callees.follows(names, target, own, callees)):
                                    visited.add(target)
                                    stack.append(target)
                        if own in rom_families:
                            family = own
                        elif len(reached) == 1:
                            family = next(iter(reached))
                        elif not reached:
                            continue
                        else:
                            raise SystemExit(f"ROM_FIELDS: {names[address]} runs on the fields of "
                                             f"{', '.join(sorted(reached))}: no family of its own says which")
                        # a family it also reaches has to keep the fields it uses where the chosen family has
                        # its own, of the same type
                        for other in sorted(reached - {family}):
                            for _family, member, offset, ctype, bias in (f for f in rom_fields if f[0] == other
                                                                         and (other, f[1]) in used):
                                if not any(f[0] == family and f[2] == offset and f[3] == ctype and f[4] == bias
                                           for f in rom_fields):
                                    raise SystemExit(f"ROM_FIELDS: {names[address]} runs on {other}.{member} (offset "
                                                     f"{offset:X}), which {family}'s fields do not hold at that offset")
                            for (aliased, _member), (name, _kind, _when) in emitter.rom_aliases.items():
                                if aliased == other and (other, name) in used:
                                    raise SystemExit(f"ROM_ALIASES: {names[address]} runs on {other}.{name}, and its "
                                                     f"objects are {family}'s")
                        for g in visited:
                            result = unsynced_store(g, family)
                            if result:
                                stored, member, offset = result
                                raise SystemExit(
                                    f"ROM_FIELDS: {names[address]} is projected as {family}, and "
                                    f"{names.get(g, hex(g))} stores {stored} over {family}.{member} "
                                    f"(offset {offset:X}) with no object_sync after it"
                                )
                        proj_block.append(f"\t[FUNCTION_{names[address]}] = OBJECT_FAMILY_{family},")
                family_callees.check_used()    # (memory.FAMILY_CALLEES, step 9 v9i)
                proj_block.append("};")
                proj_block.append("")
                proj_block.append("/* the address the original holds for a pointer into the program's data, 'bias' bytes into the record it")
                proj_block.append("   points at (0 for none) */")
                proj_block.append("static uint32_t rom_address(const void *pointer, uint32_t bias)")
                proj_block.append("{")
                proj_block.append("\treturn pointer == NULL ? 0u : address_of(pointer) + bias;")
                proj_block.append("}")
                proj_block.append("")
                proj_block.append("/* the pointer for such an address: the record 'bias' bytes before it (none for 0) */")
                proj_block.append("static const void *rom_place(uint32_t address, uint32_t bias)")
                proj_block.append("{")
                proj_block.append("\treturn address == 0u ? NULL : rom_pointer(address - bias);")
                proj_block.append("}")
                proj_block.append("")
                proj_block += rom_view_link_lines
                proj_block += ram_link_lines
                if emitter.rom_aliases:
                    proj_block += [
                        "/* the link of a slot that holds links to two kinds (memory.ROM_ALIASES), by the kind of the moment:",
                        "   the pointer the address stands for; none where there is no such record or data, or only by another",
                        "   address, so that the projection leaves such bytes as they are */",
                        "static const void *rom_exact_link(unsigned kind, uint32_t address)",
                        "{",
                        "\tconst void *pointer = kind == ROM_RECORD_NONE ? rom_pointer_if_any(address) : rom_view(kind, address);",
                        "",
                        "\treturn pointer != NULL && address_of(pointer) == address ? pointer : NULL;",
                        "}",
                        "",
                    ]
                proj_block.append("/* the stop for a place no host part is for: the board's, for an address outside its memories */")
                proj_block.append("static GAME_NORETURN void host_outside(const void *place)")
                proj_block.append("{")
                proj_block.append("\tboard_outside(address_of(place));")
                proj_block.append("}")
                proj_block.append("")
                proj_block += pair_links.helpers(emitter)    # (step 9, r9c)
                proj_block += word_arrays.helpers(emitter)    # (step 9, v9j)
                proj_block.append("/* the family of an object's handler (OBJECT_FAMILY_NONE for a number that is no function's) */")
                proj_block.append("static unsigned object_family(const struct object *object)")
                proj_block.append("{")
                proj_block.append("\treturn object->handler < FUNCTION_COUNT ? function_families[object->handler] : OBJECT_FAMILY_NONE;")
                proj_block.append("}")
                proj_block.append("")
                proj_block.append("/* an object's ROM fields into its bytes, by its handler's family: the addresses the original holds there */")
                proj_block.append("static void object_project(struct object *object, const union object_host *host)")
                proj_block.append("{")
                proj_block.append("\tswitch (object_family(object))")
                proj_block.append("\t{")
                for family in rom_families:
                    proj_block.append(f"\tcase OBJECT_FAMILY_{family}:")
                    for member, offset, ctype, bias in sorted(
                            ((m, o, c, b) for f, m, o, c, b in rom_fields if f == family), key=lambda x: x[1]):
                        if (family, member) in emitter.rom_overwritten:
                            continue    # (its bytes are what they should be already: host_set_FAMILY_MEMBER)
                        if (family, member) in emitter.state_low:
                            # (the low half of its address, the game's support's LOW_LINK, 0 for none: the object's
                            # page is the record's)
                            if (f"object.{family}", member) in emitter.rom_mixed:
                                # (a number at other times, memory.STATE_LOW_MIXED: the bytes keep it when no pointer)
                                proj_block.append(f"\t\tif (host->{family}.{member} != NULL)")
                                proj_block.append(f"\t\t\tobject->{family}.{member} = LOW_LINK(host->{family}.{member});")
                                continue
                            proj_block.append(f"\t\tobject->{family}.{member} = LOW_LINK(host->{family}.{member});")
                            continue
                        if (f"object.{family}", member) in emitter.ram_fields:
                            # (a pointer into an array of the board's areas too, memory.OBJECT_BOARD_FIELDS: no work
                            # RAM's address is one of the board's, so for none the bytes stay what they hold)
                            proj_block.append(f"\t\tobject->{family}.{member} = "
                                              f"ram_link_address(host->{family}.{member}, object->{family}.{member});")
                            continue
                        if (family, member) in emitter.rom_aliases:
                            # (either pointer's address; with none, the bytes are no link: what the code wrote)
                            proj_block.append(f"\t\tif (host->{family}.{member} != NULL)")
                            proj_block.append(f"\t\t\tobject->{family}.{member} = "
                                              f"rom_address(host->{family}.{member}, {bias}u);")
                            continue
                        proj_block.append(f"\t\tobject->{family}.{member} = rom_address(host->{family}.{member}, {bias}u);")
                    proj_block += link_arrays.projected(emitter, family)
                    proj_block += word_arrays.projected(emitter, family)    # (step 9, v9j)
                    proj_block += host_records.projected(family)    # (step 9, v9k)
                    proj_block += pair_links.projected(emitter, family)
                    proj_block.append("\t\tbreak;")
                proj_block.append("\tdefault:")
                proj_block.append("\t\tbreak;")
                proj_block.append("\t}")
                proj_block.append("}")
                proj_block.append("")
                proj_block.append("/* and back: the pointers of its family's fields from its bytes, every other slot none (an object started")
                proj_block.append("   again by its bytes keeps nothing of the one before) */")
                proj_block.append("static void object_unproject(const struct object *object, union object_host *host)")
                proj_block.append("{")
                proj_block.append("\tmemset(host, 0, sizeof *host);")
                proj_block += object_host_slots.unprojected(emitter)
                proj_block.append("\tswitch (object_family(object))")
                proj_block.append("\t{")
                for family in rom_families:
                    proj_block.append(f"\tcase OBJECT_FAMILY_{family}:")
                    for member, offset, ctype, bias in sorted(
                            ((m, o, c, b) for f, m, o, c, b in rom_fields if f == family), key=lambda x: x[1]):
                        proj_block += unprojected(family, member, offset, bias, "\t\t")
                    proj_block += link_arrays.unprojected(emitter, family)
                    proj_block += word_arrays.unprojected(emitter, family)    # (step 9, v9j)
                    proj_block += host_records.unprojected(family)    # (step 9, v9k)
                    proj_block += pair_links.unprojected(emitter, family)
                    proj_block.append("\t\tbreak;")
                proj_block.append("\tdefault:")
                proj_block.append("\t\tbreak;")
                proj_block.append("\t}")
                proj_block.append("}")
                proj_block.append("")
                if spares:
                    proj_block += spare_lines(rom_fields)
                device_families = sorted({key[0][len("object."):] for key in emitter.device_fields
                                          if key[0].startswith("object.")})
                if device_families:
                    proj_block.append("/* an object's fields that hold a device's place, by its handler's family, through "
                                      "'convert' (memory.DEVICE_FIELDS) */")
                    proj_block.append("static void object_devices(struct object *object, uint32_t (*convert)(uint32_t))")
                    proj_block.append("{")
                    proj_block.append("\tswitch (object_family(object))")
                    proj_block.append("\t{")
                    for family in device_families:
                        proj_block.append(f"\tcase OBJECT_FAMILY_{family}:")
                        for (owner, offset), entry in sorted(emitter.device_fields.items()):
                            if owner == f"object.{family}":
                                member = entry.split(".")[2]
                                if entry in memory.DEVICE_FIELD_ARRAYS:    # (an element: step 9 v9i)
                                    member = device_arrays.member(entry, owner, offset)
                                proj_block.append(f"\t\tobject->{family}.{member} = convert(object->{family}.{member});")
                        proj_block.append("\t\tbreak;")
                    proj_block += ["\tdefault:", "\t\tbreak;", "\t}", "}", ""]
                proj_block.append("/* the host part of an object of the state's (host_of): its union object_host in struct "
                                  + memory.HOST + ", by its place */")
                proj_block.append("union object_host *object_host(const struct object *object)")
                proj_block.append("{")
                proj_block.append("\tconst uintptr_t place = (uintptr_t)object;")
                proj_block.append("")
                for text, loops in object_places:
                    if loops:
                        base = text.split("[")[0]
                        name = base.partition("->")[2].replace(".", "_")
                        proj_block.append(f"\tif (place - (uintptr_t){base} < sizeof {base})")
                        proj_block.append(f"\t\treturn &{memory.HOST}->{name}[(place - (uintptr_t){base}) / sizeof (struct object)];")
                    else:
                        name = text.partition("->")[2].replace(".", "_")
                        proj_block.append(f"\tif (object == &{text})")
                        proj_block.append(f"\t\treturn &{memory.HOST}->{name};")
                proj_block.append("\thost_outside(object);")
                proj_block.append("}")
                proj_block.append("")
                proj_block.append("/* an object's host part made again from its bytes, after code wrote them without its family's names: a link")
                proj_block.append("   a spawner stores (its parameter, its list_data) or the clear of a new object's (start_object's) */")
                proj_block.append("void object_sync(const struct object *object)")
                proj_block.append("{")
                proj_block.append("\tobject_unproject(object, object_host(object));")
                proj_block.append("}")
                proj_block.append("")
                proj_block.append("/* one slot of an object's host part made again from its bytes, after code wrote the bytes of 'place' under")
                proj_block.append("   another name than the field's (a link a spawner stores: its parameter, its list_data): the ROM field of")
                proj_block.append("   the object's live family at that slot, if it has one there; the other slots stay as the C left them */")
                proj_block.append("void object_sync_field(const struct object *object, const void *place)")
                proj_block.append("{")
                proj_block.append("\tunion object_host *host = object_host(object);")
                proj_block.append("\tconst size_t slot = (size_t)((const uint8_t *)place - (const uint8_t *)object) / 4u;")
                proj_block.append("")
                proj_block += object_host_slots.synced(emitter)
                if spares:
                    proj_block += [f"\tif ({' || '.join(f'object == &{text}' for text in sorted(spares))})",
                                   "\t\treturn;    /* (a spare object's slots are only the links stored there) */"]
                proj_block.append("\tswitch (object_family(object))")
                proj_block.append("\t{")
                for family in rom_families:
                    proj_block.append(f"\tcase OBJECT_FAMILY_{family}:")
                    for member, offset, ctype, bias in sorted(
                            ((m, o, c, b) for f, m, o, c, b in rom_fields if f == family), key=lambda x: x[1]):
                        proj_block.append(f"\t\tif (slot == offsetof(struct object, {family}.{member}) / 4u)")
                        lines = unprojected(family, member, offset, bias, "\t\t\t")
                        proj_block += lines if len(lines) == 1 else ["\t\t{", *lines, "\t\t}"]
                    proj_block += link_arrays.synced(emitter, family)
                    proj_block += word_arrays.synced(emitter, family)    # (step 9, v9j)
                    proj_block += host_records.synced(family)    # (step 9, v9k)
                    proj_block.append("\t\tbreak;")
                proj_block.append("\tdefault:")
                proj_block.append("\t\tbreak;")
                proj_block.append("\t}")
                proj_block.append("}")
                proj_block.append("")
                for member in sorted(emitter.state_setters):
                    # (a link into the state stored into a member every family has, of an object whose family the
                    # code does not know: memory.STATE_OBJECT_SETTERS)
                    proj_block.append(f"/* a link into the state (the pointer the C keeps) into an object's {member}, which every family")
                    proj_block.append("   has: the address the original holds into the bytes, and the slot of the object's live family")
                    proj_block.append("   from them (object_sync_field) */")
                    proj_block.append(f"void host_set_{member}(struct object *object, const void *{member})")
                    proj_block.append("{")
                    proj_block.append(f"\tobject->{member} = ram_link_address({member}, 0u);")
                    proj_block.append(f"\tobject_sync_field(object, &object->{member});")
                    proj_block.append("}")
                    proj_block.append("")
                for member in sorted(emitter.host_setters):
                    # (a link a native record of the program's data holds, stored into a slot of an object whose family
                    # the code picks with it: the object list pairs' data into list_data)
                    proj_block.append(f"/* a link a record of the program's data holds (the pointer the C keeps) into an object's {member}: the")
                    proj_block.append("   address the original holds into the bytes, and the slot of the object's live family from them")
                    proj_block.append("   (object_sync_field) */")
                    proj_block.append(f"void host_set_{member}(struct object *object, const void *{member})")
                    proj_block.append("{")
                    proj_block.append(f"\tobject->{member} = rom_address({member}, 0u);")
                    proj_block.append(f"\tobject_sync_field(object, &object->{member});")
                    proj_block.append("}")
                    proj_block.append("")
                if memory.ROM_OBJECT_PLACES:
                    proj_block += object_link_lines(object_slots)
                elif object_slots:
                    member = object_slots[0][1]
                    proj_block += [
                        f"/* the link 'address' a record of the program's data gives an object to start with in its {member}, as",
                        "   the objects of the function's family keep it there (memory.ROM_OBJECT_LINKS, what the loader asks for",
                        "   when it makes the record): a native record, or the data in place, as object_unproject makes it of",
                        "   the bytes of an object that has only its handler and the link. None where the family keeps no link",
                        "   there, or the address is none of the program's data */",
                        "const void *object_link(uint32_t function, uint32_t address)",
                        "{",
                        "\tstruct object object;",
                        "\tunion object_host host;",
                        "",
                        "\tif (address > 0xFFFFFFu || rom_pointer_if_any(address) == NULL)",
                        "\t\treturn NULL;",
                        "\tmemset(&object, 0, sizeof object);",
                        "\tobject.handler = function;",
                        f"\tobject.{member} = address;",
                        "\tobject_unproject(&object, &host);",
                        f"\treturn host.{member};",
                        "}",
                        "",
                    ]
                for family, member, _offset, ctype, bias in sorted(rom_fields):
                    if (family, member) not in emitter.rom_overwritten:
                        continue
                    proj_block.append(f"/* a link into {family}.{member}, whose place the code writes over later (memory.ROM_OVERWRITTEN):")
                    proj_block.append("   the pointer the C keeps, and its address into the object's bytes now, as the projection leaves them */")
                    proj_block.append(f"void host_set_{family}_{member}(struct object *object, {ctype}{member})")
                    proj_block.append("{")
                    proj_block.append(f"\tobject->{family}.{member} = rom_address({member}, {bias}u);")
                    proj_block.append(f"\tobject_host(object)->{family}.{member} = {member};")
                    proj_block.append("}")
                    proj_block.append("")
                if view_places:
                    proj_block.append("/* the object of the state's whose bytes hold 'place' (a view's: memory.ROM_VIEWS) */")
                    proj_block.append("static const struct object *object_containing(const void *place)")
                    proj_block.append("{")
                    proj_block.append("\tconst uintptr_t at = (uintptr_t)place;")
                    proj_block.append("")
                    for text, loops in object_places:
                        if loops:
                            base = text.split("[")[0]
                            proj_block.append(f"\tif (at - (uintptr_t){base} < sizeof {base})")
                            proj_block.append(f"\t\treturn &{base}[(at - (uintptr_t){base}) / sizeof (struct object)];")
                        else:
                            proj_block.append(f"\tif (at - (uintptr_t)&{text} < sizeof {text})")
                            proj_block.append(f"\t\treturn &{text};")
                    proj_block.append("\thost_outside(place);")
                    proj_block.append("}")
                    proj_block.append("")
                for view in sorted(view_places):
                    proj_block.append(f"/* the host part of a struct {view} (host_of): its object's at its place */")
                    proj_block.append(f"struct {view}_host *{view}_host(const struct {view} *view)")
                    proj_block.append("{")
                    proj_block.append("\tconst struct object *object = object_containing(view);")
                    proj_block.append("\tunion object_host *host = object_host(object);")
                    proj_block.append("")
                    first = next(f for f in view_fields if f[0] == view)
                    for found in view_places[view]:
                        name, family, place = found[:3]
                        if len(found) == 4:
                            # (a record of an array of them in the object: the host part of its number, the array's
                            # host parts in the same order, memory.NESTED_ROM_VIEWS)
                            records = f"object->{family}.{name}"
                            proj_block.append(f"\tif ((uintptr_t)view - (uintptr_t){records} < sizeof {records})")
                            proj_block.append(f"\t\treturn &host->{family}.{name}[view - {records}];")
                            continue
                        member = next(f[1] for f in rom_fields if f[0] == family and f[2] == place + first[2])
                        proj_block.append(f"\tif ((const void *)view == (const void *)&object->{family}.{member})")
                        proj_block.append(f"\t\treturn &host->{family}.{name};")
                    proj_block.append("\thost_outside(view);")
                    proj_block.append("}")
                    proj_block.append("")
                proj += proj_block
            if record_fields:
                proj_block = []
                if not rom_fields:
                    proj_block += [
                        "/* the address the original holds for a pointer into the program's data, 'bias' bytes into the record it",
                        "   points at (0 for none) */",
                        "static uint32_t rom_address(const void *pointer, uint32_t bias)",
                        "{",
                        "\treturn pointer == NULL ? 0u : address_of(pointer) + bias;",
                        "}",
                        "",
                        "/* the pointer for such an address: the record 'bias' bytes before it (none for 0) */",
                        "static const void *rom_place(uint32_t address, uint32_t bias)",
                        "{",
                        "\treturn address == 0u ? NULL : rom_pointer(address - bias);",
                        "}",
                        "",
                    ] + rom_view_link_lines + [
                        "/* the stop for a place no host part is for: the board's, for an address outside its memories */",
                        "static GAME_NORETURN void host_outside(const void *place)",
                        "{",
                        "\tboard_outside(address_of(place));",
                        "}",
                        "",
                    ]
                if emitter.ram_fields and not rom_fields:
                    proj_block += ram_link_lines
                proj_block += [
                    "/* a record's link: the pointer for an address of the program's data, 'bias' bytes into the record it",
                    "   points at; none for 0 or for a value that is no such address (with no family to tell when a record's",
                    "   bytes are live, they hold whatever the code wrote: the test mode's memory test's patterns) */",
                    "static const void *rom_link(uint32_t address, uint32_t bias)",
                    "{",
                    "\treturn address == 0u ? NULL : rom_pointer_if_any(address - bias);",
                    "}",
                    "",
                    "/* the address for a record's link: the pointer's; for none, what the bytes hold when that is no link (so",
                    "   that any value the code wrote by address comes back as it was) */",
                    "static uint32_t rom_link_address(const void *pointer, uint32_t held, uint32_t bias)",
                    "{",
                    "\treturn pointer != NULL || rom_link(held, bias) != NULL ? rom_address(pointer, bias) : held;",
                    "}",
                    "",
                ]
                if queue_places:
                    proj_block += [
                        "/* the link of a queue's record (memory.ROM_QUEUES): the pointer the address stands for, to the",
                        "   program's data or the state; none where there is no such place, or only by another address */",
                        "static const void *queue_link(uint32_t address)",
                        "{",
                        "\tconst void *pointer = place_if_any(address);",
                        "",
                        "\treturn pointer != NULL && address_of(pointer) == address ? pointer : NULL;",
                        "}",
                        "",
                    ]
                if queue_places:
                    proj_block += host_records.helpers(object_places)    # (step 9, v9k)
                    proj_block += queue_kinds.helpers(host_records.queue_lines(object_places))
                for struct, its_places in sorted(queue_places.items()):
                    member = next(f[1] for f in record_fields if f[0] == struct)
                    ctype = next(f[3] for f in record_fields if f[0] == struct)
                    proj_block += queue_functions(struct, member, ctype, emitter.rom_flags.get((struct, member)),
                                                  its_places, emitter.layouts)
                for struct in record_structs:
                    if struct in queue_places:
                        continue
                    if struct in low_link_arrays.structs(emitter):
                        proj_block += low_link_arrays.functions(emitter, struct, record_places)
                        continue
                    fields_of = [f for f in record_fields if f[0] == struct]
                    proj_block.append(f"/* a struct {struct}'s ROM fields into its bytes: the addresses the original holds there */")
                    proj_block.append(f"static void {struct}_project(struct {struct} *record, const struct {struct}_host *host)")
                    proj_block.append("{")
                    for _struct, member, _offset, _ctype, bias in fields_of:
                        if (struct, member) in emitter.board_low:
                            proj_block.append(f"\tif (host->{member} != NULL)")
                            proj_block.append(f"\t\trecord->{member} = (uint16_t)address_of(host->{member});")
                            continue
                        if (struct, member) in emitter.board_fields:
                            proj_block.append(f"\tif (host->{member} != NULL)")
                            proj_block.append(f"\t\trecord->{member} = address_of(host->{member});")
                            continue
                        if list_cursors.project_line(emitter, struct, member) is not None:
                            proj_block.append(list_cursors.project_line(emitter, struct, member))
                            continue
                        if (struct, member) in emitter.ram_fields:
                            proj_block.append(f"\trecord->{member} = ram_link_address(host->{member}, record->{member});")
                            continue
                        if (struct, member) in emitter.rom_mixed:
                            # (a link or a number: the number is in the bytes already when there is no link)
                            proj_block.append(f"\tif (host->{member} != NULL)")
                            proj_block.append(f"\t\trecord->{member} = rom_address(host->{member}, {bias}u);")
                            continue
                        proj_block.append(f"\trecord->{member} = rom_link_address(host->{member}, record->{member}, {bias}u);")
                    held_here = [(held, name, count) for held, (owner, name, count) in sorted(held_records.items())
                                 if owner == struct]
                    for held, name, count in held_here:
                        proj_block.append(f"\tfor (size_t index = 0; index < 0x{count:X}; index++)")
                        proj_block.append(f"\t\t{held}_project(&record->{name}[index], &host->{name}[index]"
                                          f"{low_link_arrays.holder_argument(emitter, held)});")
                    proj_block += held_rule.walk_lines(emitter, struct, "project")    # (memory.HELD_RECORDS)
                    proj_block.append("}")
                    proj_block.append("")
                    pages = sorted({emitter.board_low[f[0], f[1]] for f in fields_of if (f[0], f[1]) in emitter.board_low})
                    if len(pages) > 1:
                        raise SystemExit(f"BOARD_LINK_PAGES: struct {struct}'s links take their pages from more than "
                                         "one of its holder's")
                    if pages:
                        proj_block.append(f"/* and back: the pointers from its bytes, in the page of the address 'page' (its "
                                          f"holder's {pages[0]}) */")
                        proj_block.append(f"static void {struct}_unproject(const struct {struct} *record, struct {struct}_host "
                                          "*host, uint32_t page)")
                    else:
                        proj_block.append(f"/* and back: the pointers from its bytes */")
                        proj_block.append(f"static void {struct}_unproject(const struct {struct} *record, struct {struct}_host *host)")
                    proj_block.append("{")
                    for _struct, member, offset, _ctype, bias in fields_of:
                        if (struct, member) in emitter.board_low:
                            array = emitter.board_fields[struct, member]
                            proj_block.append(f"\thost->{member} = board_array_link((page & 0xFFFF0000u) | record->{member}, "
                                              f"{array}, sizeof {array});")
                            continue
                        if list_cursors.unproject_line(emitter, struct, member) is not None:
                            proj_block.append(list_cursors.unproject_line(emitter, struct, member))
                            continue
                        linked = linked_text("rom_link", record_field_kind(struct, offset), f"record->{member}", bias) \
                            if (struct, member) not in emitter.ram_fields else f"ram_link(record->{member})" \
                            if (struct, member) not in emitter.board_fields else \
                            f"board_array_link(record->{member}, {emitter.board_fields[struct, member]}, " \
                            f"sizeof {emitter.board_fields[struct, member]})"
                        proj_block.append(f"\thost->{member} = {linked};")
                    for held, name, count in held_here:
                        page = low_link_arrays.holder_argument(emitter, held) or ", record->" + next(
                            emitter.board_low[key] for key in emitter.board_low if key[0] == held)
                        proj_block.append(f"\tfor (size_t index = 0; index < 0x{count:X}; index++)")
                        proj_block.append(f"\t\t{held}_unproject(&record->{name}[index], &host->{name}[index]"
                                          f"{page});")
                    proj_block += held_rule.walk_lines(emitter, struct, "unproject")    # (memory.HELD_RECORDS)
                    proj_block.append("}")
                    proj_block.append("")
                    proj_block.append(f"/* the host part of a struct {struct} of the state's (host_of): its struct {struct}_host in "
                                      f"struct {memory.HOST}, by its place */")
                    proj_block.append(f"struct {struct}_host *{struct}_host(const struct {struct} *{struct})")
                    proj_block.append("{")
                    for text in record_places[struct]:
                        proj_block.append(f"\tif ({struct} == &{text})")
                        proj_block.append(f"\t\treturn &{memory.HOST}->{text.partition('->')[2].replace('.', '_')};")
                    if struct in held_records:
                        owner, name, count = held_records[struct]
                        for text in record_places[owner]:
                            array = f"{text}.{name}"
                            proj_block.append(f"\tif ({struct} >= {array} && {struct} < {array} + 0x{count:X})")
                            proj_block.append(f"\t\treturn &{memory.HOST}->{text.partition('->')[2].replace('.', '_')}."
                                              f"{name}[{struct} - {array}];")
                    if struct in memory.HELD_RECORDS:
                        proj_block += held_rule.host_of_lines(emitter, struct, record_places, memory.HOST)
                    proj_block.append(f"\thost_outside({struct});")
                    proj_block.append("}")
                    proj_block.append("")
                    if struct in held_records or struct in memory.HELD_RECORDS:
                        continue    # (its holder's)
                    proj_block.append(f"/* a struct {struct}'s host part made again from its bytes, after a clear of them "
                                      "(memory.ROM_FIELD_SYNCS) */")
                    proj_block.append(f"void {struct}_sync(const struct {struct} *{struct})")
                    proj_block.append("{")
                    proj_block.append(f"\t{struct}_unproject({struct}, {struct}_host({struct}));")
                    proj_block.append("}")
                    proj_block.append("")
                proj += proj_block
            if rom_fields or record_fields:
                proj_block = [
                    "/* the host part of the record at an address made again from its bytes, after a clear of them by address",
                    "   (memory.ROM_FIELD_SYNCS) */",
                    "void host_sync_at(uint32_t address)",
                    "{",
                ]
                if record_fields:
                    proj_block.append("\tconst void *place = ram(address);")
                    proj_block.append("")
                    for struct in record_structs:
                        for text in record_places[struct]:
                            name = text.partition("->")[2].replace(".", "_")
                            proj_block.append(f"\tif (place == &{text})")
                            proj_block.append("\t{")
                            proj_block.append(f"\t\t{struct}_unproject(&{text}, &{memory.HOST}->{name});")
                            proj_block.append("\t\treturn;")
                            proj_block.append("\t}")
                    if rom_fields:
                        proj_block.append("\tobject_sync((const struct object *)place);")
                    else:
                        proj_block.append("\tboard_outside(address);")
                else:
                    proj_block.append("\tobject_sync((const struct object *)ram(address));")
                proj_block.append("}")
                proj_block.append("")
                proj += proj_block
            object_project_lines = []
            object_unproject_lines = []
            if rom_fields:
                for text, loops in object_places:
                    if loops:
                        base = text.split("[")[0]
                        name = base.partition("->")[2].replace(".", "_")
                        object_project_lines.append(f"\tfor (size_t index = 0; index < 0x{loops[0]:X}; index++)")
                        object_project_lines.append(f"\t\tobject_project(&{text}, &{memory.HOST}->{name}[index]);")
                        object_unproject_lines.append(f"\tfor (size_t index = 0; index < 0x{loops[0]:X}; index++)")
                        object_unproject_lines.append(f"\t\tobject_unproject(&{text}, &{memory.HOST}->{name}[index]);")
                    else:
                        name = text.partition("->")[2].replace(".", "_")
                        if text in spares:
                            object_project_lines.append(f"\tspare_object_project(&{text}, &{memory.HOST}->{name});")
                            object_unproject_lines.append(f"\tmemset(&{memory.HOST}->{name}, 0, sizeof {memory.HOST}->{name});")
                            continue
                        object_project_lines.append(f"\tobject_project(&{text}, &{memory.HOST}->{name});")
                        object_unproject_lines.append(f"\tobject_unproject(&{text}, &{memory.HOST}->{name});")
            for struct, its_places in sorted(queue_places.items()):
                for text, count in its_places:
                    host = f"{memory.HOST}->{text.partition('->')[2].replace('.', '_')}"
                    # (its bytes are the original's already: only the way back)
                    object_unproject_lines += [f"\tfor (size_t index = 0; index < 0x{count:X}; index++)",
                                               f"\t\t{struct}_unproject(&{text}[index], &{host}[index]);"]
            for struct in record_structs:
                for text in record_places[struct]:
                    name = text.partition("->")[2].replace(".", "_")
                    object_project_lines.append(f"\t{struct}_project(&{text}, &{memory.HOST}->{name});")
                    object_unproject_lines.append(f"\t{struct}_unproject(&{text}, &{memory.HOST}->{name});")
            for name, _address, _ctype, bias, kind in global_fields:
                # (a variable's link: into its bytes, and back; one that holds a number at times keeps it)
                host = f"{memory.HOST}->{name}"
                if ("global", name) in emitter.mixed_links:
                    # (the link's or the board's pointer, the one set; the bytes say which, back)
                    number, linked = emitter.mixed_links[("global", name)]
                    start, member, _kind, _count = memory.board_array_block(linked)
                    array = f"{memory.block_owner(start)}->{member}"
                    object_project_lines += [f"\tif ({host} != NULL)",
                                             f"\t\t{memory.STATE}->{name} = rom_address({host}, {bias}u);",
                                             f"\telse if ({memory.HOST}->{number} != NULL)",
                                             f"\t\t{memory.STATE}->{name} = address_of({memory.HOST}->{number});"]
                    object_unproject_lines.append(f"\t{memory.HOST}->{number} = board_array_link("
                                                  f"{memory.STATE}->{name}, {array}, sizeof {array});")
                elif ("global", name) in emitter.rom_mixed:
                    object_project_lines.append(f"\tif ({host} != NULL)")
                    object_project_lines.append(f"\t\t{memory.STATE}->{name} = rom_address({host}, {bias}u);")
                else:
                    object_project_lines.append(f"\t{memory.STATE}->{name} = rom_link_address({host}, "
                                                f"{memory.STATE}->{name}, {bias}u);")
                object_unproject_lines.append(f"\t{host} = {linked_text('rom_link', kind, f'{memory.STATE}->{name}', bias)};")
            proj += named.host_projection()
            proj.append("")

            def device_lines(function):
                """C lines converting the state's fields of memory.DEVICE_FIELDS through 'function': the records',
                then the objects', by their families (their handlers' numbers)."""
                lines = conversions(function, [entry for (owner, _offset), entry in emitter.device_fields.items()
                                               if owner in emitter.layouts.names and owner != "object"
                                               and owner not in memory.ROM_LINK_RECORDS])
                if any(owner.startswith("object.") for owner, _offset in emitter.device_fields):
                    for text, loops in object_places:
                        if loops:
                            lines.append(f"\tfor (size_t index = 0; index < 0x{loops[0]:X}; index++)")
                            lines.append(f"\t\tobject_devices(&{text}, {function});")
                        else:
                            lines.append(f"\tobject_devices(&{text}, {function});")
                return lines
            for index, line in enumerate(proj):
                if line == f"void {memory.HOST}_project(void)":
                    end = index
                    while proj[end] != "}":
                        end += 1
                    if rom_fields or record_fields:
                        proj[end:end] = object_project_lines + device_lines("device_field_address") \
                            + conversions("function_address")
                    else:
                        proj[end:end] = device_lines("device_field_address") + conversions("function_address")
                    break
            for index, line in enumerate(proj):
                if line == f"void {memory.HOST}_unproject(void)":
                    start = index
                    while proj[start] != "{":
                        start += 1
                    if rom_fields or record_fields:
                        proj[start + 1:start + 1] = conversions("address_function") \
                            + device_lines("device_field_place") + object_unproject_lines
                    else:
                        proj[start + 1:start + 1] = conversions("address_function") + device_lines("device_field_place")
                    break
        # (the accessors after the rest, which ends with an empty line as they do)
        if memory.BOARD_ARRAY_NUMBERS:    # (the arrays table.c names by number, their addresses: step 9 v9c)
            for member in sorted(set(memory.board_array_named()) - memory.board_array_numbers_used):
                raise SystemExit(f"BOARD_ARRAY_NUMBERS: table.c names no address of {member}")
            proj += board_array_bounds()
        for entry in sorted(memory.CODE_ACCESSORS):
            struct, member = entry.split(".", 1)
            if memory.CODE_STATE:
                proj += code_state.accessors(struct, member,
                                             natural_layout.SETTING if memory.CODE_STATE_APART else None)
                if entry in memory.CODE_STATE_OFFSET_SETTERS:
                    proj += code_state.offset_accessors(struct, member)
                continue
            proj += [f"/* the function a struct {struct}'s {member} leads to: its number, from the original's address, which the",
                     "   bytes hold (they are a family's too, at other times) */",
                     f"uint32_t {struct}_{member}(const struct {struct} *{struct})", "{",
                     f"\treturn function_number({struct}->{member});", "}", "",
                     f"void {struct}_set_{member}(struct {struct} *{struct}, uint32_t function)", "{",
                     f"\t{struct}->{member} = function_address(function);", "}", ""]
        if memory.STATE_HOST_ORDER:    # (the big-endian declarations of ram.h, and where they are, for the runtime)
            if memory.STATE_PIECE_ARRAYS:
                named_state.declare(out_dir / "ram.h", memory.STATE, memory.WORK_RAM[0], memory.STATE_PIECE_ARRAYS)
            if memory.STATE_BLOCK_ARRAYS:
                named_state.declare_blocks(out_dir / "ram.h", memory.STATE, memory.WORK_RAM[0],
                                           memory.STATE_BLOCK_ARRAYS)
            ram_text = (out_dir / "ram.h").read_text(encoding="ascii")
            # (their parts are turned as the structure each is the start of)
            turned_as = {record: of for _, record, of, *_ in memory.STATE_PIECE_ARRAYS}
            part_blocks = []
            for _member, _record, parts, offset, stride, count in memory.STATE_BLOCK_ARRAYS:
                header = host_order.Header(ram_text)
                for number in range(count):
                    at = offset + number * stride
                    for _part, struct, many in parts:
                        width = header.type_size(f"struct {struct}")
                        part_blocks.append((turned_as.get(struct, struct), at, width, many))
                        at += width * many
            proj += host_order.apply(out_dir / "ram.h", memory.STATE_HOST_ORDER, memory.STATE, memory.WORK_RAM[0],
                                     split=memory.STATE_HOST_SPLIT, reports_dir=REPORTS,
                                     blocks=(*memory.STATE_HOST_BLOCKS, *part_blocks),
                                     pieces={record: of for _, record, of, *_ in memory.STATE_PIECE_ARRAYS})
            state_overlays.check(texts, ram_text, memory.STATE_OVERLAYS, memory.STATE_HOST_SPLIT, reports_dir=REPORTS,
                                 gone=frozenset(memory.STATE_CURSORS) | frozenset(memory.STATE_PLACES)
                                 | frozenset(memory.STATE_OBJECTS) | frozenset(memory.STATE_RECORDS)
                                 | frozenset(memory.STATE_COPIES)
                                 | frozenset(memory.STATE_WRITERS) | memory.LAST_GONE
                                 # (what the source rewrite's late rules took out of the C)
                                 | getattr(memory.SOURCE_REWRITE, "OVERLAYS_GONE", frozenset()),
                                 unions=memory.STATE_RECORD_UNIONS,
                                 accessors=(out_dir / "game.h").read_text(encoding="ascii"))
            if memory.STATE_NATURAL_LAYOUT:
                proj += natural_layout.apply(out_dir, sorted(memory.STATE_HOST_ORDER), memory.STATE,
                                             {record: of for _, record, of, *_ in memory.STATE_PIECE_ARRAYS},
                                             memory.STATE_OVERLAYS, memory.STATE_SAME_LAYOUT,
                                             memory.STATE_NATURAL_HOLDS,
                                             [record for _, record, *_ in memory.STATE_BLOCK_ARRAYS],
                                             reports_dir=REPORTS, links=memory.STATE_LINK_POINTERS,
                                             apart={entry.split(".")[0]: tuple(sorted(
                                                        other.split(".")[1] for other in memory.CODE_ACCESSORS
                                                        if other.split(".")[0] == entry.split(".")[0]))
                                                    for entry in (memory.CODE_ACCESSORS
                                                                  if memory.CODE_STATE_APART else ())})
                if memory.STATE_LINK_POINTERS:
                    natural_layout.hook_world(proj)
            named = disassemble.load_names(SYMBOLS)
            tables = {name: address for address, (name, _) in [*named.tables.items(), *named.record_tables.items()]}
            state_owners.check(texts, (out_dir / "ram.h").read_text(encoding="ascii"), memory.STATE,
                               memory.STATE_HOST_ORDER - {memory.STATE} | {record for _, record, *_
                                                                            in memory.STATE_PIECE_ARRAYS},
                               tables, program.image, memory.WORK_RAM, memory.STATE_ADDRESS_BLOCKS,
                               natural_layout.LAST.get("state"), reports_dir=REPORTS)
        read_tables.check_unread(unread_tables, proj + order_lines)
        (out_dir / "projection.c").write_text("\n".join(proj + order_lines + [""] * bool(order_lines and order_lines[-1]))
                                              + "\n", encoding="ascii")
    if memory.SOURCE_REWRITE:    # (after every .c is written: it reads them to know which #defines of ram.h are named)
        memory.SOURCE_REWRITE.clean_ram(out_dir)
        stage("the rules over the written C")
    if memory.RESULT_PARAMS:    # (after clean_ram: its rules match the functions before their results are taken out)
        if task_start_code:
            raise SystemExit("RESULT_PARAMS: the tasks' starts call functions it does not rewrite")
        runtime = set()    # (what the runtime's C names stays as it is)
        for path in sorted((ROOT / "runtime").rglob("*.[ch]")):
            code = re.sub(r"/\*.*?\*/|//[^\n]*", "", path.read_text(encoding="ascii", errors="replace"), flags=re.S)
            runtime |= set(re.findall(r"\b[A-Za-z_]\w*\b", code))
        hooks = allocations.Hooks(memory, out_dir / "ram.h", ROOT / "runtime", REPORTS) if memory.ALLOCATION_FORMS else None
        if os.environ.get('P100_DUMP'):    # P100TEMP
            import shutil, pickle    # P100TEMP
            shutil.copytree(out_dir, os.environ['P100_DUMP'] + '/pre', dirs_exist_ok=True)    # P100TEMP
            pickle.dump(runtime, open(os.environ['P100_DUMP'] + '/runtime.pkl', 'wb'))    # P100TEMP
        counts = result_params.rewrite_written(out_dir, runtime, memory.RESULT_FROZEN, memory.RESULT_UNREAD,
                                               keep=("sound",), seconds=disassemble.load_names(SYMBOLS).seconds,
                                               pointers=memory.POINTER_RESULTS,
                                               allocators=memory.RESULT_ALLOCATORS if hooks else None, hooks=hooks)
        print("results:    " + ", ".join(f"{what} {count}" for what, count in sorted(counts.items())))
        stage("results")
    if memory.SIGNATURE_RULES:    # (the parameters that only carried a register, out of the written C)
        memory.SIGNATURE_RULES.apply(out_dir)
        stage("signature rules")
    for rules in memory.AFTER_SIGNATURES:
        rules(out_dir)
        stage(f"after signatures: {rules.__module__}")
    if memory.DATA_CURSORS:    # (again, now that no leftover joins what only walks the data to numbers)
        late = result_params.Written(out_dir, ("sound",), seconds=disassemble.load_names(SYMBOLS).seconds, entries={names[entry]: entry for _, _, part in game_files(entries)
                                                       for entry in part})
        written = {entry: late.texts[entry] for _, _, part in game_files(entries) for entry in part
                   if entry in late.texts}
        header_text, counts, _left = data_cursors.rewrite(
            written, casts, set(labels), wrapped, kept, late.header,
            REPORTS / "data_cursor_groups_2.txt", sites=memory.DATA_CURSOR_SITES, places=memory.DATA_CURSOR_PLACES,
            bounds=kept | memory.DATA_CURSOR_BOUNDS if memory.DATA_CURSOR_SITES else frozenset(),
            numbers=memory.DATA_CURSOR_NUMBERS, outputs=memory.DATA_CURSOR_OUTPUTS)
        late.texts.update(written)
        print(f"cursors 2:  {counts['variables']} variables, {counts['parameters']} parameters, "
              f"{counts['numbers at a call']} calls of numbers")
        left_alone = {entry for _, _, part in game_files(entries) for entry in part if names.get(entry) in kept}
        print(f"copies:     {field_accessors.copies(late.texts, labels, left_alone)} out of the data by its table")
        print(f"places:     {field_accessors.places(late.texts, memory.ROM_PLACES, memory.ROM_ACCESSORS)} comparisons")
        if memory.ROM_POINTED:
            print(f"pointed:    {field_accessors.pointed(late.texts, labels, left_alone)} pointers by their table")
        if memory.STATE_CURSORS:    # (again: the leftovers that are results now are the functions' own locals)
            print(f"state 2:    {state_pointers(late.texts)['variables']} pointers over its arrays")
        if memory.TYPED_REWRITES:    # (on the functions' text as it is now, game.h's prototypes with them)
            late.header = header_text
            print(f"typed:      {last_rewrites.apply(late, names, memory.TYPED_REWRITES)} places by TYPED_REWRITES")
            header_text = late.header
        if memory.RECORD_POINTER_CASTS:
            print(f"casts:      {last_rewrites.record_casts(late.texts)} places of the data to their record's pointer")
        more = [item for item in field_accessors.added(late.texts, labels, loaded_names) if item not in accessor_tables]
        if more:    # (named only now: declared, and the registry of table.c written again with them)
            end = header_text.rindex("\n#endif")
            header_text = header_text[:end] + "\n" + "\n".join(f"extern const void *{name}_data;"
                                                               for _, name in more) + header_text[end:]
            accessor_tables += more
        late.header = header_text
        late.save()
        if more:
            known_then, loaded_then, named_then = registry_of
            every = sorted(loaded_then + more)
            made = "\n".join(memory.table_registry(every, 6)) + "\n\n"
            if memory.DATA_LAYOUT:
                made += data_layout.generate(known_then, named_then, every)
            table_text = (out_dir / "table.c").read_text(encoding="ascii")
            if table_text.count(registry) != 1:
                raise SystemExit("DATA_CURSORS: table.c's registry of the tables is not as it was written")
            (out_dir / "table.c").write_text(table_text.replace(registry, made), encoding="ascii")
    if memory.DATA_CURSORS:    # (the callers left as they are call twins that take numbers; then every call is checked)
        late = result_params.Written(out_dir, ("sound",), seconds=disassemble.load_names(SYMBOLS).seconds, entries={names[entry]: entry for _, _, part in game_files(entries)
                                                       for entry in part})
        header_text = late.header
        kept_files = [entry for path, _, part in game_files(entries)
                      if Path(path).name in memory.DATA_CURSORS_KEPT for entry in part]
        frozen = sorted({entry for _, _, part in game_files(entries) for entry in part
                         if names.get(entry) in memory.OBJECT_UNTYPED} | set(kept_files))
        header_text, frozen_count = data_cursors.frozen_calls(late.texts, frozen, names, header_text)
        late.header = header_text
        print(f"frozen:     {frozen_count} calls by the number")
        stage("frozen calls")
        wrong = data_cursors.check_calls({entry: late.texts[entry] for _, _, part in game_files(entries) for entry in part
                   if entry in late.texts},
                                         header_text)
        if wrong:
            raise SystemExit("DATA_CURSORS: calls that hand another kind:\n  " + "\n  ".join(wrong))
        late.save()
    if memory.C_WIDTHS is not None:    # (last: it reads the C as written, with the headers that type it)
        counts = c_widths.rewrite(out_dir, [ROOT / "runtime" / "include"], **memory.C_WIDTHS)
        print("widths:     " + ", ".join(f"{what} {count}" for what, count in counts.items()))
        stage("widths")
    if memory.C_OUT_PARAMS is not None:    # (after the widths: it moves the locals they typed)
        counts = c_outparams.rewrite(out_dir, **memory.C_OUT_PARAMS)
        print("out params: " + ", ".join(f"{count} {what}" for what, count in counts.items()))
        stage("out params")
    if memory.C_DEMAND is not None:    # (then the widths again: fewer bits read, fewer casts)
        counts = c_demand.rewrite(out_dir, [ROOT / "runtime" / "include"], **memory.C_DEMAND)
        print("demand:     " + ", ".join(f"{what} {count}" for what, count in counts.items()))
        stage("demand")
        if memory.C_WIDTHS is not None:
            counts = c_widths.rewrite(out_dir, [ROOT / "runtime" / "include"], **memory.C_WIDTHS)
            print("widths:     " + ", ".join(f"{what} {count}" for what, count in counts.items()))
            stage("widths again")
    if memory.C_IDIOMS is not None:
        counts = c_idioms.rewrite(out_dir, [ROOT / "runtime" / "include"], **memory.C_IDIOMS)
        print("idioms:     " + ", ".join(f"{what} {count}" for what, count in counts.items()))
        stage("idioms")
    if memory.C_PAIRS is not None:
        counts = c_pairs.rewrite(out_dir, memory.C_PAIRS)
        print("pairs:      " + ", ".join(f"{what} {count}" for what, count in sorted(counts.items())))
        stage("pairs")
    if memory.C_RANGES is not None:
        counts = c_ranges.rewrite(out_dir, [ROOT / "runtime" / "include"], **memory.C_RANGES)
        print("ranges:     " + ", ".join(f"{what} {count}" for what, count in counts.items()))
        stage("ranges")
    if memory.LINK_TESTS:    # (after every pass on the written .c)
        unwritten = set(check_locals.check(out_dir))
        counts = link_tests.rewrite(out_dir)
        print("links:      " + ", ".join(f"{what} {count}" for what, count in sorted(counts.items())))
    if memory.STATE_LINK_POINTERS:    # (after link_tests.py: it reads the accessors' forms)
        counts = link_tests.pointers(out_dir, memory.STATE_LINK_POINTERS, memory.STATE, memory.STATE_LINK_NUMBERS)
        print("pointers:   " + ", ".join(f"{what} {count}" for what, count in sorted(counts.items())))
    if memory.DEAD_ARGUMENTS:
        counts = dead_arguments.rewrite(out_dir, memory.DEAD_ARGUMENTS)
        print("dead:       " + ", ".join(f"{what} {count}" for what, count in sorted(counts.items())))
    if memory.LINK_TESTS:    # (a local the passes above leave read and never written is a mistake of theirs)
        left = sorted(set(check_locals.check(out_dir)) - unwritten)
        if left:
            raise SystemExit(f"LINK_TESTS: locals left read and never written: {left}")
        print(f"locals:     0 left read and never written by the link passes, {len(unwritten)} before them")
        stage("links")
    if memory.C_SIGNS is not None:    # (after every pass that types by the headers: it may change them)
        counts = c_signs.rewrite(out_dir, [ROOT / "runtime" / "include"], **memory.C_SIGNS)
        print("signs:      " + ", ".join(f"{what} {count}" for what, count in counts.items()))
        stage("signs")
        if memory.C_WIDTHS is not None:
            counts = c_widths.rewrite(out_dir, [ROOT / "runtime" / "include"], **memory.C_WIDTHS)
            print("widths:     " + ", ".join(f"{what} {count}" for what, count in counts.items()))
            stage("widths after signs")
    if memory.RESULT_PARAMS:    # (last: every pass that changes a signature has run)
        print(f"inline:     {result_params.check_inline(out_dir)} calls in game.h's functions hand what is taken")
        stage("inline")
    if memory.TREE_PASSES:    # (tools/passes: each reads and writes the finished tree; tools/run_passes.py runs them alone)
        for name, counts in memory.TREE_PASSES(out_dir):
            print(f"pass {name}: " + ", ".join(f"{what} {count}" for what, count in counts.items()))
            stage(f"pass {name}")
    branches = sum(isinstance(block.end, ir.Branch) for function in built.values() for block in function.blocks.values())
    gotos = sum(text.count("goto ") for text in texts.values())
    with_gotos = sum(1 for text in texts.values() if "goto " in text)
    print(f"gotos:      {gotos}, in {with_gotos} functions")
    # the reports of the game's source go beside the build; those of another copy, with it
    reports = REPORTS if out_dir.resolve() == (ROOT / "src").resolve() else out_dir
    reports.mkdir(parents=True, exist_ok=True)
    write_index(reports, program, built, flow, names, texts, entries)
    # (only those the C kept says: a way of writing a function that was tried and dropped may have said others)
    kept = {names.get(entry, ""): text for entry, text in texts.items()}
    raw = []
    for address, users in sorted(emitter.raw_addresses.items()):
        found = sorted(user for user in users if re.search(rf"\b0x0*{address:X}u", kept.get(user, "")))
        if found:
            raw.append(f"{address:06X}  {' '.join(found)}")
    (reports / "unnamed_addresses.txt").write_text(
        "# ROM addresses the C uses as values that symbols.txt does not name (table or data lines), and the\n"
        "# functions that use them\n" + "\n".join(raw) + "\n", encoding="ascii")
    print(f"unnamed:    {len(raw)} ROM addresses used as values")
    print(f"functions:  {len(entries)} in {out_dir}")
    print(f"statements: {left} ({removed} dead ones removed)")
    print(f"branches:   {branches}, {flow.conditions_recovered} of them now compare values instead of flags")
    print(f"code table: {len(rows)} addresses ({len(wrappers)} through wrappers)")
    if memory.NARROW_RMW:
        for path in out_dir.rglob("*.c"):
            if "sound" not in path.relative_to(out_dir).parts:
                text = path.read_text(encoding="ascii")
                narrowed = narrow_rmw(text, memory.NARROW_RMW_BITS)
                if narrowed != text:
                    path.write_text(narrowed, encoding="ascii", newline="\r\n")
    missed = []
    for name, pattern, replacement in memory.FINAL_REWRITES:
        path = out_dir / name
        text, found = re.subn(pattern, replacement, path.read_text(encoding="ascii"))
        if not found:
            missed.append(f"  {name}: nothing is {pattern}")
        path.write_text(text, encoding="ascii", newline="\r\n")
    if missed:
        raise SystemExit("FINAL_REWRITES:\n" + "\n".join(missed))
    return 0


def write_variables(path, writers, names, texts):
    """Every local variable of the C, by function: its name and where its values come from ("entry", or
    the address of an instruction that writes it, and the register or the instruction's temporary)."""
    lines = ["# FUNCTION  C NAME  WHERE:VALUE[:HOW] ...: the local variables of the decompiled C and the instructions",
             "# that write them, as symbols.txt's \"local FUNCTION WHERE VALUE NAME\" lines name them; HOW is call",
             "# for what a call hands back, effect for what a string move or a division leaves"]
    for entry, writer in sorted(writers.items()):
        text = texts.get(entry, "")
        for name, sites in sorted(writer.variable_sites().items()):
            if not re.search(rf"\b{re.escape(name)}\b", text):
                continue
            spots = " ".join(f"{spot if spot == 'entry' else format(spot, '06X')}:{value}"
                             + (f":{how}" if how in ("call", "effect") else "")
                             for spot, value, how in sorted(set(sites), key=lambda site: (str(site[0]), site[1])))
            lines.append(f"{names[entry]}  {name}  {spots}")
    Path(path).write_text("\n".join(lines) + "\n", encoding="ascii")


def host_synced(text, name):
    """A function that reaches memory by its address (memory.HOST_SYNCED), with the game's variables the C keeps in
    the host's memory in the work RAM while it runs (HOST_ram_begin, HOST_ram_end: the runtime's)."""
    lines = text.split("\n")
    out = []
    started = False
    for number, line in enumerate(lines):
        stripped = line.strip()
        if started and re.match(r"return\b", stripped):
            before = next((earlier for earlier in reversed(lines[:number]) if earlier.strip()), "")
            if before.rstrip().endswith(")") and not before.rstrip().endswith(("{", ";")):
                raise SystemExit(f"{name}: a return under an if with no braces, which HOST_unproject would leave out")
            out.append(line[:len(line) - len(line.lstrip())] + f"{memory.HOST}_ram_end();")
        out.append(line)
        if not started and line == "{":
            out.append(f"\t{memory.HOST}_ram_begin();")
            started = True
    last = max(number for number, line in enumerate(out) if line == "}")
    before = next(line for line in reversed(out[:last]) if line.strip())
    if not re.match(r"\treturn\b", before):
        out.insert(last, f"\t{memory.HOST}_ram_end();")
    return "\n".join(out)


def host_synced_walks(text, name, starts):
    """The loops of a function that walk memory by its address over the places of the variables the C keeps in the
    host's memory (memory.HOST_SYNCED_WALKS: the statements that start them), each bracketed by HOST_ram_begin and
    HOST_ram_end: the do ... while that follows the statement at its depth, with only assignments between."""
    lines = text.split("\n")
    for start in starts:
        places = [number for number, line in enumerate(lines) if line.strip() == start + ";"]
        if not places:
            raise SystemExit(f"{name}: HOST_SYNCED_WALKS: no statement '{start};' in its C")
        for place in reversed(places):
            indent = lines[place][:len(lines[place]) - len(lines[place].lstrip())]
            loop = place + 1
            while loop < len(lines) and lines[loop] != indent + "do":
                if not re.match(rf"{indent}\w+ = [^;]+;$", lines[loop]):
                    raise SystemExit(f"{name}: HOST_SYNCED_WALKS: '{start};' is not followed by its loop")
                loop += 1
            end = next((number for number in range(loop + 1, len(lines))
                        if lines[number].startswith(indent + "} while (")), None)
            if loop == len(lines) or end is None:
                raise SystemExit(f"{name}: HOST_SYNCED_WALKS: '{start};' is not followed by its loop")
            lines.insert(end + 1, f"{indent}{memory.HOST}_ram_end();")
            lines.insert(loop, f"{indent}{memory.HOST}_ram_begin();")
    return "\n".join(lines)


def v70_order_walk(text, name, struct, place, pointer):
    """A function that walks a structure of memory.V70_ORDER_WALKS by halfwords: its reads and stores of POINTER[0]
    as the halfwords the V70 holds there (STRUCT_halfword, STRUCT_set_halfword)."""
    p = re.escape(pointer)
    stores = re.compile(rf"^(\t+){p}\[0\] = (.+);$", re.M)
    text, stored = stores.subn(lambda found: f"{found.group(1)}{struct}_set_halfword(&{place}, {pointer}, "
                               f"{found.group(2)});", text)
    text, read = re.subn(rf"\b{p}\[0\]", f"{struct}_halfword(&{place}, {pointer})", text)
    if not stored + read or re.search(rf"\b{p}\[[^0]", text):
        raise SystemExit(f"{name}: V70_ORDER_WALKS: {pointer} is not read or stored as {pointer}[0] alone")
    return text.replace(f"\tuint16_t *{pointer} = NULL;", f"\tconst uint16_t *{pointer} = NULL;") \
        if not stored else text


def v70_order_index(text, name, struct, place, pointer, index):
    """A walk of memory.V70_ORDER_INDEXES: from where POINTER is made from the structure's place on, the halfwords'
    number INDEX (from 0, INDEX++ its step) where the walk keeps a pointer, its reads and stores of POINTER[0]
    STRUCT_halfword(&PLACE, INDEX) and STRUCT_set_halfword(&PLACE, INDEX, value); POINTER's declaration goes where
    nothing else uses it."""
    p, i = re.escape(pointer), re.escape(index)
    if re.search(rf"\b{i}\b", text):
        raise SystemExit(f"{name}: V70_ORDER_INDEXES: the function has a {index} already")
    made = list(re.finditer(rf"^(\t+){p} = pointer_to\(address_of\(&{re.escape(place)}\)\);$", text, re.M))
    if len(made) != 1:
        raise SystemExit(f"{name}: V70_ORDER_INDEXES: {pointer} is not made from {place}'s place once")
    head, tail = text[:made[0].start()], text[made[0].end():]
    if re.search(rf"\b{p}\[", head):
        raise SystemExit(f"{name}: V70_ORDER_INDEXES: {pointer} walks the structure before it is made from its place")
    tail, stored = re.subn(rf"^(\t+){p}\[0\] = (.+);$", lambda found: f"{found.group(1)}{struct}_set_halfword("
                           f"&{place}, {index}, {found.group(2)});", tail, flags=re.M)
    tail, read = re.subn(rf"\b{p}\[0\]", f"{struct}_halfword(&{place}, {index})", tail)
    tail, steps = re.subn(rf"^(\t+){p}\+\+;$", lambda found: f"{found.group(1)}{index}++;", tail, flags=re.M)
    if not stored + read or not steps or re.search(rf"\b{p}\b", tail):
        raise SystemExit(f"{name}: V70_ORDER_INDEXES: {pointer} is used otherwise than {pointer}[0] and {pointer}++ "
                         f"after it is made from {place}'s place")
    text = f"{head}{made[0].group(1)}{index} = 0u;{tail}"
    numbers = re.search(r"^\tuint32_t (\w+ = 0(?:, \w+ = 0)*);$", text, re.M)
    if numbers is not None:
        names = sorted([*numbers.group(1).split(", "), f"{index} = 0"])
        text = text[:numbers.start(1)] + ", ".join(names) + text[numbers.end(1):]
    else:
        opening = text.index("\n{\n") + 3
        text = f"{text[:opening]}\tuint32_t {index} = 0;\n{text[opening:]}"
    opening = text.index("\n{\n") + 3
    head, body = text[:opening], text[opening:]
    if len(re.findall(rf"\b{p}\b", body)) == 1:
        body, alone = re.subn(rf"^\t(?:const )?uint16_t \*{p} = NULL;\n", "", body, flags=re.M)
        if not alone:
            body = re.sub(rf", \*{p} = NULL\b|\*{p} = NULL, ", "", body)
        if re.search(rf"\b{p}\b", body):
            raise SystemExit(f"{name}: V70_ORDER_INDEXES: {pointer}'s declaration is not one this takes away")
    else:
        body = body.replace(f"\tuint16_t *{pointer} = NULL;", f"\tconst uint16_t *{pointer} = NULL;")
    return head + body


def v70_order_form(text, name, struct, pointer, count):
    """The second form of a function of memory.V70_ORDER_FORMS: FUNCTION_STRUCT(record, ...) makes the bytes POINTER
    points to in the structure, COUNT of them, as the V70 holds them (STRUCT_byte), and hands them to the function."""
    head = re.search(rf"^(\w[\w ]*?\**) ?\b{name}\((.*)\)$", text, re.M)
    if head is None:
        raise SystemExit(f"{name}: V70_ORDER_FORMS: no definition in its C")
    parameters = [each.strip() for each in head.group(2).split(",")]
    if not any(re.fullmatch(rf"const (?:void|uint8_t) \*{re.escape(pointer)}", each) for each in parameters):
        raise SystemExit(f"{name}: V70_ORDER_FORMS: no parameter {pointer} that points to bytes it only reads")
    if not any(re.fullmatch(rf"uint\d+_t {re.escape(count)}", each) for each in parameters):
        raise SystemExit(f"{name}: V70_ORDER_FORMS: no parameter {count} that counts")
    arguments = ", ".join("image" if each.endswith(f"*{pointer}") else each.split()[-1].lstrip("*")
                          for each in parameters)
    return "\n".join([
        f"/* {name} over a struct {struct} (the state's 'record'): its bytes as the V70 holds them",
        f"   ({struct}_byte), the same as the host's on a little-endian processor */",
        f"{head.group(1)} {name}_{struct}(const struct {struct} *record, {head.group(2)})", "{",
        "\tuint8_t image[sizeof *record];",
        f"\tconst uint8_t *place = {pointer};", "",
        f"\tfor (uint32_t index = 0u; index < {count}; index++)",
        f"\t\timage[index] = {struct}_byte(record, place + index);",
        f"\treturn {name}({arguments});", "}", ""])


def order_texts(texts, names):
    """memory.V70_ORDER_WALKS and V70_ORDER_FORMS over the functions' C: the walks' halfwords, the second forms
    (after the function they are a form of), and the calls to them."""
    by_name = {names.get(entry): entry for entry in texts}
    for function in memory.V70_ORDER_INDEXES:
        if not any(function in walks for _, walks in memory.V70_ORDER_WALKS.values()):
            raise SystemExit(f"V70_ORDER_INDEXES: {function} is no walk of V70_ORDER_WALKS")
    for struct, (place, walks) in memory.V70_ORDER_WALKS.items():
        indexed = [function in memory.V70_ORDER_INDEXES for function in walks]
        if any(indexed) and not all(indexed):
            raise SystemExit(f"V70_ORDER_INDEXES: only some of struct {struct}'s walks are by number")
        for function, pointer in walks.items():
            if function not in by_name:
                raise SystemExit(f"V70_ORDER_WALKS: no function {function}")
            entry = by_name[function]
            if function in memory.V70_ORDER_INDEXES:
                texts[entry] = v70_order_index(texts[entry], function, struct, place, pointer,
                                               memory.V70_ORDER_INDEXES[function])
            else:
                texts[entry] = v70_order_walk(texts[entry], function, struct, place, pointer)
    for function, (struct, pointer, count, callers) in memory.V70_ORDER_FORMS.items():
        if struct not in memory.V70_ORDER_WALKS:
            raise SystemExit(f"V70_ORDER_FORMS: {function}: struct {struct} is not one of V70_ORDER_WALKS")
        place = memory.V70_ORDER_WALKS[struct][0]
        entry = by_name.get(function)
        if entry is None:
            raise SystemExit(f"V70_ORDER_FORMS: no function {function}")
        texts[entry] = texts[entry].rstrip("\n") + "\n\n" + v70_order_form(texts[entry], function, struct, pointer, count)
        for caller in callers:
            if caller not in by_name:
                raise SystemExit(f"V70_ORDER_FORMS: {function}: no function {caller}")
            text, calls = re.subn(rf"\b{function}\(", f"{function}_{struct}(&{place}, ", texts[by_name[caller]])
            if not calls:
                raise SystemExit(f"V70_ORDER_FORMS: {caller} has no call to {function}")
            texts[by_name[caller]] = text


def v70_order_accessors(layouts, struct):
    """projection.c's C for a structure of memory.V70_ORDER_WALKS and the structures inside it: the halfword at
    an even offset as the V70 holds it, made of the fields there, and its store, by offset (static), and the
    entries by place for the C (STRUCT_halfword, STRUCT_set_halfword, STRUCT_byte). Their prototypes, and the
    lines. A field of more than two bytes is reached by its halves only when it starts at an even offset."""
    if struct not in pointers.STRUCTS:
        raise SystemExit(f"V70_ORDER_WALKS: no struct {struct}")
    lines, done = [], set()

    def pieces(kind):
        """(offset, extent, C member, element bytes, signed) of each field and element, and the pads."""
        size = pointers.STRUCTS[kind]
        found = []
        for start, bits in sorted(layouts.fields.get(kind, {}).items()):
            count = layouts.array_count(kind, start) or 1
            name = layouts.names[kind][start]
            width = bits // 8
            for element in range(count):
                member = name + (f"[{element}]" if layouts.array_count(kind, start) else "")
                found.append((start + element * width, width, member, layouts.signed.get(kind, {}).get(start, False)))
        taken = [False] * size
        for start, width, _, _ in found:
            for offset in range(start, start + width):
                taken[offset] = True
        for start, (_, inner, count) in layouts.nested.get(kind, {}).items():
            for offset in range(start, start + pointers.STRUCTS[inner] * count):
                taken[offset] = True
        offset = 0
        while offset < size:
            if taken[offset]:
                offset += 1
                continue
            gap = offset
            while offset < size and not taken[offset]:
                found.append((offset, 1, f"pad_{gap:02X}[{offset - gap}]", False))
                offset += 1
        return {start: (width, member, signed) for start, width, member, signed in found}

    def emit(kind):
        if kind in done:
            return
        done.add(kind)
        size = pointers.STRUCTS[kind]
        nested = layouts.nested.get(kind, {})
        for _, (_, inner, _) in nested.items():
            emit(inner)
        fields = pieces(kind)
        reads, stores = [], []

        def byte(offset):
            for start, (width, member, signed) in fields.items():
                if start <= offset < start + width:
                    shift = (offset - start) * 8
                    value = f"record->{member}"
                    if width == 1:
                        return f"({value} & 0xFFu)" if signed else value, f"record->{member} = "
                    return value, None
            raise SystemExit(f"V70_ORDER_WALKS: struct {kind} has no field or pad at {offset:X}")

        offset = 0
        while offset < size:
            inside = next(((start, name, inner, count) for start, (name, inner, count) in nested.items()
                           if start <= offset < start + pointers.STRUCTS[inner] * count), None)
            if inside is not None:
                start, name, inner, count = inside
                inner_size = pointers.STRUCTS[inner]
                if start % 2 or inner_size % 2:
                    raise SystemExit(f"V70_ORDER_WALKS: struct {kind}'s {name} is not on a halfword")
                for element in range(count):
                    member = name + (f"[{element}]" if count > 1 else "")
                    low, high = start + element * inner_size, start + (element + 1) * inner_size
                    reads.append(f"\tif (offset >= 0x{low:X}u && offset < 0x{high:X}u)\n"
                                 f"\t\treturn {inner}_halfword_at(&record->{member}, offset - 0x{low:X}u);")
                    stores.append(f"\tif (offset >= 0x{low:X}u && offset < 0x{high:X}u)\n\t{{\n"
                                  f"\t\t{inner}_set_halfword_at(&record->{member}, offset - 0x{low:X}u, value);\n"
                                  f"\t\treturn;\n\t}}")
                offset = start + inner_size * count
                continue
            whole = fields.get(offset)
            if whole is not None and whole[0] >= 2:
                width, member, signed = whole
                if width == 2:
                    reads.append(f"\tcase 0x{offset:X}:\n\t\treturn record->{member};")
                    stores.append(f"\tcase 0x{offset:X}:\n\t\trecord->{member} = value;\n\t\treturn;")
                    offset += 2
                    continue
                if width == 4:
                    reads.append(f"\tcase 0x{offset:X}:\n\t\treturn record->{member} & 0xFFFFu;\n"
                                 f"\tcase 0x{offset + 2:X}:\n\t\treturn record->{member} >> 16u;")
                    stores.append(f"\tcase 0x{offset:X}:\n\t\trecord->{member} = (record->{member} & 0xFFFF0000u) | value;"
                                  f"\n\t\treturn;\n\tcase 0x{offset + 2:X}:\n\t\trecord->{member} = "
                                  f"(record->{member} & 0xFFFFu) | value * 0x10000u;\n\t\treturn;")
                    offset += 4
                    continue
            (low, low_store), (high, high_store) = byte(offset), byte(offset + 1)
            if low_store is None or high_store is None:
                raise SystemExit(f"V70_ORDER_WALKS: struct {kind}'s halfword at {offset:X} runs across a wider field")
            reads.append(f"\tcase 0x{offset:X}:\n\t\treturn {low} | {high} << 8u;")
            stores.append(f"\tcase 0x{offset:X}:\n\t\t{low_store}value & 0xFFu;\n\t\t{high_store}value >> 8u;\n\t\treturn;")
            offset += 2
        switch_reads = [line for line in reads if line.startswith("\tcase")]
        switch_stores = [line for line in stores if line.startswith("\tcase")]
        lines.extend([
            f"/* the halfword at 'offset' (even) of a struct {kind} as the V70 holds it, made of the fields there */",
            f"static uint16_t {kind}_halfword_at(const struct {kind} *record, size_t offset)", "{"]
            + [line for line in reads if line.startswith("\tif")]
            + ["\tswitch (offset)", "\t{"] + switch_reads + ["\t}",
               "\thost_outside((const uint8_t *)record + offset);", "}", "",
               f"/* the store of a halfword at 'offset' (even) of a struct {kind}, as the V70 holds it, into the fields there */",
               f"static void {kind}_set_halfword_at(struct {kind} *record, size_t offset, uint16_t value)", "{"]
            + [line for line in stores if line.startswith("\tif")]
            + ["\tswitch (offset)", "\t{"] + switch_stores + ["\t}",
               "\thost_outside((const uint8_t *)record + offset);", "}", ""])

    emit(struct)
    if any(function in memory.V70_ORDER_INDEXES for function in memory.V70_ORDER_WALKS[struct][1]):
        lines.extend([
            f"/* the halfword 'number' of a struct {struct}, from its start, as the V70 holds it (the program moves the",
            "   structure by halfwords by their number: memory.V70_ORDER_INDEXES), made of the fields there: on a",
            "   little-endian processor the host's own halfword there */",
            f"uint16_t {struct}_halfword(const struct {struct} *record, uint32_t number)", "{",
            "	if (number >= sizeof *record / 2u)", "		host_outside(record + 1);",
            f"	return {struct}_halfword_at(record, number * 2u);", "}", "",
            f"/* the store of the halfword 'number' of a struct {struct}, as the V70 holds it, into the fields there */",
            f"void {struct}_set_halfword(struct {struct} *record, uint32_t number, uint16_t value)", "{",
            "	if (number >= sizeof *record / 2u)", "		host_outside(record + 1);",
            f"	{struct}_set_halfword_at(record, number * 2u, value);", "}", ""])
        by_place = []
        prototypes = [f"uint16_t {struct}_halfword(const struct {struct} *record, uint32_t number);",
                      f"void {struct}_set_halfword(struct {struct} *record, uint32_t number, uint16_t value);"]
    else:
        by_place = [
        f"/* the halfword at 'place' in a struct {struct} as the V70 holds it (the program moves the structure by",
        "   halfwords by its address: memory.V70_ORDER_WALKS), made of the fields there: on a little-endian processor",
        "   the host's own halfword there */",
        f"uint16_t {struct}_halfword(const struct {struct} *record, const void *place)", "{",
        "	const size_t offset = (size_t)((const uint8_t *)place - (const uint8_t *)record);", "",
        f"	if (offset >= sizeof *record || offset % 2u != 0u)", "		host_outside(place);",
        f"	return {struct}_halfword_at(record, offset);", "}", "",
        f"/* the store of a halfword at 'place' in a struct {struct}, as the V70 holds it, into the fields there */",
        f"void {struct}_set_halfword(struct {struct} *record, const void *place, uint16_t value)", "{",
        "	const size_t offset = (size_t)((const uint8_t *)place - (const uint8_t *)record);", "",
        f"	if (offset >= sizeof *record || offset % 2u != 0u)", "		host_outside(place);",
        f"	{struct}_set_halfword_at(record, offset, value);", "}", ""]
        prototypes = [f"uint16_t {struct}_halfword(const struct {struct} *record, const void *place);",
                      f"void {struct}_set_halfword(struct {struct} *record, const void *place, uint16_t value);"]
    lines.extend(by_place + [
        f"/* the byte at 'place' in a struct {struct} as the V70 holds it */",
        f"uint8_t {struct}_byte(const struct {struct} *record, const void *place)", "{",
        "	const size_t offset = (size_t)((const uint8_t *)place - (const uint8_t *)record);", "",
        f"	if (offset >= sizeof *record)", "		host_outside(place);",
        f"	return {struct}_halfword_at(record, offset - offset % 2u) >> offset % 2u * 8u;", "}", ""])
    prototypes.append(f"uint8_t {struct}_byte(const struct {struct} *record, const void *place);")
    return prototypes, lines


def main():
    arguments = sys.argv[1:]
    checking = "--check" in arguments
    tracing = "--trace" in arguments
    emit.CHECKED_JUMPS = "--checks" in arguments
    global SYMBOLS
    out_dir = ROOT / "src"
    if "--out" in arguments:
        position = arguments.index("--out")
        out_dir = Path(arguments[position + 1])
        del arguments[position:position + 2]
    if "--symbols" in arguments:
        position = arguments.index("--symbols")
        SYMBOLS = Path(arguments[position + 1])
        del arguments[position:position + 2]
    variables_path = None
    if "--variables" in arguments:
        position = arguments.index("--variables")
        variables_path = Path(arguments[position + 1])
        del arguments[position:position + 2]
    split_webs = "--split-webs" in arguments
    fields_path = None
    if "--fields" in arguments:
        position = arguments.index("--fields")
        fields_path = Path(arguments[position + 1])
        del arguments[position:position + 2]
    arguments = [argument for argument in arguments
                 if argument not in ("--check", "--trace", "--checks", "--split-webs")]
    program = load_program(Path(arguments[0]) if arguments else ROOT / "rom")
    if checking:
        return check(program)
    result = write_c(program, out_dir, tracing, variables_path, split_webs, fields_path)
    if memory.ALLOCATION_FORMS:    # (last: the rules before name the lines they rewrite, unused locals and all)
        files = {path: path.read_bytes().decode("ascii") for path in sorted(out_dir.rglob("*.c"))
                 if path.relative_to(out_dir).parts[0] != "sound" and path.name not in ("coins.c", "main.c")}
        orphan = r"(?m)^/\* (?:allocate_object\w*|take_free_object\w*)_results, for the calls [^*]*\*/\n+"
        written = {path: re.sub(orphan, "", text.replace("\r\n", "\n")) for path, text in files.items()}
        print(f"locals:     {allocations.tidy(written, memory.ALLOCATION_LEAVE)} that nothing names taken out")
        for path, text in written.items():
            if text != files[path].replace("\r\n", "\n"):
                path.write_bytes(text.replace("\n", "\r\n" if "\r\n" in files[path] else "\n").encode("ascii"))
    stage("written")
    return result


if __name__ == "__main__":
    sys.exit(main())
