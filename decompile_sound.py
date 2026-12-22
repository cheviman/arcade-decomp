"""
Name:        decompile_sound.py
Description: decompiles the Z80 sound program into readable C, one C function per original function
Version:     0.1.0
Created:     13-10-2026
Modified:    30-10-2026
Author:      Sebastian Toyos

Usage: python tools/decompile_sound.py [--check] [--checks] [--out DIR] [--timing FILE]
  --check     build every function's IR and report what does not lift and what the analysis finds,
              without writing anything
  --checks    a jump through a table with an index the table does not have stops the program
              (sound_invalid_jump), as decompile.py --checks does
  --out       where to write the C (src/sound/ by default)
  --timing    where to write the blocks of the timing model for system32/reference/s32ref (--sound-timing;
              build/sound/timing.txt by default)
  --symbols FILE  the names to use instead of sound_symbols.txt
  --variables FILE  lists every local variable with the instructions that write it, which is what
              sound_symbols.txt's "local" lines name them by (decompile.py --variables)

The sound program (epr-15550, read from the ROM set in rom/ by tools/game_profile.rom.py) goes
through the decompiler the V60 program goes through (tools/decompiler/), with the Z80's profile
(decompiler/cpu.py): tools/z80/analysis.py splits it into functions with sound_symbols.txt,
tools/z80/function.py lifts them to IR with the sound board's timing model, and the passes work out
what each function takes and hands back. It writes src/sound/: sound.h (prototypes, file by file) and the
functions' files (sound_symbols.txt's file lines lay them out; sound_NN.c without them).

Code the program never runs (routines nothing calls) is decompiled too, from its "func" lines: as on the
V60's side (decompile.py), a function nothing calls takes every register it reads as a parameter, and
hands back what sound_symbols.txt's "result" lines say.
"""
import re
import sys
import time
from collections import Counter
from pathlib import Path

TOOLS = Path(__file__).resolve().parent
sys.path.insert(0, str(TOOLS))
from decompiler import emit as _emit, memory as _memory, pointers as _pointers  # noqa: E402
_MODULES = {"emit": _emit, "memory": _memory, "pointers": _pointers}
_DEFAULTS = {f"{module}.{name}": value for module, found in _MODULES.items() for name, value in vars(found).items()
             if name.isupper()}
import game_profile  # noqa: E402  (the game's: its root, its ROM set, its settings)
for _name in getattr(game_profile, "SOUND_IGNORES", ()):    # (the settings of the game's C alone)
    setattr(_MODULES[_name.split(".")[0]], _name.split(".")[1], _DEFAULTS[_name])
ROOT = game_profile.ROOT
import disassemble  # noqa: E402
from decompile import call_results  # noqa: E402
from decompile import grouped_prototypes  # noqa: E402
from decompile import fewer_controls  # noqa: E402
from decompile import fewer_write_backs  # noqa: E402
from decompile import twin  # noqa: E402
from decompile import source_files  # noqa: E402
from decompile import load_handbacks  # noqa: E402
from decompile import state_signatures  # noqa: E402
from decompile import write_sources  # noqa: E402
from decompile import write_variables  # noqa: E402
from decompiler import cleanup  # noqa: E402
from decompiler import context_constants  # noqa: E402
from decompiler.gotos import GotoError  # noqa: E402
from decompiler import cprint  # noqa: E402
from decompiler import memory  # noqa: E402
from decompiler import pointers  # noqa: E402
from decompiler import conditions  # noqa: E402
from decompiler import cpu  # noqa: E402
from decompiler import dataflow  # noqa: E402
from decompiler import expressions  # noqa: E402
from decompiler import knownbits  # noqa: E402
from decompiler import preserved  # noqa: E402
from decompiler import signatures  # noqa: E402
from decompiler import state_arrays  # noqa: E402
from decompiler import stack  # noqa: E402
from decompiler import structure  # noqa: E402
from v60 import ir  # noqa: E402
from z80 import analysis  # noqa: E402
from z80 import emit  # noqa: E402
from z80 import events  # noqa: E402
from z80 import function as functions  # noqa: E402
from z80 import lift  # noqa: E402
from z80 import host_links  # noqa: E402
from z80 import links  # noqa: E402
from z80 import own_layout  # noqa: E402
from z80 import own_state  # noqa: E402
from z80 import pair_accesses  # noqa: E402
from z80 import pairs  # noqa: E402
from z80 import queues  # noqa: E402
from z80 import screens  # noqa: E402
from z80 import carries  # noqa: E402
from z80 import products  # noqa: E402
from z80 import copies  # noqa: E402
from z80 import handbacks  # noqa: E402
from z80 import rewrites  # noqa: E402
from z80 import sound_rules  # noqa: E402
from z80 import sound_tidy  # noqa: E402
from z80 import high_bytes  # noqa: E402
from z80 import leftovers  # noqa: E402
from z80 import record_walks  # noqa: E402
from z80 import carry_tests  # noqa: E402  (step 9, r9d)
from z80 import untime  # noqa: E402

SYMBOLS = ROOT / "sound_symbols.txt"
ROM_SET = ROOT / "rom"
REPORTS = ROOT / "build" / "sound"    # the listing and the index naming works from
INTERRUPT_HANDLER = 0x0038
CREATED = "13-10-2026"    # when the C was first written; the files say when it was last written too
IDENTIFIER = re.compile(r"[A-Za-z_][A-Za-z0-9_]*\Z")
REGISTERS = {name: index for index, name in cpu.Z80.register_names.items()}    # param and local lines


def load_program():
    if not ROM_SET.exists():
        raise SystemExit(f"{ROM_SET}: no such ROM folder")
    return analysis.load_program(game_profile.rom.build_sound(game_profile.rom.load_set(ROM_SET)), SYMBOLS)


def configure():
    """The Z80 profile, and the sound program's own: no registers it keeps for the whole program."""
    cpu.use(cpu.Z80)
    conditions.DIRECT_FLAGS = True
    signatures.CONTEXT = ()
    signatures.SCRATCH_CONTEXT = {}
    signatures.CONSTANT = {}
    # (the game's variables in the host's memory are the main program's: the sound program has none)
    memory.HOST = None
    memory.HOST_VARIABLES = frozenset()
    memory.HOST_SYNCED = frozenset()
    memory.ROM_FIELDS = frozenset()
    memory.ROM_FIELD_SYNCS = frozenset()
    memory.ROM_OVERWRITTEN = frozenset()
    memory.ROM_SPARES = frozenset()
    memory.ROM_ALIASES = {}
    memory.ROM_OBJECT_LINKS = {}
    memory.ROM_OBJECT_PLACES = False
    memory.ROM_BACK_LISTS = frozenset()
    memory.ROM_FOLLOWING = {}
    memory.BYTE_PAIRS = frozenset()
    memory.SCRATCH_KEPT = frozenset()
    memory.SCRATCH_WALKS = {}
    memory.STATE_PLACES = False
    memory.BOARD_KIN = {}
    memory.ANY_PARAMETERS = {}
    memory.JUMP_INDEXES = {}
    memory.TABLE_PLACES = {}
    memory.ROM_OWN_POINTERS = frozenset()
    memory.ROM_TEMPS = frozenset()
    memory.CONTEXT_PARAMETERS = {}
    memory.ROM_QUEUES = frozenset()
    memory.ROM_QUEUES_PAST = frozenset()
    memory.ROM_FLAGS = {}
    memory.ROM_ANY = {}
    memory.ROM_SLOTS = frozenset()
    memory.STATE_SLOTS = frozenset()
    memory.STATE_RINGS = {}
    memory.STATE_BELOW = False
    memory.STATE_KEPT_PLACES = False
    memory.STATE_WALK_RECORDS = False
    memory.STATE_ENTRY_OFFSETS = False
    memory.STATE_COUNTS = frozenset()
    memory.STATE_WALK_HANDBACKS = False
    memory.STATE_OFFSET_TABLES = {}
    memory.STATE_SHIFTED_NUMBERS = {}
    memory.SCRATCH_HANDED = False
    memory.SCRATCH_MASKS_PROVED = False
    memory.SCRATCH_LOW_PARTS = False
    memory.ROM_BYTE_COUNTS = {}
    memory.STATE_BYTE_COUNTS = {}
    memory.ROM_KIN = {}
    memory.ROM_NEXT_RECORDS = frozenset()
    memory.ROM_LINK_TABLES = frozenset()
    memory.ROM_LINK_NUMBERS = frozenset()
    memory.ROM_LINK_RECORDS = frozenset()
    memory.ROM_LINK_MIXED = {}
    memory.INDEX_SWITCHES = False
    memory.ROM_COPIES = False
    memory.ROM_STATE_RECORDS = {}
    memory.INTERRUPT_TABLE = None
    # (the main program's board: its memories as areas and its registers by number; the sound board's are its own)
    memory.BOARD_AREAS = {}
    memory.REGISTER_PLACES = False    # (the game's, step 9 b9b: the sound board's registers keep their table)
    memory.LANE_AREAS = frozenset()
    memory.HALF_AREAS = frozenset()
    memory.ARRAY_NAMES = frozenset()
    # the sound board's registers by their numbers (game_profile.SOUND_DEVICE_NUMBERS: the MultiPCM's), with names
    # of their own beside the game's, as one program holds both: their addresses in tables.c alone
    memory.DEVICE_NUMBERS = TIMED and getattr(game_profile, "SOUND_DEVICE_NUMBERS", False)
    memory.DEVICE_ENUM, memory.DEVICE_NONE, memory.DEVICE_TABLE, memory.DEVICE_ADDRESS = \
        "sound_register", "NO_SOUND_REGISTER", "sound_register_addresses", "sound_register_address"
    memory.DEVICE_READ, memory.DEVICE_WRITE = "sound_device_read", "sound_device_write"
    memory.DEVICE_PLACES = False
    memory.DEVICES = ()
    memory.DEVICE_UNITS = {}
    # the functions whose stack slots, used for things apart, are a slot for each (SOUND_SLOT_WEBS: z80/pairs.py,
    # before the pairs are split)
    pairs.SLOT_WEBS = frozenset(getattr(game_profile, "SOUND_SLOT_WEBS", ()))
    pairs.SLOT_WEB_BYTES = getattr(game_profile, "SOUND_SLOT_WEB_BYTES", False)
    # and the split bytes that hold the pair's on every way into a block not put back there (SOUND_PAIRS_ACROSS_BLOCKS)
    pairs.SAME_ACROSS_BLOCKS = getattr(game_profile, "SOUND_PAIRS_ACROSS_BLOCKS", False)
    # a register's constant the address of memory reads and writes in the blocks after its block too
    # (SOUND_CONSTANTS_ACROSS: memory.CONSTANTS_ACROSS)
    memory.CONSTANTS_ACROSS = getattr(game_profile, "SOUND_CONSTANTS_ACROSS", False)
    # the pairs that hold a queue of the state's and the place in it (SOUND_QUEUE_PAIRS: z80/queues.py), whose queue
    # is a register of its own
    memory.STATE_QUEUE_PAIRS = frozenset(getattr(game_profile, "SOUND_QUEUE_PAIRS", ()))
    # the 16-bit places it reads and writes a byte at a time through a pair, as one access (SOUND_PAIR_ACCESSES:
    # z80/pair_accesses.py)
    memory.STATE_PAIR_ACCESSES = frozenset(getattr(game_profile, "SOUND_PAIR_ACCESSES", ()))
    # ... and the links of its data its functions read a byte at a time (memory.STATE_DATA_LINKS: z80/host_links.py)
    memory.STATE_DATA_LINKS = dict(getattr(game_profile, "SOUND_DATA_LINKS", {}))
    links.LAYER_TABLES = frozenset(getattr(game_profile, "SOUND_LAYER_TABLES", ()))
    memory.STATE_BANK_WRAPS = dict(getattr(game_profile, "SOUND_BANK_WRAPS", {}))
    # ... and the records that follow a record as its flexible member (SOUND_RECORD_ARRAYS: z80/emit.record_arrays)
    memory.STATE_RECORD_ARRAYS = getattr(game_profile, "SOUND_RECORD_ARRAYS", False)
    memory.STATE_RECORD_WALKS = dict(getattr(game_profile, "SOUND_RECORD_WALKS", {}))    # (z80/record_walks.py)
    # ... and, without the original's time, its state in structures of its own, the records the game asks through the
    # runtime's (SOUND_OWN_STATE, SOUND_REQUESTS: z80/own_state.py)
    memory.STATE_OWN = not TIMED and getattr(game_profile, "SOUND_OWN_STATE", False)
    memory.STATE_OWN_LAYOUT = TIMED and getattr(game_profile, "SOUND_OWN_LAYOUT", None) is not None
    memory.STATE_REQUESTS = dict(getattr(game_profile, "SOUND_REQUESTS", {})) if memory.STATE_OWN else {}
    memory.STATE_OWN_NAMES = frozenset(getattr(game_profile, "SOUND_OWN_NAMES", ()))
    # ... and one function for every screen where the original has a copy for each (SOUND_SCREEN_*: z80/screens.py)
    if memory.STATE_OWN:
        memory.STATE_SCREEN_TWINS = tuple(getattr(game_profile, "SOUND_SCREEN_TWINS", ()))
        memory.STATE_SCREEN_MEMBERS = tuple(getattr(game_profile, "SOUND_SCREEN_MEMBERS", ()))
        memory.STATE_SCREEN_LINES = dict(getattr(game_profile, "SOUND_SCREEN_LINES", {}))
        memory.STATE_SCREEN_COMMENTS = dict(getattr(game_profile, "SOUND_SCREEN_COMMENTS", {}))
        memory.STATE_CARRY_RUNS = dict(getattr(game_profile, "SOUND_CARRY_RUNS", {}))    # (z80/carries.py)
        memory.STATE_PRODUCTS = dict(getattr(game_profile, "SOUND_PRODUCTS", {}))    # (z80/products.py)
        memory.STATE_KEPT_COPIES = {name: tuple(kept)    # (z80/copies.py)
                                    for name, kept in getattr(game_profile, "SOUND_KEPT_COPIES", {}).items()}
        memory.STATE_KEPT_COPY_CASES = frozenset(getattr(game_profile, "SOUND_KEPT_COPY_CASES", ()))    # (step 9, r9b)
        memory.STATE_BYTE_HANDBACKS = dict(getattr(game_profile, "SOUND_BYTE_HANDBACKS", {}))    # (z80/handbacks.py)
        memory.STATE_POINTER_HANDBACKS = dict(getattr(game_profile, "SOUND_POINTER_HANDBACKS", {}))    # (the same)
        memory.STATE_HIGH_BYTES = dict(getattr(game_profile, "SOUND_HIGH_BYTES", {}))    # (z80/high_bytes.py)
        memory.STATE_PAIR_SPLITS = dict(getattr(game_profile, "SOUND_PAIR_SPLITS", {}))    # (z80/high_bytes.py)
        memory.STATE_LEFTOVERS = frozenset(getattr(game_profile, "SOUND_LEFTOVERS", ()))    # (z80/leftovers.py)
        memory.STATE_CARRY_TESTS = dict(getattr(game_profile, "SOUND_CARRY_TESTS", {}))    # (z80/carry_tests.py, r9d)
    if memory.STATE_QUEUE_PAIRS:
        cpu.use(queues.profile(cpu.Z80))
        REGISTERS[queues.NAME] = queues.QUEUE


def build_functions(program):
    builder = functions.Builder(program)
    built = {}
    failures = []
    for entry in sorted(program.entries):
        try:
            built[entry] = builder.build(entry)
        except lift.Unsupported as problem:
            failures.append((entry, str(problem)))
    return built, failures


def open_entries(program, built):
    """The functions nothing in the program reaches and no other function calls or jumps to: what they
    take has no caller to say it (signatures.OPEN). A function only code nothing reaches calls takes what
    those callers give it. So does a table reader every call of which is written in its caller (links.WRITTEN_IN:
    the C keeps its code, which nothing calls any more)."""
    called = set()
    for function in built.values():
        for block in function.blocks.values():
            for statement in block.statements + [block.end]:
                if isinstance(statement, (ir.Call, ir.TailCall)) and statement.target is not None:
                    called.add(statement.target)
    return {entry for entry in set(program.unreached) | links.WRITTEN_IN if entry in built and entry not in called}


def declared_results(program, open_entries):
    """What the functions nothing calls hand back, from the "result" lines of sound_symbols.txt:
    {entry: {register numbers}}."""
    entries = {name: entry for entry, name in program.names.items()}
    found = {}
    for function_name, register in disassemble.load_names(SYMBOLS, REGISTERS).results:
        entry = entries.get(function_name)
        if entry is None:
            raise SystemExit(f"{SYMBOLS.name}: a result of {function_name}, which is no function")
        if entry in UNTIMED_GONE:
            continue
        if entry not in open_entries:
            raise SystemExit(f"{SYMBOLS.name}: a result of {function_name}, whose callers say what it hands back")
        found.setdefault(entry, set()).add(register)
    return found


def analyse(program, built):
    """Stack slots, preserved registers and the data flow summaries, in place."""
    for function in built.values():
        stack.analyse(function)
    flow = dataflow.Program(built, program.analysis, [INTERRUPT_HANDLER], signatures.CONTEXT)
    signatures.OPEN = open_entries(program, built)
    flow.declared = declared_results(program, signatures.OPEN)
    flow.solve()
    while sum(len(preserved.analyse(function, flow.call_writes, context=signatures.CONTEXT))
              for function in built.values()):
        flow.solve()
    changed = sum(conditions.recover(function, flow) for function in built.values())
    if changed:
        flow.reset()
        flow.solve()
    flow.conditions_recovered = changed
    return flow


def name(variable):
    if variable[0] == "r":
        return lift.NAMES.get(variable[1], f"r{variable[1]}")
    return variable[1]


def check(program):
    built, failures = build_functions(program)
    for entry, function in built.items():
        try:
            stack.analyse(function)
        except stack.StackError as problem:
            failures.append((entry, str(problem)))
        left = stack.leftovers(function)
        if left:
            failures.append((entry, f"{len(left)} statements still use SP, the first: {left[0]}"))
    ends = Counter(type(block.end).__name__ for function in built.values() for block in function.blocks.values())
    print(f"functions:  {len(built)}")
    print(f"blocks:     {sum(ends.values())}")
    print("block ends: " + ", ".join(f"{kind} {count}" for kind, count in ends.most_common()))
    print(f"problems:   {len(failures)}")
    for entry, problem in failures[:20]:
        print(f"  {entry:04X}  {problem}")
    if failures:
        return 1
    built, _ = build_functions(program)
    flow = analyse(program, built)
    found = signatures.compute(flow)
    kept = Counter(len(getattr(function, "preserved", ())) for function in built.values())
    print("preserved registers per function: " + ", ".join(f"{k}: {v}" for k, v in sorted(kept.items())))
    print(f"conditions recovered: {flow.conditions_recovered}")
    for entry in sorted(built):
        signature = found[entry]
        params = ", ".join(sorted(name(variable) for variable in signature.params))
        results = ", ".join(sorted(name(variable) for variable in signature.results))
        print(f"  {entry:04X} {program.names[entry]:<24} takes ({params})  hands back ({results})")
    handler = flow.summaries[INTERRUPT_HANDLER]
    changed = sorted(name(variable) for variable in handler.writes if variable[0] == "r")
    print("interrupt handler writes: " + (", ".join(changed) or "nothing"))
    return 0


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
            f" *    {game_profile.GAME}: the {'Z80 ' if TIMED else ''}sound program decompiled into C by\n"
            " *    tools/decompile_sound.py, with the names of sound_symbols.txt.\n"
            " */\n")


def load_arrays(path):
    """The "array STRUCT FIRST COUNT" lines of sound_symbols.txt: {struct: (first address, count)}, the
    structures that stand one after another in the shared RAM (a pointer moved by the size of one points
    at the next)."""
    arrays = {}
    for number, line in enumerate(Path(path).read_text(encoding="utf-8").splitlines(), 1):
        parts = line.split("#", 1)[0].split()
        if parts and parts[0] == "array":
            if len(parts) != 4 or not parts[3].isdigit():
                raise SystemExit(f"{Path(path).name}:{number}: expected 'array STRUCT FIRST COUNT'")
            arrays[parts[1]] = (int(parts[2], 16), int(parts[3]))
    return arrays


def sound_files(entries):
    """The files of src/sound/ for the sound program's functions (sound_symbols.txt's file lines)."""
    return source_files(SYMBOLS, entries, lambda entry: entry, "sound_{number:02}",
                        "the sound program's functions, part {number:02} (in the order of their Z80 addresses)")


def registers_written(program, entries):
    """{entry: the registers a call of it leaves changed}, from the program's data flow as it is (with no events)."""
    built = build_functions(program)[0]
    links.inline_reads(built, program, disassemble.load_names(SYMBOLS, REGISTERS))
    flow = analyse(program, built)
    return {entry: {variable[1] for variable in flow.call_effect(ir.Call(target=entry))[1] if variable[0] == "r"}
            for entry in entries}


# the C with the processor's time in it (z80_block...); --timed makes it so where the profile's is without, for the
# comparison with the reference, which is exact only at the original's cycles
TIMED = getattr(game_profile, "SOUND_PROGRAM_TIME", True)
UNTIMED_GONE = set()    # the entries of the functions the C without time leaves out
# the C with its timing calls (z80_block, z80_cycles, interrupts_on and off); where the profile says not, the same C
# with those lines out of its text (z80/untime.py), and --timed writes it with them, for the comparison
TIME_CALLS = getattr(game_profile, "SOUND_TIME_CALLS", True)


def write_c(program, out_dir, variables_path=None):
    built, failures = build_functions(program)
    if failures:
        raise SystemExit(f"{len(failures)} functions do not lift, the first: {failures[0][0]:04X} {failures[0][1]}")
    # (the reads of a table through a function, written in the caller: game_profile.SOUND_TABLE_READERS)
    links.inline_reads(built, program, disassemble.load_names(SYMBOLS, REGISTERS))
    # the runs that write the sound chips, as the events of the layer (sound_symbols.txt's event lines: z80/events.py)
    chips = [(first, end) for first, end, name in getattr(game_profile, "SOUND_HARDWARE", ()) if name in
             getattr(game_profile, "SOUND_EVENT_DEVICES", ())]
    events.apply(built, program, SYMBOLS, lambda address: any(first <= address < end for first, end in chips),
                 lambda entries: registers_written(program, entries), getattr(game_profile, "SOUND_PROGRAM_PORTS", ()))
    emit.TIMED = TIMED
    if not TIMED:
        events.untimed(built, SYMBOLS, getattr(game_profile, "SOUND_TIME_EVENTS", ()),
                       getattr(game_profile, "SOUND_PROGRAM_PORTS", ()))
        for name in getattr(game_profile, "SOUND_TABLE_READERS", ()):    # (written in their callers: inline_reads)
            entry = next(entry for entry, named in program.names.items() if named == name)
            if entry in built and entry not in events.called(built):
                del built[entry]
                UNTIMED_GONE.add(entry)
    # ... and the two byte accesses of a 16-bit place through a pair as one (memory.STATE_PAIR_ACCESSES)
    joined = pair_accesses.apply(built, disassemble.load_names(SYMBOLS, REGISTERS))
    # ... and a link the program's data holds read a byte at a time into its pair, as one (memory.STATE_DATA_LINKS)
    host_links.join_data_links(built)
    host_links.join_bank_wraps(built)    # (a pointer that runs on past its bank's window: memory.STATE_BANK_WRAPS)
    flow = analyse(program, built)
    found = signatures.compute(flow)
    if memory.STATE_QUEUE_PAIRS:
        # the queue and the index apart (z80/queues.py), and the data flow solved again over what that leaves
        queues.split(built, flow, dict(program.names), memory.STATE_QUEUE_PAIRS)
        recovered = flow.conditions_recovered
        flow = analyse(program, built)
        flow.conditions_recovered += recovered
        found = signatures.compute(flow)
    names = dict(program.names)
    for entry, function_name in names.items():
        if not IDENTIFIER.match(function_name):
            raise SystemExit(f"{entry:04X}: '{function_name}' cannot be a C function name")
    # a pair the function writes a byte at a time: its bytes as variables of their own (but a pointer to a paged
    # record a param line types, with SOUND_PAGE_STEPS)
    whole = emit.page_step_pairs(disassemble.load_names(SYMBOLS, REGISTERS), load_arrays(SYMBOLS))
    for function_name in queues.TRANSFORMED:
        whole[function_name] = set(whole.get(function_name, ())) | {queues.PAIR}
    # ... and the pair a joined access reaches a page's record through (memory.STATE_PAIR_ACCESSES): a pointer
    for entry, pair in pair_accesses.page_pairs(joined):
        whole[names[entry]] = set(whole.get(names[entry], ())) | {pair}
    for entry, function in built.items():
        pairs.split(function, flow, found[entry], whole.get(names[entry], ()))
    if pairs.SAME_ACROSS_BLOCKS and not pairs.SAME_USED:
        raise SystemExit("SOUND_PAIRS_ACROSS_BLOCKS: no split byte is left out of a pair where it holds the pair's")
    # a stack slot used for things apart: a slot for each (SOUND_SLOT_WEBS' functions)
    for function_name in sorted(pairs.SLOT_WEBS):
        entry = next((entry for entry, name in names.items() if name == function_name), None)
        if entry is None or entry not in built or not pairs.split_slot_webs(built[entry]):
            raise SystemExit(f"SOUND_SLOT_WEBS: {function_name} has no stack slot used for things apart")

    before = sum(len(block.statements) for function in built.values() for block in function.blocks.values())
    arguments = {}
    for entry, signature in found.items():
        registers = {value[1] for value in signature.params - signature.results if value[0] == "r"}
        returned = next(iter(signature.results)) if len(signature.results) == 1 else None
        if returned is not None and returned[0] == "r" and returned in signature.params:
            registers.add(returned[1])
        arguments[entry] = registers
    whole = set()
    across = 0    # (memory reached at a constant held across blocks: memory.CONSTANTS_ACROSS)
    live_after = {}
    live_at_start = {}
    for entry, function in built.items():
        expressions.drop_repacks(function, flow)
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
        knownbits.simplify(function, found[entry], signatures.CONTEXT, results_of_calls)
        across += getattr(function, "addresses_across", 0)
        expressions.simplify_function(function)
        pairs.tidy_bytes(function, after)
        if memory.STATE_QUEUE_PAIRS:
            queues.tidy(function)
        live_after[entry] = after
        live_at_start[entry] = start
    if memory.CONSTANTS_ACROSS and not across:
        raise SystemExit("SOUND_CONSTANTS_ACROSS: no memory reached at a constant held across blocks")

    # the names: variables, tables, structures and ports of sound_symbols.txt, on the Z80's memory map
    known = disassemble.load_names(SYMBOLS, REGISTERS)
    arrays = load_arrays(SYMBOLS)
    # the variables, tables, registers and ports are macros: a field or a local by the same name would be
    # taken for one of them
    macros = {name for name, _ in list(known.variables.values()) + list(known.tables.values())
              + list(known.hardware.values())} | set(known.ports.values())
    clashes = sorted({name for name, _ in known.fields.values()} & macros)
    if clashes:
        raise SystemExit("sound_symbols.txt: fields named like a variable, table, register or port: "
                         + ", ".join(clashes))
    for struct in arrays:
        if struct not in known.structs:
            raise SystemExit(f"sound_symbols.txt: array of '{struct}', which is no struct")
    emit.use_memory_map(known, arrays)
    state_arrays.use(known)    # (the state's arrays of values the C keeps typed pointers into)
    entries_by_name = {name: entry for entry, name in names.items()}
    hints = {}
    for (function, register), struct in known.param_structs.items():
        if function in entries_by_name:
            hints.setdefault(entries_by_name[function], {})[register] = (struct, 0)
    site_hints = {}
    for (function, spot, value), struct in known.local_structs.items():
        if not value.startswith("r"):
            continue    # (a temporary or a stack slot: the structure is for registers only)
        register = int(value[1:])
        if spot == "entry" and function in entries_by_name:
            hints.setdefault(entries_by_name[function], {})[register] = (struct, 0)
        elif spot != "entry":
            site_hints[(spot, register)] = (struct, 0)
    # a POP of a paged record's start, its low byte known 0 and so written (slot >> 8) << 8: the slot whole
    # (SOUND_PAGE_POPS' functions: PUSH IX; POP DE of the player)
    for function_name in sorted(getattr(game_profile, "SOUND_PAGE_POPS", ())):
        entry = next((entry for entry, name in names.items() if name == function_name), None)
        if entry is None or entry not in built or not whole_page_pops(built[entry]):
            raise SystemExit(f"SOUND_PAGE_POPS: {function_name} pops no page's start")
    typing = pointers.Program(built, flow, found,
                              {entry: call_results(function, found, flow) for entry, function in built.items()},
                              signatures.CONTEXT, known.targets, hints, site_hints)
    fields, accesses = typing.run()
    for entry, function in built.items():
        structure.keep_noted(function, (live_after[entry], fields[entry]))
    through = [(hit[1], hit[2]) for found_fields in fields.values() for hit in found_fields.values()
               if hit[0] == "global"]
    data_names = {address: symbol.name for address, symbol in program.symbols.items()
                  if symbol.kind in ("data", "jumps")}
    named = memory.Memory(known, queues.outside(memory.accesses_of(built.values())) + through, data_names)
    cprint.PORT_NAMES = dict(known.ports)

    always = {entry: set(summary.always) for entry, summary in flow.summaries.items()}
    emitter = emit.SoundEmitter(built, found, names, named, always, pointers.Layouts(accesses, known), known.ports)
    emitter.writes = {entry: set(summary.writes) for entry, summary in flow.summaries.items()}
    emitter.param_pointers = {entry: set(kinds) for entry, kinds in hints.items()}
    emitter.flow = flow
    emitter.read16 = program.mem.r16    # (its jump tables' words: memory.INDEX_SWITCHES)
    emitter.data_labels = {address: name for address, name in data_names.items() if address not in named.tables}
    emitter.code_labels = {address: symbol.name for address, symbol in program.symbols.items() if symbol.kind == "code"}
    emitter.comments = dict(known.comments)
    links.set_up(emitter, known)    # (its tables of links: game_profile.SOUND_LINK_TABLES)
    entries_by_name = {name: entry for entry, name in names.items()}
    unknown = sorted({function for function, _ in known.params if function not in entries_by_name}
                     | {function for function, spot, _ in known.locals if function not in entries_by_name})
    if unknown:
        print(f"sound_symbols.txt names parameters or locals of functions that are not in the program: "
              + ", ".join(unknown[:5]))
    emitter.param_names = {(entries_by_name[function], register): name
                           for (function, register), name in known.params.items() if function in entries_by_name}
    emitter.result_names = {(entries_by_name[function], register): name
                            for (function, register), name in known.results.items() if function in entries_by_name}
    # what a function takes and hands back as another value in one register, as the game's (sound_symbols.txt's
    # handback lines; decompile.py)
    load_handbacks(emitter, known, entries_by_name)
    emitter.local_sites = {(spot, value): name for (function, spot, value), name in known.locals.items()
                           if spot != "entry"}
    emitter.local_names = {(entries_by_name[function], spot, value): name
                           for (function, spot, value), name in known.locals.items()
                           if spot == "entry" and function in entries_by_name}
    # a function that hands results back through pointers is written both ways, as the game's (decompile.py):
    # the C keeps the one that writes them back before fewer early returns
    joined = {}
    for entry, function in built.items():
        notes = (live_after[entry], fields[entry])
        if emitter.by_pointer(entry):
            joined[entry] = []
            for tail_calls, meet in ((False, False), (True, False), (False, True), (True, True)):
                way = twin(function, notes)
                structure.join_exits(way, notes, tail_calls)
                way.meet_at_exit = meet    # (the short ways to the one way back meet the others there)
                structure.split_loop_entries(way, notes)
                joined[entry].append(way)
        structure.split_loop_entries(function, notes)
    writers = {entry: emit.SoundWriter(emitter, function, live_after[entry], fields[entry], live_at_start[entry])
               for entry, function in built.items()}
    if memory.DEVICE_NUMBERS:
        # a local that holds a register's address and is read only where that address is: the register, by its
        # number (context_constants.spread); the function is written from that code
        for entry, writer in list(writers.items()):
            if context_constants.spread(writer, 16, lambda value: named.device(value) is not None):
                if entry in joined:
                    raise SystemExit(f"DEVICE_NUMBERS: {built[entry].name} has other ways, which are not spread")
                writers[entry] = emit.SoundWriter(emitter, built[entry], live_after[entry], fields[entry],
                                                  live_at_start[entry])
    if memory.STATE is not None:
        # the parameters and results that are pointers into the state, as the game's (decompile.py)
        state_signatures(emitter, writers, hints)
        if memory.STATE_QUEUE_PAIRS:
            # (a queue a function only compares with one, which its callers hand as pointers: z80/queues.py)
            queues.type_params(emitter, writers)
    texts = {}
    problems = []
    for entry, writer in writers.items():
        try:
            texts[entry] = writer.write()
        except emit.emit.EmitError as problem:
            problems.append((entry, str(problem)))
    # a result some call gives the same variable as another one keeps a copy of its own: written again
    emitter.shared_results = emit.emit.shared_results(texts.values())
    for entry in texts:
        if emitter.shared_results.get(emitter.names.get(entry)):
            texts[entry] = writers[entry].write()
    # (the second way, once the shared results are known; then those of the C kept)
    for entry in joined:
        for way in joined[entry] if entry in texts else ():
            other = emit.SoundWriter(emitter, way, live_after[entry], fields[entry], live_at_start[entry])
            try:
                text = other.write()
            except (emit.emit.EmitError, GotoError):
                continue    # (a way of writing it the structure cannot take: the other one stays)
            if fewer_write_backs(text, texts[entry]):
                writers[entry], texts[entry] = other, text
    split = fewer_controls(
        texts, writers,
        lambda entry, way: emit.SoundWriter(emitter, way, live_after[entry], fields[entry], live_at_start[entry]),
        lambda entry: (live_after[entry], fields[entry]))
    emitter.shared_results = emit.emit.shared_results(texts.values())
    for entry in set(joined) | split:
        if entry in texts and emitter.shared_results.get(emitter.names.get(entry)):
            texts[entry] = writers[entry].write()
    if problems:
        for entry, problem in problems[:20]:
            print(f"  {entry:04X}  {problem}")
        raise SystemExit(f"{len(problems)} functions could not be written")
    # (each of the walks' switches, where the profile turns it on, makes a pointer of the C walk its records)
    if memory.STATE_WALK_HELD and not any(name in writers[entry].walks
                                          for entry, name in emitter.walk_held_used if entry in writers):
        raise SystemExit("STATE_WALK_HELD: no pointer that walks the state's records moves by a register's constant")
    if memory.STATE_WALK_HANDED and not any(name in writers[entry].walks
                                            for entry, name in emitter.walk_handed_used if entry in writers):
        raise SystemExit("STATE_WALK_HANDED: no call sets a pointer that walks the state's records")
    if memory.STATE_PAGED_WALKS and not any(entry in writers and (name is None or name in writers[entry].walks)
                                            for entry, name in emitter.paged_walks_used):
        raise SystemExit("STATE_PAGED_WALKS: no pointer of the C walks a paged record")
    if memory.STATE_PAGE_STEPS and not any(entry in writers and name in writers[entry].walks
                                           for entry, name in emitter.page_steps_used):
        raise SystemExit("STATE_PAGE_STEPS: no pointer of the C moves by a number of pages worked out")
    if memory.STATE_HELD_MOVES and not any(entry in writers for entry in emitter.held_moves_used):
        raise SystemExit("STATE_HELD_MOVES: no pointer of the C moves by records a register holds")
    if memory.STATE_PARAM_CYCLES and not emitter.param_cycles_used:
        raise SystemExit("STATE_PARAM_CYCLES: no parameter typed in a cycle")
    if memory.STATE_FILLS and not emitter.fills_used:
        raise SystemExit("STATE_FILLS: no fill of the state is a fill_block")
    if memory.STATE_PAGE_SLOTS and not emitter.page_slots_used:
        raise SystemExit("STATE_PAGE_SLOTS: no stack slot keeps a pointer's page")
    emit.host_links.check(emitter)    # (each link of memory.STATE_HOST_LINKS read and stored as a pointer)
    emit.rom_moves.check(emitter)    # (memory.STATE_ROM_MOVES: a move from the ROM's data written as a copy)
    emit.byte_walks.check(emitter)    # (memory.STATE_BYTE_WALKS: a store into halfwords by a byte offset)
    if memory.INDEX_SWITCHES and not emitter.word_switches:
        raise SystemExit("SOUND_INDEX_SWITCHES: no switch on the index of a 16-bit jump table")
    if memory.INDEX_SWITCHES:
        # (a jump table the C reads only for a switch's cases is no table of its: a label of the ROM's, as it was)
        code = [re.sub(r"/\*.*?\*/", "", text, flags=re.S) for text in texts.values()]
        for address, symbol in sorted(program.symbols.items()):
            if symbol.kind == "jumps" and address in named.tables \
                    and not any(re.search(rf"\b{symbol.name}\b", text) for text in code):
                del named.tables[address]
                emitter.data_labels[address] = symbol.name
    # (an entry of a table of links read at a constant index is the table's, part_templates[1]: its address,
    # named as data while the functions were written, is no table of its own when nothing reads it)
    inside = {start + 2 * index for start, name in getattr(emitter, "link_addresses", {}).items()
              for index in range(1, emitter.link_counts[name])}
    for address in sorted(inside & set(named.tables)):
        symbol = named.tables[address]
        name = symbol if isinstance(symbol, str) else getattr(symbol, "name", f"rom_{address:04X}")
        if not any(re.search(rf"\b{name}\b", text) for text in texts.values()) and name.startswith("rom_"):
            del named.tables[address]
    state_arrays.check(texts.values())    # (memory.STATE_VALUE_ARRAYS: a pointer into each of its arrays)
    for function, kind in sorted(memory.ROM_TEMPS - emitter.temps_used):
        raise SystemExit(f"SOUND_TEMPS: {function} has no temporary that is a pointer to {kind}")
    for function, kind in sorted(memory.STATE_SLOTS - emitter.slots_used):
        raise SystemExit(f"STATE_SLOTS: {function} keeps no pointer to {kind} on its stack")
    if memory.STATE_ENTRY_OFFSETS and not emitter.param_offsets:
        raise SystemExit("STATE_ENTRY_OFFSETS: no parameter comes in past the start of its record")
    links.check_used(emitter, texts)
    record_walks.apply(texts, names, known)    # (memory.STATE_RECORD_WALKS: both C's, each screen's copy)
    gone = set()
    if memory.STATE_OWN:
        gone = own_state.plain_steps(texts, names)
        own_state.finish(texts, names, dict(getattr(game_profile, "SOUND_OWN_LINES", {})))
        gone |= screens.merge(texts, names)
        carries.apply(texts, names)
        products.apply(texts, names)
        handbacks.apply(texts, names)
        copies.apply(texts, names)
        handbacks.unchanged(texts, names)
        high_bytes.apply(texts, names)
        leftovers.apply(texts, names)
        carry_tests.apply(texts, names)    # (memory.STATE_CARRY_TESTS, step 9 r9d)
    # (general rules over the text, z80/sound_rules.py: state and data by address, parameters nothing needs)
    signatures_changed = {}
    if getattr(game_profile, "SOUND_DEAD_NAMES", None) is not None:
        signatures_changed = sound_rules.parameters(texts, names, dict(game_profile.SOUND_DEAD_NAMES))
    sound_rules.state(texts, names, dict(getattr(game_profile, "SOUND_STATE_ARRAYS", {})))
    sound_rules.data(texts, names, dict(getattr(game_profile, "SOUND_DATA_RUNS", {})),
                     dict(getattr(game_profile, "SOUND_DATA_STEPS", {})))
    # (lines the profile says in another form, z80/rewrites.py)
    replaced = dict(getattr(game_profile, "SOUND_REWRITES", {}))
    rewrites.apply(texts, names, replaced, getattr(game_profile, "SOUND_REWRITE_DROPS", {}))
    # (the functions whose bodies are the sound layer's, not the program's: game_profile.SOUND_LAYER_FUNCTIONS)
    # (and the drivers nothing calls, each with why: game_profile.SOUND_UNUSED_DRIVERS)
    gone |= layer_functions(texts, names, set(getattr(game_profile, "SOUND_LAYER_FUNCTIONS", ()))
                            | set(getattr(game_profile, "SOUND_UNUSED_DRIVERS", {})))
    # (the functions whose whole bodies are the runtime's, which the C goes on calling:
    # game_profile.SOUND_RUNTIME_FUNCTIONS)
    for name in sorted(getattr(game_profile, "SOUND_RUNTIME_FUNCTIONS", ())):
        entry = next((entry for entry, named_so in names.items() if named_so == name and entry in texts), None)
        if entry is None:
            raise SystemExit(f"SOUND_RUNTIME_FUNCTIONS: {name} is no function of the C")
        del texts[entry]
        gone.add(entry)
    if getattr(game_profile, "SOUND_DEAD_NAMES", None) is not None:
        sound_rules.locals(texts)    # (what the rules and the profile's lines left unread)
    if getattr(game_profile, "SOUND_TIDY", False):
        # (the processor's ways: copies, count-down loops, carries, packed bytes, casts: z80/sound_tidy.py)
        records = "\n".join(emitter.layouts.declarations() + named.state_declaration())
        tidied = sound_tidy.apply(texts, names, sound_tidy.member_widths(records), dict(game_profile.SOUND_CALL_TYPES),
                         dict(getattr(game_profile, "SOUND_LOCAL_NAMES", {})),
                         dict(getattr(game_profile, "SOUND_KEPT_COPIES", {})),
                         dict(getattr(game_profile, "SOUND_DIFFERENCE_NAMES", {})))
        sound_rules.locals(texts)
    if variables_path is not None:
        write_variables(variables_path, writers, names, texts)
    # the reports of the sound program's source go beside the build; those of another copy, with it
    reports = REPORTS if out_dir.resolve() == (ROOT / "src" / "sound").resolve() else out_dir
    reports.mkdir(parents=True, exist_ok=True)
    write_reports(program, built, flow, names, reports)

    out_dir.mkdir(parents=True, exist_ok=True)
    entries = sorted(set(built) - gone)
    files = sound_files(entries)
    prototypes = grouped_prototypes(files, emitter.prototype)
    if memory.STATE_OWN:
        prototypes = [own_state.requests(line) for line in prototypes]
        prototypes = high_bytes.prototypes(handbacks.prototypes(products.prototypes(screens.prototypes(prototypes))))
    emitter.layouts.drop_unread(texts.values())
    # (the links' own part, and its projection; with a layout of the C's own the links are the state's members)
    host = emit.host_links.LINKS and not memory.STATE_OWN and not memory.STATE_OWN_LAYOUT
    records = "\n".join(emitter.layouts.declarations())
    state = "\n".join(memory.NOTES.get("state", []) + named.state_declaration()) if memory.STATE else ""
    if memory.STATE_OWN:
        fields, kept = emit.host_links.own_types()
        records = own_state.declarations(records + "\n" + "\n".join(named.state_declaration()),
                                         "\n".join(texts.values()) + screens.used(), fields, kept,
                                         frozenset(getattr(game_profile, "SOUND_COPIED_RECORDS", ())))
        records = screens.declarations(records)
        state = ""
    projection_source, renamed = None, None
    if memory.STATE_OWN_LAYOUT:
        records, state, projection_source, renamed = own_layout.apply(records, state, memory.STATE, texts, game_profile.SOUND_OWN_LAYOUT,
                                                             file_header)
    header = (
        file_header("sound.h", f"the sound program's {'ports, ' if TIMED else ''}variables, tables, structures and functions")
        + f"#ifndef {game_profile.GUARD}_SOUND_H\n#define {game_profile.GUARD}_SOUND_H\n\n"
        + ("#include \"sound/support.h\"\n" if not TIMED or not events.EVENTS else "#include \"timed.h\"\n") + "#include \"sound/layer.h\"\n" * bool(events.EVENTS) + "\n"
        + ("/* the board's I/O ports the program uses */\n" + "\n".join(emitter.port_declarations()) + "\n\n"
           if TIMED else "")
        + "\n".join(named.declarations()) + "\n\n/* data in the program ROM sound_symbols.txt labels */\n"
        + "\n".join(f"#define {name}_ADDRESS 0x{address:04X}u" for address, name in sorted(emitter.data_labels.items()))
        + "\n\n/* the sound program's structures */\n"
        + records + "\n\n"
        + (state + "\n\n" if state else "")
        + "".join(line + "\n" for line in (emit.host_links.declarations() + [""] if host else []))
        + "\n".join(prototypes) + "\n\n#endif\n")
    header = sound_rules.header(header, signatures_changed)
    header = rewrites.header(header, replaced)
    if getattr(game_profile, "SOUND_TIDY", False):
        header = sound_tidy.header(header, getattr(game_profile, "SOUND_LOCAL_NAMES", {}), tidied)
    if renamed:
        header = renamed(header)
    # (a table of the data the C no longer reads, as the profile says, is no longer loaded for it)
    unread = getattr(game_profile, "SOUND_UNREAD_TABLES", ())
    read = re.sub(r"/\*.*?\*/", "", "\n".join(texts.values()), flags=re.S)
    for name in unread:
        if re.search(rf"\b{name}\b", read):
            raise SystemExit(f"SOUND_UNREAD_TABLES: the C reads {name}")
    loaded = [(address, name) for address, name in named.loaded_tables() if name not in unread]
    if TIMED and getattr(game_profile, "SOUND_HEADER_USED_ONLY", False):
        # (no address, port or macro the C does not use; the tables stay, the runtime sets them)
        code = "\n".join(texts.values()) + (emit.host_links.source(file_header) if host else "")
        header = without_unused(header, re.sub(r"/\*.*?\*/", "", code, flags=re.S), [name for _, name in loaded])
    if not TIMED:
        # (the tables and the macros only the chips' runs and the Z80's bus used)
        code = "\n".join(texts.values()) + (emit.host_links.source(file_header) if host else "")
        code = re.sub(r"/\*.*?\*/", "", code, flags=re.S)
        loaded = [(address, name) for address, name in loaded if re.search(rf"\b{name}\b", code)]
        header = without_unused(header, code, [name for _, name in loaded])
    (out_dir / "sound.h").write_text(header, encoding="ascii")
    if projection_source:
        # (the projection is the runtime's, where game_profile.SOUND_PROJECTION_FILE says; a copy written elsewhere
        # keeps its own)
        projection = getattr(game_profile, "SOUND_PROJECTION_FILE", None)
        projection = ROOT / projection if projection and out_dir.resolve() == (ROOT / "src" / "sound").resolve() \
            else out_dir / "sound_projection.c"
        projection.write_text(projection_source, encoding="ascii")
    if not TIME_CALLS:
        texts = {entry: untime.strip(text) for entry, text in texts.items()}
    write_sources(out_dir, files, texts, "sound.h", header=file_header)
    if host:
        # (the links' projection into the state's bytes, the original's: in a file of the runtime where
        # game_profile.SOUND_PROJECTION_FILE names one, from the game's root; a copy written elsewhere keeps its own)
        source = emit.host_links.source(file_header)
        projection = getattr(game_profile, "SOUND_PROJECTION_FILE", None)
        if projection and out_dir.resolve() == (ROOT / "src" / "sound").resolve():
            projection = ROOT / projection
            source = source.replace("host.c", projection.name)
            (out_dir / "host.c").unlink(missing_ok=True)
        else:
            projection = out_dir / "host.c"
        projection.write_text(source, encoding="ascii")
    if loaded or memory.DEVICE_NUMBERS:
        # (and with DEVICE_NUMBERS where each register of the sound board is on the Z80's bus)
        (out_dir / "tables.c").write_text(
            file_header("tables.c", f"the tables the sound program reads by name, which {'the board' if TIMED else 'runtime/src/sound_program.c'} sets"
                        + (", and where its registers are" if memory.DEVICE_NUMBERS else ""))
            + "#include \"sound.h\"\n\n"
            + ("\n".join(own_state.tables(loaded, links.counts(emitter, loaded)) if memory.STATE_OWN else
                         memory.table_registry(loaded, 4, "sound") + links.registry(emitter, loaded)) + "\n"
               if loaded else "")
            + ("\n" + "\n".join(named.device_table()) if memory.DEVICE_NUMBERS else ""),
            encoding="ascii")
    left = sum(len(block.statements) for function in built.values() for block in function.blocks.values())
    gotos = sum(text.count("goto ") for text in texts.values())
    print(f"functions:  {len(entries)} in {out_dir}")
    print(f"statements: {left} ({before - left} dead ones removed)")
    print(f"branches:   {flow.conditions_recovered} now compare values instead of flags")
    print(f"gotos:      {gotos}")
    return 0


def layer_functions(texts, names, layer):
    """Takes the functions named in 'layer' out of 'texts' and hands back their entries; a call of one that is left
    stops the decompile (the profile's rewrites say each as an event of the layer)."""
    gone = set()
    for name in sorted(layer):
        entry = next((entry for entry, named in names.items() if named == name and entry in texts), None)
        if entry is None:
            raise SystemExit(f"SOUND_LAYER_FUNCTIONS: {name} is no function of the C")
        del texts[entry]
        gone.add(entry)
    for entry, text in sorted(texts.items()):
        code = re.sub(r"/\*.*?\*/", "", text, flags=re.S)
        for name in sorted(layer):
            if re.search(rf"\b{name}\b", code):
                raise SystemExit(f"SOUND_LAYER_FUNCTIONS: {names[entry]} still uses {name}")
    return gone


def without_unused(header, code, tables):
    """sound.h's text without the macros and the tables (but 'tables') that neither 'code' nor the rest of it uses,
    the structures of none of them, and the comments over what is left empty."""
    lines = header.split("\n")
    while True:
        text = "\n".join(lines)
        words = Counter(re.findall(r"\w+", re.sub(r"/\*.*?\*/", "", text, flags=re.S)))
        used = set(re.findall(r"\w+", code)) | set(tables)
        kept = []
        for line in lines:
            name = re.match(r"#define (\w+)", line)
            data = re.match(r"extern const void \*(\w+)_data;", line)
            if name and not name[1].endswith("_SOUND_H") and name[1] not in used and words[name[1]] == 1 \
                    or data and data[1] not in tables:
                continue
            kept.append(line)
        if kept == lines:
            break
        lines = kept
    text = "\n".join(lines)
    for record in re.findall(r"^struct (\w+)\n\{", text, re.M):
        if not re.search(rf"\bstruct {record}\b", code) and len(re.findall(rf"\bstruct {record}\b", re.sub(
                r"_Static_assert.*", "", text))) == 1:
            text = re.sub(rf"(/\*(?:(?!\*/).)*\*/\n)?^struct {record}\n\{{.*?^\}};\n\n?", "", text, flags=re.M | re.S)
            text = re.sub(rf"^_Static_assert\([^\n]*\bstruct {record}\b[^\n]*\n", "", text, flags=re.M)
    text = re.sub(r"/\*(?:(?!\*/).)*\*/\n(?=\n)", "", text, flags=re.S)    # (a comment over nothing)
    return re.sub(r"\n{3,}", "\n\n", text).replace("the program ROM's", "the program's data's")


def write_reports(program, built, flow, names, out_dir):
    """build/sound/listing.s, the program's instructions function by function with the names
    sound_symbols.txt gives, and build/sound/index.txt, what each function calls and is called by, the
    shared RAM it reads and writes at fixed addresses and the ports it uses: what naming it works from."""
    labels = {address: symbol.name for address, symbol in program.symbols.items()
              if symbol.kind in ("func", "code", "loop", "data", "jumps")}
    labels.update(names)
    lines = ["; the sound program (epr-15550), function by function: tools/decompile_sound.py"]
    for entry in sorted(program.bodies):
        lines += ["", f"; ---- {names[entry]} ({entry:04X})"]
        for address in sorted(program.bodies[entry]):
            instruction = program.bodies[entry][address]
            raw = " ".join(f"{program.image[(address + offset) & 0xFFFF]:02X}" for offset in range(instruction.length))
            label = labels.get(address) if address != entry else None
            if label:
                lines.append(f"{label}:")
            text = instruction.text
            if instruction.target is not None and instruction.target in labels:
                text += f"    ; {labels[instruction.target]}"
            lines.append(f"  {address:04X}  {raw:<12}  {text}")
    (out_dir / "listing.s").write_text("\n".join(lines) + "\n", encoding="ascii")

    callers = {}
    uses = {}
    for entry, function in built.items():
        callees, reads, writes, ports = set(), set(), set(), set()
        for block in function.blocks.values():
            for statement in block.statements + [block.end]:
                if isinstance(statement, ir.Call):
                    callees |= set(flow.call_targets(statement))
                if isinstance(statement, ir.TailCall):
                    callees.add(statement.target)
                if isinstance(statement, ir.Store) and isinstance(statement.address, ir.Const):
                    writes.add(statement.address.value)
                if isinstance(statement, ir.Effect) and statement.name == "port_out" \
                        and isinstance(statement.args[0], ir.Const):
                    ports.add(f"out {statement.args[0].value:02X}")
                for expression in ir.statement_expressions(statement):
                    for node in ir.walk(expression):
                        if isinstance(node, ir.Load) and isinstance(node.address, ir.Const):
                            reads.add(node.address.value)
                        if isinstance(node, ir.Op) and node.name == "helper:port_in" \
                                and isinstance(node.args[0], ir.Const):
                            ports.add(f"in {node.args[0].value:02X}")
        uses[entry] = (callees, reads, writes, ports)
        for callee in callees:
            callers.setdefault(callee, set()).add(entry)
    lines = ["# FUNCTION (address): callers, callees, shared RAM read and written at fixed addresses, ports",
             "# (tools/decompile_sound.py; computed addresses, such as fields reached through IX and IY, are not listed)"]
    for entry in sorted(built):
        callees, reads, writes, ports = uses[entry]
        lines.append(f"{names[entry]} ({entry:04X})" + ("    never run: the reset and the interrupt do not reach it"
                                                         if entry in program.unreached else
                                                         "    every call written in its caller (SOUND_TABLE_READERS)"
                                                         if entry in links.WRITTEN_IN else ""))
        lines.append("  called by: " + " ".join(sorted(names[c] for c in callers.get(entry, ()))))
        lines.append("  calls:     " + " ".join(sorted(names.get(c, f"{c:04X}") for c in callees)))
        lines.append("  reads:     " + " ".join(f"{a:04X}" for a in sorted(reads)))
        lines.append("  writes:    " + " ".join(f"{a:04X}" for a in sorted(writes)))
        lines.append("  ports:     " + " ".join(sorted(ports)))
    (out_dir / "index.txt").write_text("\n".join(lines) + "\n", encoding="ascii")


def write_timing(program, path):
    """The blocks of the timing model as the C has them (runtime/src/sound_cpu.c), for the reference to
    keep the same time: every block's first instruction, its cycles, its last instruction and that one's
    length, and the extra cycles when its condition takes the longer way; the block moves; the loop's top
    and the interrupt handler."""
    builder = functions.Builder(program)
    lines = ["# the sound program's timing model (tools/decompile_sound.py): see runtime/src/sound_cpu.c",
             f"loop {builder.loop:04X}", f"irq {INTERRUPT_HANDLER:04X}"]
    written = set()    # (a function nothing calls has its own copy of blocks another function has too)
    for entry in sorted(program.entries):
        function = builder.build(entry)
        body = program.bodies[entry]
        for label, block in function.blocks.items():
            if not isinstance(label, int) or label in written:
                continue
            written.add(label)
            last = body[block.addresses[-1]]
            taken, short = functions.timing.cycles(last)
            lines.append(f"block {label:04X} {builder.block_cycles(body, block)} {last.address:04X} {last.length} "
                         f"{taken - short}")
            for address in block.addresses:
                if body[address].mnemonic in ("ldir", "lddr"):
                    lines.append(f"repeat {address:04X}")
    Path(path).write_text("\n".join(lines) + "\n", encoding="ascii")


def whole_page_pops(function):
    """Writes SetReg(pair, (zext(fits(slot >> 8))) << 8) as SetReg(pair, slot): the same value, as the low byte the
    expression leaves out is one the constants proved 0. How many it wrote."""
    found = 0
    for block in function.blocks.values():
        for statement in block.statements:
            value = statement.value if isinstance(statement, ir.SetReg) else None
            if not (isinstance(value, ir.Op) and value.name == "shl" and value.args[1] == ir.Const(8, 8)):
                continue
            inner = pointers.stripped(value.args[0])
            if isinstance(inner, ir.Op) and inner.name == "shr" and isinstance(inner.args[0], ir.Stack) \
                    and isinstance(inner.args[1], ir.Const) and inner.args[1].value == 8:
                statement.value = inner.args[0]
                found += 1
    return found


def main():
    global SYMBOLS
    global TIMED
    global TIME_CALLS
    arguments = sys.argv[1:]
    if "--timed" in arguments:
        arguments.remove("--timed")
        TIMED = TIME_CALLS = True
    out_dir = ROOT / "src" / "sound"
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
    from decompiler import emit as decompiler_emit
    decompiler_emit.CHECKED_JUMPS = "--checks" in arguments
    timing_path = ROOT / "build" / "sound" / "timing.txt"
    if "--timing" in arguments:
        position = arguments.index("--timing")
        timing_path = Path(arguments[position + 1])
        del arguments[position:position + 2]
    configure()
    program = load_program()
    if "--check" in arguments:
        return check(program)
    timing_path.parent.mkdir(parents=True, exist_ok=True)
    write_timing(program, timing_path)
    return write_c(program, out_dir, variables_path)


if __name__ == "__main__":
    sys.exit(main())
