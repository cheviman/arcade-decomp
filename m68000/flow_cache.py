"""
Name:        flow_cache.py
Description: the data flow's solve() (summaries, outputs, narrow, context passes: decompiler/dataflow.py) is kept between
             runs: the next one loads what it settled where its inputs are the same
Version:     0.1.0
Created:     09-12-2026
Modified:    09-12-2026
Author:      Sebastian Toyos

solve() is a function of what the Program holds when it is called and of the code that solves; it writes three
things on the Program (STATE: summaries, exit_live, _users) and nothing else. The key is made from the inputs
themselves, as they are when solve() is called, and not from where they came from:
  - the functions' IR, every field but the function's name (blocks, statements, how each ends, what the passes before
    set on the function: preserved, memory_stack...)
  - everything else the Program holds but its functions, its analysis and `unchanged` (an id() map the IR and the
    options make again): the interrupt handlers, the context registers, the declared results, the inputs that start at
    0, the targets of the calls through slots, the summaries and outputs it starts from (solve() goes on from where
    the last one left them), what handler_registers says
  - the module's settings (every upper case name of decompiler/dataflow.py) and the processor's (decompiler/cpu.py's
    profile but the names it gives things)
  - the code, as analysis_cache.py does it: the files that ran during the solve, and the modules they name, with
    their SHA-256 in the entry
So a round that changes only what the C is called, or says, finds every solve kept: the functions' names, the
comment lines, the names of variables, parameters and locals reach the IR in no field the key reads. Where a line
of symbols.txt does change the IR or what the flow is handed (a function, label or table that moves what the lift or
the analysis finds, a "result" line, a "register" line that makes a register carry), the key changes by itself and
no list of lines has to be right.
The Program's analysis is not an input of solve(): it is read in the Program's constructor (code_pointer_slots, whose
result slot_targets is in the key). While solve() runs the Program's `analysis` is a guard that notes a read of it: a
solve that reads it is run and not kept.

Order: sets are sorted where they are hashed (the strings in them hash differently in each run). The dicts of the IR
are hashed in the order they were made (the lift makes them in a fixed order); the dicts of the flow's own state
(summaries and the like) are sorted, since they are made from sets.

  ARCADE_ANALYSIS_CACHE=off      does not read or write it (the same variable as the analysis')
  ARCADE_ANALYSIS_CACHE=refresh  does not read it, writes it
"""
import functools
import hashlib
import io
import pickle
import sys
import time

from decompiler import cpu
from decompiler import dataflow

from . import analysis_cache as cache

KIND = "flow"
KEEP = 24               # entries kept: a run makes about six (the flow is solved again after the passes that change it)
STATE = ("summaries", "exit_live", "_users")    # what solve() writes on the Program
NOT_INPUTS = ("functions", "analysis", "unchanged") + STATE    # (the state it starts from is hashed apart)
ABSENT = "(absent)"
NAMES_OF_THE_PROFILE = ("register_names", "flag_names", "variable_names", "invalid_jump")
_running = False        # (a solve inside another is the outer one's: it is recorded whole)
RUNS = 0                # the solves that were run, not found (what the checks count)


def order_key(value):
    """What orders the elements of a set the same way in every run: sets and tuples by their elements, the rest by
    its repr (a repr of a set would follow the order the strings hashed in)"""
    if isinstance(value, (set, frozenset)):
        return "S(" + ",".join(sorted(order_key(item) for item in value)) + ")"
    if isinstance(value, tuple):
        return "T(" + ",".join(order_key(item) for item in value) + ")"
    return repr(value)


class Sink:
    def __init__(self):
        self.hash = hashlib.sha256()

    def write(self, data):
        self.hash.update(data)
        return len(data)


class Hasher(pickle.Pickler):
    """pickle's bytes as the hash's input: the same value gives the same bytes in every run, whatever order its sets
    came in, however its strings are shared (no memo), and whatever its dicts were (sort_dicts)"""

    def __init__(self, sink, sort_dicts):
        super().__init__(sink, 5)
        self.fast = True
        self.sort_dicts = sort_dicts

    def persistent_id(self, value):
        if isinstance(value, (set, frozenset)):
            return ("set", type(value).__name__, tuple(sorted(value, key=order_key)))
        if self.sort_dicts and type(value) is dict:
            return ("dict", tuple(sorted(value.items(), key=lambda item: order_key(item[0]))))
        return None


def hash_values(sink, values, sort_dicts):
    hasher = Hasher(sink, sort_dicts)
    for value in values:
        hasher.dump(value)


def function_state(function):
    """What of a function the flow reads: all of it but its name"""
    fields = {name: value for name, value in vars(function).items() if name != "name"}
    return fields


def settings():
    """The module's settings and the processor's, where the flow reads them"""
    module = {name: getattr(dataflow, name) for name in sorted(vars(dataflow))
              if name.isupper() or name in ("KEPT", "REGISTER_PARTS", "FLAGS", "TRACKED")}
    profile = {name: value for name, value in vars(cpu.current).items() if name not in NAMES_OF_THE_PROFILE}
    return module, profile


def key_of(flow):
    sink = Sink()
    sink.write(f"v{cache.VERSION} {sys.version.split()[0]}\n".encode())
    # (the IR: in the order it was made. A function at a time, so that the whole is not in memory twice)
    for entry, function in flow.functions.items():
        hash_values(sink, [entry, function_state(function)], False)
    inputs = {name: value for name, value in vars(flow).items() if name not in NOT_INPUTS}
    starts = {name: getattr(flow, name, ABSENT) for name in STATE}
    module, profile = settings()
    hash_values(sink, [inputs, starts, module, profile], True)
    return sink.hash.hexdigest()[:24]


class Guard:
    """Stands for the Program's analysis while solve() runs: nothing of it is an input, and a read says so"""

    def __init__(self, analysis):
        object.__setattr__(self, "_analysis", analysis)
        object.__setattr__(self, "read", [])

    def __getattr__(self, name):
        self.read.append(name)
        return getattr(self._analysis, name)


def solve_cached(original, flow):
    """flow.solve(), from the cache where its inputs and the code are as they were when it was made"""
    global _running, RUNS
    if _running or cache.mode() == "off":
        RUNS += 1
        return original(flow)
    started = time.time()
    key = key_of(flow)
    spent = time.time() - started
    if cache.mode() != "refresh":
        state = cache.read_entry(KIND, key, {}, label=f"flow cache: solve {key}")
        if state is not None:
            flow.summaries, flow.exit_live = state["summaries"], state["exit_live"]
            if isinstance(state["_users"], str):    # (ABSENT: it had none)
                vars(flow).pop("_users", None)
            else:
                flow._users = state["_users"]
            print(f"flow cache: key made in {spent:.1f} s, solve {key} found", flush=True)
            return None
    _running = True
    RUNS += 1
    real = flow.analysis
    flow.analysis = guard = Guard(real)
    started = time.time()
    try:
        with cache.Recording() as recording:
            original(flow)
    finally:
        flow.analysis = real
        _running = False
    seconds = time.time() - started
    if guard.read:
        print(f"flow cache: solve {key} reads the analysis ({sorted(set(guard.read))}), which is no input of the key: "
              "not kept", flush=True)
        return None
    state = {name: getattr(flow, name, ABSENT) for name in STATE}
    state = cache.write_entry(KIND, key, state, {}, recording, seconds, KEEP, f"flow cache: solve {key}", (__file__,))
    for name, value in state.items():    # (as the entry holds it: the run that makes it and the ones that find it are the same)
        if isinstance(value, str) and value == ABSENT:
            vars(flow).pop(name, None)
        else:
            setattr(flow, name, value)
    print(f"flow cache: key made in {spent:.1f} s, solve {key} run in {seconds:.1f} s", flush=True)
    return None


def install():
    """dataflow.Program.solve keeps its results (the 68000's driver asks for it: m68000/decompile.py configure())"""
    program = dataflow.Program
    if getattr(program.solve, "kept_by_flow_cache", False):
        return
    original = program.solve

    @functools.wraps(original)
    def solve(self):
        return solve_cached(original, self)

    solve.kept_by_flow_cache = True
    solve.original = original
    program.solve = solve
