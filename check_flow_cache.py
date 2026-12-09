"""
Name:        check_flow_cache.py
Description: checks m68000/flow_cache.py on made-up IR: that a solve kept and loaded is the one dataflow.Program.solve
             works out, that it is found where its inputs are the same (whatever the functions are called) and run
             where one is not, and that the key is the same in every process
Version:     0.1.0
Created:     09-12-2026
Modified:    09-12-2026
Author:      Sebastian Toyos

Usage:
  python check_flow_cache.py [PROGRAMS]     PROGRAMS random programs (default 96) in every setting of the flow
                                            (NARROW_OUTPUTS, PASSES_BY_PART, UNCHANGED_PARTS, 1 and 4 threads), and the
                                            cases of invalidation, by hand; 0 when everything holds
  python check_flow_cache.py key SEED       prints the key of the SEED'th program (two runs with different
                                            PYTHONHASHSEED must print the same)
No game is read: the folder of the cache is a temporary one and the processor is the 68000's profile.
"""
import dataclasses
import itertools
import json
import os
import random
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

CORE = Path(__file__).resolve().parent
for candidate in (CORE.parent, CORE.parents[1] / "tools", Path(os.environ.get("GAME_TOOLS", "."))):
    if (candidate / "game_profile.py").is_file():
        sys.path[:0] = [str(CORE), str(candidate)]
        break
else:
    raise SystemExit("game_profile.py not found: GAME_TOOLS=<the game's tools folder>")

from decompiler import cpu  # noqa: E402
from decompiler import dataflow  # noqa: E402
from decompiler import threads  # noqa: E402
from decompiler.function import Block, Function  # noqa: E402
from m68000 import analysis_cache  # noqa: E402
from m68000 import flow_cache  # noqa: E402
from v60 import ir  # noqa: E402

cpu.use(cpu.M68000)
ORIGINAL = dataflow.Program.solve
flow_cache.install()
DATA, ADDRESS = list(range(0, 8)), list(range(8, 15))
failures = []


def check(ok, what):
    print(("ok   " if ok else "FAIL ") + what)
    if not ok:
        failures.append(what)


class Analysis:
    """What dataflow.Program asks of the program's analysis in its constructor"""

    def __init__(self):
        self.pointer_writes = []
        self.table_writes = []
        self.pointer_tables = {}
        self.table_targets = {}
        self.symbols = {}


def reg(index):
    return ir.Reg(index, 32)


def random_program(seed):
    """(functions, interrupt handlers): a made-up program of 3 to 14 functions, in the shapes the flow reads"""
    rng = random.Random(seed)
    entries = [0x1000 + 0x100 * number for number in range(rng.randint(3, 14))]
    functions = {}
    for entry in entries:
        blocks = {}
        labels = [entry + 2 * number for number in range(rng.randint(1, 4))]
        for position, label in enumerate(labels):
            statements = []
            for _ in range(rng.randint(0, 6)):
                choice = rng.random()
                index = rng.choice(DATA + ADDRESS)
                if choice < 0.2:
                    statements.append(ir.SetReg(index, ir.op("add", [reg(rng.choice(DATA)), ir.const(rng.randint(0, 9))], 32)))
                elif choice < 0.3:
                    statements.append(ir.SetReg(index, ir.const(rng.randint(0, 1 << 20))))
                elif choice < 0.4:
                    statements.append(ir.SetReg(index, ir.op("and", [reg(index), ir.const(rng.choice((0xFFFFFF00, 0xFFFF0000, 0xFF)))], 32)))
                elif choice < 0.5:
                    statements.append(ir.SetReg(index, ir.op("or", [reg(index), ir.const(rng.choice((0x80, 0x8000)))], 32)))
                elif choice < 0.6:
                    statements.append(ir.SetFlag(rng.choice(("z", "s", "ov", "cy", "x")), ir.op("eq", [reg(index), ir.const(0)], 1)))
                elif choice < 0.7:
                    name = f"t{len(statements)}"
                    statements.append(ir.SetTemp(ir.Temp(name, 16), ir.Load(reg(rng.choice(ADDRESS)), 16)))
                    statements.append(ir.SetReg(index, ir.zext(ir.Temp(name, 16), 32)))
                elif choice < 0.75:
                    statements.append(ir.Store(reg(rng.choice(ADDRESS)), reg(index), 16))
                elif choice < 0.95:
                    statements.append(ir.Call(target=rng.choice(entries)))
                else:
                    statements.append(ir.Effect("frame_wait", ()))
            if position == len(labels) - 1:
                end = ir.Return() if rng.random() < 0.8 else ir.TailCall(target=rng.choice(entries))
            elif rng.random() < 0.5:
                end = ir.Goto(labels[position + 1])
            else:
                end = ir.Branch(ir.Flag(rng.choice(("z", "s", "cy"))), labels[position + 1], rng.choice(labels))
            for statement in statements:
                statement.origin = label
            blocks[label] = Block(label, statements, end, [label])
        function = Function(entry, f"function_{entry:X}", blocks)
        if rng.random() < 0.3:
            function.preserved = {rng.choice(ADDRESS)}
        functions[entry] = function
    return functions, rng.sample(entries, rng.randint(0, 2))


def make(seed, context=(15,)):
    functions, handlers = random_program(seed)
    flow = dataflow.Program(functions, Analysis(), handlers, context)
    if len(functions) > 4:
        flow.declared = {sorted(functions)[-1]: {0}}
    return flow


def state_of(flow):
    """What solve() settled, as values: each summary's key, the outputs, the list of users"""
    users = getattr(flow, "_users", None)
    return ({entry: summary.key() for entry, summary in flow.summaries.items()}, dict(flow.exit_live),
            None if users is None else {entry: set(found) for entry, found in users.items()})


def put_back(flow):
    """What the passes between two solves do: a function puts back a register"""
    function = flow.functions[sorted(flow.functions)[0]]
    function.preserved = set(getattr(function, "preserved", ())) | {9}


def sequence(seed, solver):
    """solve, a function changes, solve again from where it was (as m68000/decompile.py's analyse() goes on)"""
    flow = make(seed)
    solver(flow)
    before = state_of(flow)
    put_back(flow)
    solver(flow)
    return before, state_of(flow)


def setting(narrow, parts, unchanged):
    dataflow.WORKLIST = True
    dataflow.NARROW_OUTPUTS, dataflow.PASSES_BY_PART, dataflow.UNCHANGED_PARTS = narrow, parts, unchanged


def fresh_cache():
    folder = Path(tempfile.mkdtemp(prefix="flow_cache_check_"))
    analysis_cache.CACHE_DIR = folder
    return folder


def runs_of(action):
    before = flow_cache.RUNS
    result = action()
    return flow_cache.RUNS - before, result


def inputs_digest(flow):
    """What the Program holds apart from what solve() writes (the functions, the options, the inputs): its hash"""
    sink = flow_cache.Sink()
    for entry, function in flow.functions.items():
        flow_cache.hash_values(sink, [entry, vars(function)], False)
    flow_cache.hash_values(sink, [{name: value for name, value in vars(flow).items()
                                   if name not in flow_cache.NOT_INPUTS and name != "analysis"}], True)
    return sink.hash.hexdigest()


def equivalence(count):
    combos = list(itertools.product((False, True), (False, True), (False, True), (1, 4)))
    for seed in range(count):
        narrow, parts, unchanged, workers = combos[seed % len(combos)]
        setting(narrow, parts, unchanged)
        threads.COUNT = workers
        label = f"program {seed} (narrow {narrow}, parts {parts}, unchanged {unchanged}, {workers} threads)"
        expected = sequence(seed, lambda flow: ORIGINAL(flow))
        folder = fresh_cache()
        try:
            ran_first, wrote = runs_of(lambda: sequence(seed, lambda flow: flow.solve()))
            ran_second, found = runs_of(lambda: sequence(seed, lambda flow: flow.solve()))
        finally:
            shutil.rmtree(folder, ignore_errors=True)
        ok = wrote == expected and found == expected and (ran_first, ran_second) == (2, 0)
        check(ok, f"{label}: run twice then found, the same as the original")
        flow = make(seed)
        before = inputs_digest(flow)
        ORIGINAL(flow)
        check(inputs_digest(flow) == before, f"{label}: solve changes nothing but summaries, exit_live and _users")
    threads.COUNT = 1


def by_hand():
    setting(True, True, True)
    seed = 7
    folder = fresh_cache()
    try:
        def solve(flow=None):
            flow = flow or make(seed)
            flow.solve()
            return flow
        reference = make(seed)
        ORIGINAL(reference)
        expected = state_of(reference)

        ran, flow = runs_of(solve)
        check(ran == 1 and state_of(flow) == expected, "first solve runs and is the original's")
        ran, flow = runs_of(solve)
        check(ran == 0 and state_of(flow) == expected, "second solve is found")

        flow = make(seed)
        for function in flow.functions.values():
            function.name = "renamed_" + function.name
        ran, _ = runs_of(lambda: solve(flow))
        check(ran == 0, "every function with another name: found (the name is no input)")

        flow = make(seed)
        flow.declared = {}
        ran, _ = runs_of(lambda: solve(flow))
        check(ran == 1, "no declared result: run (it is an input)")
        flow = make(seed)
        flow.zeroed = {sorted(flow.functions)[0]: {("r", 3)}}
        ran, _ = runs_of(lambda: solve(flow))
        check(ran == 1, "an input that starts at 0: run")
        flow = make(seed)
        flow.handler_registers = frozenset(range(15))
        ran, _ = runs_of(lambda: solve(flow))
        check(ran == 1, "handler_registers: run")
        ran, _ = runs_of(lambda: solve(make(seed, context=(15, 14))))
        check(ran == 1, "another context register: run")

        flow = make(seed)
        entry = sorted(flow.functions)[0]
        label = next(iter(flow.functions[entry].blocks))
        flow.functions[entry].blocks[label].statements.append(ir.SetReg(3, ir.const(1)))
        ran, flow = runs_of(lambda: solve(flow))
        expected_changed = make(seed)
        expected_changed.functions[entry].blocks[label].statements.append(ir.SetReg(3, ir.const(1)))
        ORIGINAL(expected_changed)
        check(ran == 1 and state_of(flow) == state_of(expected_changed), "a statement more in one function: run, and the original's")
        flow = make(seed)
        flow.functions[entry].blocks[label].statements.append(ir.SetReg(3, ir.const(1)))
        ran, _ = runs_of(lambda: solve(flow))
        check(ran == 0, "  and found the next time")
        flow = make(seed)
        flow.functions[entry].preserved = {12}
        ran, _ = runs_of(lambda: solve(flow))
        check(ran == 1, "a field the passes set on a function (preserved): run")

        dataflow.NARROW_OUTPUTS = False
        ran, _ = runs_of(solve)
        check(ran == 1, "NARROW_OUTPUTS off: run")
        dataflow.NARROW_OUTPUTS = True
        ran, _ = runs_of(solve)
        check(ran == 0, "  and on again: found")
        dataflow.HANDLER_SLOTS = (8,)
        ran, _ = runs_of(solve)
        dataflow.HANDLER_SLOTS = ()
        check(ran == 1, "HANDLER_SLOTS: run")

        original_profile = cpu.current
        cpu.use(dataclasses.replace(original_profile, variable_names={**original_profile.variable_names, 3: "other_name"}))
        ran, _ = runs_of(solve)
        check(ran == 0, "the processor's profile with another variable name: found (the names are no input)")
        cpu.use(dataclasses.replace(original_profile, registers=original_profile.registers + (20,)))
        ran, _ = runs_of(solve)
        check(ran == 1, "the processor's profile with another register: run")
        cpu.use(original_profile)
        ran, _ = runs_of(solve)
        check(ran == 0, "  and the first one again: found")

        # the solve from the state another left (the second of a run), the state being an input
        flow = make(seed)
        flow.solve()
        put_back(flow)
        flow.exit_live = {}
        ran, _ = runs_of(lambda: solve(flow))
        check(ran == 1, "a solve that starts from other outputs (exit_live) than the last one left: run")

        # what the entry says
        entries = sorted(Path(folder).glob("flow_*.json"))
        files = json.loads(entries[0].read_text(encoding="utf-8"))["files"]
        names = set(files)
        needed = {f"core:{name}" for name in ("decompiler/dataflow.py", "decompiler/cpu.py", "v60/ir.py",
                                              "m68000/flow_cache.py", "m68000/analysis_cache.py")}
        check(needed <= names, f"the entry depends on the flow's code and the cache's ({sorted(names)})")
        later = {f"core:{name}" for name in ("m68000/lift.py", "m68000/function.py", "m68000/analysis.py",
                                             "m68000/decompile.py", "decompiler/pointers.py", "decompiler/emit.py",
                                             "decompiler/carried.py", "decompiler/signatures.py", "decompiler/cleanup.py")}
        check(not names & later, "and on none of the passes that come after it, the lift or the analysis")

        # a file the solve ran changed: the entry is not used
        dataflow_name = next(name for name in json.loads(entries[0].read_text(encoding="utf-8"))["files"]
                             if name.endswith("dataflow.py"))
        keys = [path for path in Path(folder).glob("flow_*.json")]
        for path in keys:
            body = json.loads(path.read_text(encoding="utf-8"))
            body["files"][dataflow_name] = "0" * 64
            path.write_text(json.dumps(body), encoding="utf-8")
        ran, _ = runs_of(solve)
        check(ran == 1, "dataflow.py with another SHA-256 in the entry: run")
        ran, _ = runs_of(solve)
        check(ran == 0, "  and the entry made again: found")

        for path in Path(folder).glob("flow_*.pkl"):
            path.write_bytes(path.read_bytes()[:40])
        ran, flow = runs_of(solve)
        check(ran == 1 and state_of(flow) == expected, "entries cut short: run, and the original's")

        # a solve that reads the program's analysis is no one to keep
        class Peeking(dataflow.Program):
            def outputs(self):
                self.analysis.pointer_writes
                return super().outputs()
        count_before = len(list(Path(folder).glob("flow_*.json")))
        flow = Peeking(random_program(seed)[0], Analysis(), [], (15,))
        ran, _ = runs_of(lambda: flow.solve())
        flow = Peeking(random_program(seed)[0], Analysis(), [], (15,))
        ran_again, _ = runs_of(lambda: flow.solve())
        check(ran == 1 and ran_again == 1, "a solve that reads the analysis: run each time, not kept")
        check(isinstance(flow.analysis, Analysis), "  and the Program has its analysis back")

        os.environ["ARCADE_ANALYSIS_CACHE"] = "off"
        before = sorted(path.name for path in Path(folder).glob("*"))
        ran, _ = runs_of(solve)
        check(ran == 1 and before == sorted(path.name for path in Path(folder).glob("*")), "off: run, nothing written")
        os.environ["ARCADE_ANALYSIS_CACHE"] = "refresh"
        ran, _ = runs_of(solve)
        check(ran == 1, "refresh: run, and written")
        os.environ["ARCADE_ANALYSIS_CACHE"] = "on"
        ran, _ = runs_of(solve)
        check(ran == 0, "on again: found")
    finally:
        os.environ["ARCADE_ANALYSIS_CACHE"] = "on"
        shutil.rmtree(folder, ignore_errors=True)


def keys_across_processes():
    seeds = (3, 5)
    keys = {}
    for hashseed in ("1", "2", "random"):
        environment = {**os.environ, "PYTHONHASHSEED": hashseed}
        keys[hashseed] = [subprocess.run([sys.executable, str(Path(__file__)), "key", str(seed)], capture_output=True,
                                         text=True, env=environment).stdout.strip() for seed in seeds]
    check(len({tuple(value) for value in keys.values()}) == 1 and keys["1"][0] != keys["1"][1] and all(keys["1"]),
          f"the key is the same in processes with other hash seeds, and another program's is another ({keys['1']})")


def main(arguments):
    if arguments[:1] == ["key"]:
        setting(True, True, False)
        print(flow_cache.key_of(make(int(arguments[1]))))
        return 0
    equivalence(int(arguments[0]) if arguments else 96)
    by_hand()
    keys_across_processes()
    print("OK" if not failures else f"FAILED: {len(failures)}")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
