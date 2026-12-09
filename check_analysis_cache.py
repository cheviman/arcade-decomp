"""
Name:        check_analysis_cache.py
Description: checks m68000/analysis_cache.py: that a Program loaded from the cache is the one the analysis builds, and
             that the cache is not used where the analysis would give another
Version:     0.1.0
Created:     09-12-2026
Modified:    09-12-2026
Author:      Sebastian Toyos

Usage:
  python check_analysis_cache.py selftest                 the cache's rules on a made-up program (seconds): a hit,
                                                          and a miss for each thing the entry depends on
  python check_analysis_cache.py run OUT.json [--text DIR] [--scramble]
                                                          the game's 68000 analysis alone (m68000/decompile.py's
                                                          configure() and load_program(), nothing else), what it
                                                          takes and a digest of what it holds, by attribute
                                                          (ARCADE_ANALYSIS_CACHE=off|refresh|on picks the way)
  python check_analysis_cache.py compare A.json B.json    the two runs' digests: the same, or what differs

The digest is of a serialization that walks the object the way pickle does not need to: each attribute of the Program
and of its Found, each container in its own order (dicts as built, lists, sets in the order they iterate: 'ordered';
and by their sorted elements: 'sorted'), each object by its fields, each shared container once (the second time it
is met is a reference to the first). Run both with the same PYTHONHASHSEED (0) and the order of the sets of tuples
and strings is comparable too.
"""
import contextlib
import hashlib
import json
import os
import shutil
import sys
import tempfile
import time
from pathlib import Path

CORE = Path(__file__).resolve().parent


def game_tools():
    """The folder with the game's game_profile.py: this core's parent when it is the game's tools/core, else the
    tools/ of the game this worktree is in (build/<name> two folders below the game's root)"""
    for candidate in (CORE.parent, CORE.parents[1] / "tools", Path(os.environ.get("GAME_TOOLS", "."))):
        if (candidate / "game_profile.py").is_file():
            return candidate
    raise SystemExit("game_profile.py not found: GAME_TOOLS=<the game's tools folder>")


# ---- the serialization ----

class Walker:
    def __init__(self, ordered, text=None):
        self.ordered = ordered
        self.memo = {}
        self.hash = hashlib.sha256()
        self.text = text
        self.count = 0

    def emit(self, *token):
        line = " ".join(map(str, token))
        self.hash.update(line.encode("utf-8", "backslashreplace"))
        self.hash.update(b"\n")
        self.count += 1
        if self.text is not None:
            self.text.write(line + "\n")

    def walk(self, value, depth=0):
        kind = type(value)
        if value is None or kind in (bool, int, float, complex):
            self.emit("v", kind.__name__, repr(value))
            return
        if kind in (str, bytes):
            self.emit("v", kind.__name__, repr(value) if kind is str else value.hex())
            return
        if isinstance(value, tuple) or kind is frozenset:
            if isinstance(value, tuple):
                self.emit("T", kind.__qualname__, len(value))
                for item in value:
                    self.walk(item, depth + 1)
            else:
                self.emit("F", len(value))
                for item in self.in_order(value):
                    self.walk(item, depth + 1)
            return
        if isinstance(value, (types_module, types_function, type)):
            self.emit("n", getattr(value, "__qualname__", getattr(value, "__name__", repr(type(value)))))
            return
        identity = id(value)
        if identity in self.memo:
            self.emit("R", self.memo[identity])
            return
        self.memo[identity] = len(self.memo)
        if isinstance(value, dict):
            self.emit("D", kind.__name__, len(value))
            for key, item in value.items():
                self.walk(key, depth + 1)
                self.walk(item, depth + 1)
        elif isinstance(value, (list, collections_deque)):
            self.emit("L", kind.__name__, len(value))
            for item in value:
                self.walk(item, depth + 1)
        elif isinstance(value, (set,)):
            self.emit("S", len(value))
            for item in self.in_order(value):
                self.walk(item, depth + 1)
        else:
            fields = {}
            for owner in reversed(kind.__mro__):
                for name in getattr(owner, "__slots__", ()):
                    if hasattr(value, name):
                        fields[name] = getattr(value, name)
            fields.update(getattr(value, "__dict__", {}))
            self.emit("O", kind.__module__, kind.__qualname__, len(fields))
            for name in sorted(fields):
                self.emit("a", name)
                self.walk(fields[name], depth + 1)

    def in_order(self, items):
        if self.ordered:
            return list(items)
        return sorted(items, key=repr)


import collections  # noqa: E402
import types  # noqa: E402
collections_deque = collections.deque
types_module = types.ModuleType
types_function = (types.FunctionType, types.BuiltinFunctionType, types.MethodType)


def digest(value, ordered, text=None):
    walker = Walker(ordered, text)
    walker.walk(value)
    return walker.hash.hexdigest(), walker.count


def describe(program, text_folder=None):
    """{name: (ordered digest, sorted digest, tokens)} of each attribute of the Program, of its analysis, and all"""
    sys.setrecursionlimit(100000)
    result = {}
    parts = {f"program.{name}": value for name, value in vars(program).items() if name != "analysis"}
    parts.update({f"analysis.{name}": value for name, value in vars(program.analysis).items()})
    for name, value in sorted(parts.items()):
        text = open(Path(text_folder) / f"{name}.txt", "w", encoding="utf-8") if text_folder else None
        with text if text is not None else contextlib.nullcontext():
            ordered, tokens = digest(value, True, text)
        result[name] = {"ordered": ordered, "sorted": digest(value, False)[0], "tokens": tokens}
    ordered, tokens = digest(program, True)
    result["(all)"] = {"ordered": ordered, "sorted": digest(program, False)[0], "tokens": tokens}
    return result


# ---- the game's analysis alone ----

def run(arguments):
    out = Path(arguments[0])
    text_folder = arguments[arguments.index("--text") + 1] if "--text" in arguments else None
    if text_folder:
        Path(text_folder).mkdir(parents=True, exist_ok=True)
    tools = game_tools()
    sys.path[:0] = [str(CORE), str(tools)]
    import game_profile
    import register_calls    # (it puts the game's tools/core first: this core goes before it again)
    for name in [name for name, module in sys.modules.items()
                 if str(getattr(module, "__file__", "")).startswith(str(tools / "core"))]:
        del sys.modules[name]
    sys.path[:0] = [str(CORE)]
    from m68000 import decompile as driver
    from m68000 import function
    if Path(function.__file__).resolve().parent.parent != CORE:
        raise SystemExit(f"the analysis that runs is {function.__file__}, not this core's")

    # (tools/decompile.py's: the targets of the calls through a register are register_calls.py's too)
    extra = {}
    found_targets = function.Found.targets

    def targets(self, address):
        found = found_targets(self, address)
        if address not in game_profile.REGISTER_CALLS:
            return found
        if not extra:
            extra.update(register_calls.resolve(self.image))
        return sorted(set(found) | set(extra[address]))

    function.Found.targets = targets
    if "--scramble" in arguments:
        # (every name of symbols.txt's func, code and data lines another one, "unreached_" kept: the analysis must come
        # out the same but for the names; the calls= of a code line follows the data symbol it names)
        import dataclasses
        loaded = driver.analysis.load_symbols

        def scrambled(path):
            symbols = loaded(path)
            new = {address: (f"unreached_{address:06X}" if symbol.name.startswith("unreached_") else f"scrambled_{address:06X}")
                   for address, symbol in symbols.items()}
            old_to_new = {symbol.name: new[address] for address, symbol in symbols.items()}
            return {address: symbol._replace(name=new[address], calls=old_to_new.get(symbol.calls, symbol.calls))
                    for address, symbol in symbols.items()}
        driver.analysis.load_symbols = scrambled
    driver.configure()
    started = time.time()
    program = driver.load_program(Path(game_profile.ROOT / "rom"))
    seconds = time.time() - started
    print(f"analysis:   {len(program.entries)} functions, {seconds:.0f} s ({os.environ.get('ARCADE_ANALYSIS_CACHE', 'on')})",
          flush=True)
    started = time.time()
    described = describe(program, text_folder)
    print(f"serialized in {time.time() - started:.0f} s", flush=True)
    out.write_text(json.dumps({"seconds": seconds, "mode": os.environ.get("ARCADE_ANALYSIS_CACHE", "on"),
                               "hashseed": os.environ.get("PYTHONHASHSEED"), "functions": len(program.entries),
                               "instructions": len(program.analysis.instructions), "digests": described},
                              indent=1, sort_keys=True), encoding="utf-8")
    return 0


def compare(arguments):
    first, second = (json.loads(Path(path).read_text(encoding="utf-8")) for path in arguments[:2])
    print(f"A: {first['mode']:8} {first['seconds']:7.1f} s   {first['functions']} functions, {first['instructions']} instructions")
    print(f"B: {second['mode']:8} {second['seconds']:7.1f} s   {second['functions']} functions, {second['instructions']} instructions")
    differences = 0
    for name in sorted(set(first["digests"]) | set(second["digests"])):
        one, two = first["digests"].get(name), second["digests"].get(name)
        if one is None or two is None:
            print(f"  {name}: only in {'A' if two is None else 'B'}")
            differences += 1
            continue
        for way in ("ordered", "sorted"):
            if one[way] != two[way]:
                print(f"  {name}: {way} digests differ ({one['tokens']} / {two['tokens']} tokens)")
                differences += 1
    if differences:
        print(f"DIFFERENT: {differences} digests")
        return 1
    print(f"THE SAME: {len(first['digests'])} attributes (ordered and sorted), {first['digests']['(all)']['tokens']} tokens")
    return 0


# ---- the cache's rules, on a made-up program ----

def selftest():
    folder = Path(tempfile.mkdtemp(prefix="analysis_cache_test_"))
    tools = game_tools()
    sys.path[:0] = [str(CORE), str(tools)]
    import game_profile
    from m68000 import analysis_cache as cache
    failures = []

    def expect(name, condition):
        print(("ok   " if condition else "FAIL ") + name)
        if not condition:
            failures.append(name)

    try:
        cache.CACHE_DIR = folder / "cache"
        cache.KEEP = 10
        module_file = folder / "fake_dependency.py"
        data_file = folder / "fake_data.txt"
        module_file.write_text("FACTOR = 3\n\ndef scaled(value):\n    return value * FACTOR\n", encoding="utf-8")
        data_file.write_text("10\n", encoding="utf-8")
        sys.path.insert(0, str(folder))
        import fake_dependency

        class Fake:
            """A program of a made-up kind: its analysis uses a module and reads a file"""
            runs = 0

            def __init__(self, image, symbols):
                state = cache.load(self, image, symbols)
                if state is not None:
                    vars(self).update(state)
                    return
                started = time.time()
                with cache.Recording() if cache.mode() != "off" else contextlib.nullcontext() as recording:
                    self.analyse(image, symbols)
                if recording is not None:
                    cache.store(self, image, symbols, recording, time.time() - started)

            def analyse(self, image, symbols):
                Fake.runs += 1
                self.image, self.symbols = image, symbols
                self.items = {n: {n, n + 1} for n in range(5)}
                self.shared = [self.items[0], self.items[0]]
                self.total = fake_dependency.scaled(int(data_file.read_text().strip()))

        image = bytes(range(200))
        from disassemble import Symbol
        symbols = {0x1000: Symbol("func", "a", None, None)}
        reload_module = __import__("importlib").reload

        def make(image=image, symbols=symbols):
            before = Fake.runs
            program = Fake(image, symbols)
            return program, Fake.runs != before

        first, ran = make()
        expect("first run: analyses", ran and first.total == 30)
        second, ran = make()
        expect("second run: from the cache", not ran and second.total == 30)
        expect("  same content", vars(second).keys() == vars(first).keys() and second.items == first.items
               and second.shared == first.shared)
        expect("  the sharing between its containers is kept", second.shared[0] is second.shared[1] is second.items[0])
        expect("  the caller's image and symbols are the ones it holds", second.image is image and second.symbols is symbols)
        expect("  a set keeps its iteration order", all(list(second.items[n]) == list(first.items[n]) for n in range(5)))
        files = json.loads(next(cache.CACHE_DIR.glob("analysis_*.json")).read_text(encoding="utf-8"))["files"]
        expect("  the entry names the module it used and the file it read",
               any(name.endswith("fake_dependency.py") for name in files) and any(name.endswith("fake_data.txt") for name in files))
        expect("  and not the interpreter's files", not any("Lib" in name and "site-packages" in name for name in files))

        _, ran = make(image=image + b"\x00")
        expect("another image: analyses", ran)
        _, ran = make(symbols={0x1000: Symbol("code", "a", None, None)})
        expect("other symbols (another kind): analyses", ran)
        _, ran = make(symbols={0x1000: Symbol("func", "another_name", None, None)})
        expect("a symbol with another name: from the cache (the names are made again)", not ran)
        _, ran = make(symbols={0x1000: Symbol("func", "unreached_a", None, None)})
        expect("  but not one that starts unreached_ (Program.unreached)", ran)
        _, ran = make()
        expect("the first image and symbols again: from the cache", not ran)

        data_file.write_text("20\n", encoding="utf-8")
        program, ran = make()
        expect("a file the analysis reads changed: analyses, with the new value", ran and program.total == 60)
        program, ran = make()
        expect("  and is kept again", not ran and program.total == 60)

        module_file.write_text("FACTOR = 4\n\ndef scaled(value):\n    return value * FACTOR\n", encoding="utf-8")
        reload_module(fake_dependency)
        program, ran = make()
        expect("a module the analysis runs changed: analyses, with the new value", ran and program.total == 80)

        entry = next(path for path in cache.CACHE_DIR.glob("analysis_*.pkl") if path.stat().st_mtime == max(
            other.stat().st_mtime for other in cache.CACHE_DIR.glob("analysis_*.pkl")))
        entry.write_bytes(entry.read_bytes()[:50])
        program, ran = make()
        expect("an entry cut short: analyses", ran and program.total == 80)

        os.environ["ARCADE_ANALYSIS_CACHE"] = "off"
        before = sorted(path.name for path in cache.CACHE_DIR.glob("*"))
        _, ran = make()
        expect("off: analyses and writes nothing", ran and before == sorted(path.name for path in cache.CACHE_DIR.glob("*")))
        os.environ["ARCADE_ANALYSIS_CACHE"] = "refresh"
        _, ran = make()
        expect("refresh: analyses (and writes)", ran)
        os.environ["ARCADE_ANALYSIS_CACHE"] = "on"
        _, ran = make()
        expect("on again: from the cache", not ran)

        cache.KEEP = 3
        for number in range(cache.KEEP + 2):
            make(image=bytes([number]) * 10)
        expect(f"no more than {cache.KEEP} entries are kept", len(list(cache.CACHE_DIR.glob("analysis_*.json"))) == cache.KEEP
               and len(list(cache.CACHE_DIR.glob("analysis_*.pkl"))) == cache.KEEP)
        expect("no temporary file is left", not list(cache.CACHE_DIR.glob("*.tmp")))
    finally:
        shutil.rmtree(folder, ignore_errors=True)
    print("OK" if not failures else f"FAILED: {failures}")
    return 1 if failures else 0


if __name__ == "__main__":
    command = sys.argv[1] if len(sys.argv) > 1 else ""
    if command == "selftest":
        sys.exit(selftest())
    if command == "run" and len(sys.argv) > 2:
        sys.exit(run(sys.argv[2:]))
    if command == "compare" and len(sys.argv) > 3:
        sys.exit(compare(sys.argv[2:]))
    print(__doc__)
    sys.exit(2)
