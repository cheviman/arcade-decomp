"""
Name:        analysis_cache.py
Description: the 68000's static analysis is kept between runs: m68000/function.py's Program.__init__ (the walk of
             the program from its entry points, 10 to 14 minutes in one thread) is done once for what it was done
             from, and the next run loads the result
Version:     0.1.0
Created:     09-12-2026
Modified:    09-12-2026
Author:      Sebastian Toyos

What a Program holds after __init__ is a function of three things, and the cache is keyed by them:
  - the program's bytes (the image), and the symbols the analysis is handed (what disassemble.load_symbols read: the
    kind, layout and calls= of each address, but not its name: the lines of symbols.txt that name variables, locals
    and the like do not reach it, the names of the functions only give the C its names, which the Program makes again
    where it loads the entry, and a names round keeps the cache)
  - the game's profile, tools/game_profile.py, which every constant of the analysis comes from
  - the code that does the analysis, and the files it reads while it does it. These are not listed here: the run
    that makes the cache watches itself (sys.monitoring: the code objects that run; the dis of each one: the
    modules and the names it looks up in them; sys.addaudithook: the files it opens), and the entry keeps the SHA-256
    of each of those files. The next run uses the entry only if every one of them is the same. So a change to
    tools/register_calls.py or the assets it reads invalidates it as soon as the analysis starts to use them, and a
    change to lift.py or the decompiler's passes, which the analysis never runs, does not
Anything that differs makes another entry (the key is in its name) or a new one over the old (the files it
depends on): the cache is never used with a result that could be another. Entries are in <game root>/build/cache/
(analysis_<key>.pkl and .json beside it, the three newest of a game's kept); delete the folder or the files and the
next run makes them.

  ARCADE_ANALYSIS_CACHE=off      does not read or write it: the analysis runs as it always did
  ARCADE_ANALYSIS_CACHE=refresh  does not read it, writes it: the analysis runs and the entry is made again
  (anything else, or not set)    on

The entries are the program's own build output, in the game's build/ folder, written and read by this tool: pickle is
what keeps the objects' shape, and an entry is read only where its name and its inside have the key of what it was made
from (nothing is fetched from anywhere else).
The loaded Program is another object from the one the analysis builds, with the same content: pickle keeps every
dict's and list's order and the sharing between them, and the image and the symbols the caller passed are the ones it
holds (persistent ids: they are not stored). A set is made again from its elements in the order it iterated, and its
iteration order can come out another one (CPython's sets order their elements by where they hash, and where one
lands depends on the order they were added in): so the run that makes an entry goes on with the entry's copy too, and
the first run with the cache and every one after it are the same run. The sets that differ from the no-cache run's
are only iterated by the code that goes on in sorted order or asks if something is in them (check_analysis_cache.py
lists them: 'ordered' and 'sorted' digests), and the C that comes out is what tells.
"""
import dis
import hashlib
import io
import json
import os
import pickle
import sys
import time
import types
from pathlib import Path

import game_profile

VERSION = 1             # of the entry's layout: another one is another key
KEEP = 3                # entries kept per game
MONITOR_TOOL = 4        # sys.monitoring tool id (0 to 5 are free to use; 0 is the debugger's)
CACHE_DIR = game_profile.ROOT / "build" / "cache"
CORE_ROOT = Path(__file__).resolve().parents[1]    # the core that runs (tools/core, or a checkout of its branch)
PROTOCOL = 5

_opened = None          # the files the analysis opens, while it is recorded (a hook cannot be removed: it stops adding)
_hook_installed = False


def mode():
    setting = os.environ.get("ARCADE_ANALYSIS_CACHE", "").strip().lower()
    return setting if setting in ("off", "refresh") else "on"


def digest_file(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def symbols_view(symbols):
    """What of the symbols the analysis reads: every field but the name (of a function or a table: it is read only to
    give the C function its name, Program.name_entries, which is made again where the entry is loaded), and whether a
    function's name starts "unreached_" (Program.unreached)"""
    return [(address, *(getattr(symbol, field) for field in symbol._fields if field != "name"),
             symbol.kind == "func" and symbol.name.startswith("unreached_"))
            for address, symbol in sorted(symbols.items())]


def key_of(cls, image, symbols):
    """What the analysis of 'image' with 'symbols', by class 'cls', is made from, besides the code it runs"""
    parts = [f"v{VERSION}", f"{cls.__module__}.{cls.__qualname__}", sys.version.split()[0],
             hashlib.sha256(bytes(image)).hexdigest(),
             hashlib.sha256(repr(symbols_view(symbols)).encode()).hexdigest(),
             digest_file(game_profile.__file__)]
    return hashlib.sha256("\n".join(parts).encode()).hexdigest()[:24]


def paths_of(kind, key):
    return CACHE_DIR / f"{kind}_{key}.pkl", CACHE_DIR / f"{kind}_{key}.json"


def relative(path):
    """How an entry names a file: from the core's folder where it is in it ("core:m68000/analysis.py": the entry is
    of the code that runs, wherever its checkout is), else from the game's root, else as it is"""
    path = Path(path).resolve()
    for prefix, base in (("core:", CORE_ROOT), ("", game_profile.ROOT.resolve())):
        try:
            return prefix + path.relative_to(base).as_posix()
        except ValueError:
            pass
    return path.as_posix()


def absolute(name):
    if name.startswith("core:"):
        return CORE_ROOT / name[5:]
    path = Path(name)
    return path if path.is_absolute() else game_profile.ROOT / path


# ---- what the analysis depends on ----

def python_file(path):
    """Whether the file is of the program's code and not of the interpreter's (the standard library, packages)"""
    if not path or not path.endswith(".py") or path.startswith("<"):
        return False
    resolved = Path(path).resolve()
    return not any(base and str(resolved).startswith(str(Path(base).resolve())) for base in (sys.prefix, sys.base_prefix))


def audit(event, arguments):
    if event == "open" and _opened is not None:
        path = arguments[0]
        if isinstance(path, (str, os.PathLike)):
            _opened.add(os.fspath(path))


class Recording:
    """Watches a run: the code objects that run (once each: the callback disables its own event) and the files
    that are opened"""

    def __enter__(self):
        global _opened, _hook_installed
        self.codes = {}
        self.files = set()
        _opened = self.files
        if not _hook_installed:
            sys.addaudithook(audit)
            _hook_installed = True
        monitoring = sys.monitoring
        monitoring.use_tool_id(MONITOR_TOOL, "analysis_cache")
        monitoring.restart_events()     # (the code that a recording before this one saw reports itself again)
        codes = self.codes

        def started(code, offset):
            codes[code] = None
            return monitoring.DISABLE

        monitoring.register_callback(MONITOR_TOOL, monitoring.events.PY_START, started)
        monitoring.set_events(MONITOR_TOOL, monitoring.events.PY_START)
        return self

    def __exit__(self, *error):
        global _opened
        monitoring = sys.monitoring
        monitoring.set_events(MONITOR_TOOL, 0)
        monitoring.register_callback(MONITOR_TOOL, monitoring.events.PY_START, None)
        monitoring.free_tool_id(MONITOR_TOOL)
        _opened = None

    def dependencies(self):
        """The files the result depends on: {name: SHA-256}"""
        modules = {}
        for module in list(sys.modules.values()):
            path = getattr(module, "__file__", None)
            if path:
                modules[str(Path(path).resolve())] = module
        files = set()
        for code in self.codes:
            if python_file(code.co_filename):
                files.add(str(Path(code.co_filename).resolve()))
        # the modules the code that ran names (a constant it reads from one, a class it uses): their files too
        for code in self.codes:
            owner = modules.get(str(Path(code.co_filename).resolve()))
            if owner is None:
                continue
            for instruction in dis.get_instructions(code):
                if instruction.opname not in ("LOAD_GLOBAL", "LOAD_NAME"):
                    continue
                value = vars(owner).get(instruction.argval)
                if isinstance(value, types.ModuleType):
                    named = value
                else:
                    named = sys.modules.get(getattr(value, "__module__", None))
                path = getattr(named, "__file__", None)
                if path and python_file(path):
                    files.add(str(Path(path).resolve()))
        for path in self.files:
            if "__pycache__" in path or path.endswith((".pyc", ".pyd", ".dll", ".so")):
                continue
            resolved = Path(path)
            if resolved.is_file() and not any(
                    str(resolved.resolve()).startswith(str(Path(base).resolve())) for base in (sys.prefix, sys.base_prefix)):
                files.add(str(resolved.resolve()))
        return {relative(path): digest_file(path) for path in sorted(files)}


# ---- storing and loading ----

class Pickler(pickle.Pickler):
    """What the caller owns (the image, the symbols) is not stored: the entry says where it was. 'persist' is
    {name: object}"""

    def __init__(self, stream, persist):
        super().__init__(stream, PROTOCOL)
        self.names = {id(value): name for name, value in persist.items()}

    def persistent_id(self, value):
        return self.names.get(id(value))


class Unpickler(pickle.Unpickler):
    def __init__(self, stream, persist):
        super().__init__(stream)
        self.persist = persist

    def persistent_load(self, value):
        if value not in self.persist:
            raise pickle.UnpicklingError(f"cache: unknown persistent id {value!r}")
        return self.persist[value]


def read_entry(kind, key, persist, label=None):
    """What an entry of this kind and key holds, or None (and says why) where there is none, it is not whole, or a
    file it depends on is not as it was"""
    label = label or f"{kind} cache: entry {key}"
    started = time.time()
    pickled, meta = paths_of(kind, key)
    if not pickled.is_file() or not meta.is_file():
        print(f"{label}: no entry")
        return None
    try:
        details = json.loads(meta.read_text(encoding="utf-8"))
        if details.get("key") != key or details.get("version") != VERSION:
            raise ValueError("another key")
        for name, expected in details["files"].items():
            path = absolute(name)
            if not path.is_file() or digest_file(path) != expected:
                print(f"{label}: {name} changed, the entry is not used")
                return None
        with open(pickled, "rb") as stream:
            state = Unpickler(stream, persist).load()
    except Exception as error:      # (an entry cut short, another version's: it is made again)
        print(f"{label}: the entry cannot be read ({type(error).__name__}: {error})")
        return None
    print(f"{label}: entry used ({pickled.stat().st_size / 1e6:.1f} MB, loaded in {time.time() - started:.1f} s, "
          f"made by a run of {details['seconds']:.0f} s)")
    return state


def write_entry(kind, key, state, persist, recording, seconds, keep, label=None, extra=()):
    """Keeps 'state' with the files the run that made it depended on (and this module's and the 'extra' ones: the
    code that makes the key and the entry); the 'keep' newest entries of the kind stay. Returns the state as the entry
    holds it: the caller goes on with that one"""
    if mode() == "off":
        return state
    label = label or f"{kind} cache: entry {key}"
    started = time.time()
    pickled, meta = paths_of(kind, key)
    buffer = io.BytesIO()
    Pickler(buffer, persist).dump(state)
    try:
        CACHE_DIR.mkdir(parents=True, exist_ok=True)
        details = {"key": key, "version": VERSION, "kind": kind, "python": sys.version.split()[0], "seconds": seconds,
                   "files": {**recording.dependencies(), **{relative(path): digest_file(path) for path in (__file__, *extra)}}}
        # (written beside, then moved over: a run that reads it at that moment, or a second one that writes it, sees
        # one entry or the other, whole)
        for target, content in ((pickled, buffer.getvalue()),
                                (meta, json.dumps(details, indent=1, sort_keys=True).encode("utf-8"))):
            temporary = target.with_name(f"{target.name}.{os.getpid()}.tmp")
            temporary.write_bytes(content)
            os.replace(temporary, target)
        for old in sorted(CACHE_DIR.glob(f"{kind}_*.json"), key=lambda path: path.stat().st_mtime)[:-keep]:
            old.unlink(missing_ok=True)
            old.with_suffix(".pkl").unlink(missing_ok=True)
    except Exception as error:      # (a cache that cannot be written does not stop the run)
        print(f"{label}: the entry was not written ({type(error).__name__}: {error})")
    else:
        print(f"{label}: entry made ({len(buffer.getvalue()) / 1e6:.1f} MB, {len(details['files'])} files it depends "
              f"on, {time.time() - started:.1f} s)")
    # (the run goes on with the state as the entry holds it, not as it was made: a set built by adding one thing at a
    # time and the same set loaded from a list can iterate in another order, so that the run that makes an entry and
    # the ones that use it would not be the same run)
    buffer.seek(0)
    return Unpickler(buffer, persist).load()


# ---- the Program's analysis ----

KIND = "analysis"


def load(program, image, symbols):
    """The state a Program of this class had after its analysis, from the cache: or None (and says why)"""
    if mode() in ("off", "refresh"):
        return None
    key = key_of(type(program), image, symbols)
    return read_entry(KIND, key, {"image": image, "symbols": symbols}, f"analysis cache: {key}")


def store(program, image, symbols, recording, seconds):
    """Keeps what 'program' holds after its analysis, with the files it depended on: what it holds as the entry holds it"""
    key = key_of(type(program), image, symbols)
    return write_entry(KIND, key, dict(vars(program)), {"image": image, "symbols": symbols}, recording, seconds, KEEP,
                       f"analysis cache: {key}")
