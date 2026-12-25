"""
Name:        stage.py
Description: the native stage: a program's decompiled C read, taken through the passes and written as C for no board
Version:     0.1.0
Created:     24-12-2026
Modified:    24-12-2026
Author:      Sebastian Toyos

Usage: python tools/core/native/stage.py DECOMPILED OUT [--own-names]   (with the game's tools folder in the path, as the decompiler's)
DECOMPILED is what the decompiler wrote, a folder of it for each file's place, with its ram.h, game.h and table.c; OUT gets
the same files; --own-names leaves the file of better names (NATIVE_NAMES) out, for who writes it. It says what each pass did and how long it took. The game's profile says, all of it optional:
  NATIVE_CHIPS       (multiplier, divider): the addresses of the board's arithmetic chips
  NATIVE_CHIP_AREA   (first, past the last) of the hardware whose address a variable may hold: said where it is used
  NATIVE_CHIP_KEPT   {(function, variable): number}: what a register holds there, told and not found
  NATIVE_CHIP_NAMES  {function or "*": {parameter: name}}: what is called what it was only for the chip's sake
  NATIVE_CHIP_NEVER  ((function, variable)...): no factor left in the chip, though it looks so
  NATIVE_SETTLED     {(function, parameter): None, a number, or (variable, how)}: what a parameter always is
  NATIVE_ARGUMENTS   {function of the runtime: the bits of its argument it looks at}
  NATIVE_LISTS       {variable of the first of a list: the list's name}
  NATIVE_BEFORE      (tables the program reads before their first element)
  NATIVE_PARTS       {name: (address, bits, signed)}: the parts of the shared variables ram.h has no name for
  NATIVE_HELPERS     ((pattern, what it becomes)...): the processor's helpers of the runtime, by the names of what they do
  NATIVE_NAMES       a file of better names for the variables this stage makes: FUNCTION OLD NEW, a line each
  NATIVE_TAILS       {end of a register's name: (its high half's, its low half's)}
"""
import re
import shutil
import sys
import time
from pathlib import Path

if __name__ == "__main__":
    # (the core in the path, and not this folder: its symbols.py is no other's)
    sys.path[0] = str(Path(__file__).resolve().parent.parent)

from native import tree, value as v
from native.chips import Chips
from native.constants import one_number
from native.cursors import Cursors
from native.demand import leave_out
from native.ends import no_way_back
from native.halves import HIGH, LOW, Halves, clean
from native.loops import count_up
from native.names import give_names, rename
from native.parts import Parts
from native.pointers import Pointers, Typed, rebase
from native.program import Program
from native.results import give_back, work_apart
from native.settled import settle
from native.shape import calls_in_place, shape
from native.signs import Signs
from native.webs import coalesce, forward, own_names


class Stage:
    def __init__(self, profile, source, say=print):
        self.source, self.say, self.started = Path(source), say, time.time()
        self.profile = lambda name, default: getattr(profile, "NATIVE_" + name, default)
        self.program = Program(self.source)
        self.note("read", len(self.program.functions))

    def note(self, what, count):
        self.say(f"{time.time() - self.started:7.1f} s  {what}: {count}", flush=True)

    # ---- the passes ----

    def chips(self):
        """The board's multiplier and divider said as * and /"""
        found = self.profile("CHIPS", None)
        if not found:
            return
        program, area = self.program, self.profile("CHIP_AREA", None)
        settle(program, self.profile("CHIP_KEPT", {}))
        if area:
            one_number(program, lambda number: area[0] <= number < area[1])
        names = self.profile("CHIP_NAMES", {})
        names = {name: names.get(name, names.get("*", {})) for name in program.functions}
        chips = Chips(program, *found, names, self.profile("CHIP_NEVER", ()))
        chips.run()
        factors = {(name, one) for name, those in chips.found.items() for _, one in those}
        one_number(program, lambda number: True, factors)
        self.note("factors left in the chips", len(factors))

    def leave(self):
        """Without what nothing asks for"""
        for _ in range(8):
            if not leave_out(self.program):
                break

    def back(self):
        """The results as values where they can be"""
        for _ in range(4):
            count = give_back(self.program)
            self.note("results given back", count)
            if not count:
                break
            self.leave()

    def halve(self, bits, narrow=False):
        """The variables that hold two in one, apart"""
        self.note(f"{'narrowed from' if narrow else 'halved'} {bits} bits", len(Halves(self.program, bits, narrow=narrow).run()))
        for function in self.program.functions.values():
            mine = {name for name in function.locals
                    if name.endswith((HIGH, LOW)) or " web " in name or name.startswith(("whole ", "kept "))}
            if any(name.endswith((HIGH, LOW)) for name in mine):
                clean(function, mine.__contains__)
                forward(function, mine, always=short)
                coalesce(function, lambda one, other: other if one in mine or other in mine else None)
                clean(function, mine.__contains__)
        self.leave()

    def values(self):
        """What the program works out, each number in a variable of its own"""
        program = self.program
        program.entries, program.argument_bits = set(), self.profile("ARGUMENTS", {})
        settle(program, self.profile("SETTLED", {}))
        self.note("functions that never come back", len(no_way_back(program)))
        for function in program.functions.values():
            own_names(function)
            forward(function, own(function), only=lambda value: value[0] == "c")
        self.leave()
        self.back()
        self.note("results worked out apart", work_apart(program))
        self.leave()
        self.halve(32)
        self.back()
        self.halve(32, narrow=True)
        self.halve(32)
        self.halve(32, narrow=True)
        self.halve(16, narrow=True)
        self.back()

    def shown(self):
        """How it is said: parts, indices, records, loops, names, signs and types"""
        program = self.program
        self.parts = Parts(program, self.profile("PARTS", {}))
        self.note("reads and writes by the parts", self.parts.run())
        self.cursors = Cursors(program, self.profile("LISTS", {}), self.profile("BEFORE", ()))
        self.note("indices", self.cursors.run())
        self.note("addresses kept as their record's", rebase(program))
        for function in program.functions.values():
            mine = {name for name in own(function) if function.locals[name][0] == 32}
            forward(function, mine, only=short)
            clean(function, mine.__contains__)
        self.note("loops that count", count_up(program))
        self.note("calls said where they are used", calls_in_place(program))
        types = Pointers(program).settle()
        types.update({name: "index of " + array for name, array in self.cursors.index.items()})
        give_names(program, self.profile("TAILS", {}), types)
        names = self.profile("NAMES", None)
        if names and Path(names).exists() and "--own-names" not in sys.argv:
            lines = Path(names).read_text(encoding="utf-8").splitlines()
            rename(program, lines)
        shape(program)
        self.signs = Signs(program)
        self.note("signs turned", self.signs.run())
        program.typed = Typed(program)

    # ---- the files ----

    def write(self, out):
        out, program = Path(out), self.program
        program.write(out)
        for path in out.rglob("*.c"):
            text = said = path.read_text(encoding="utf-8")
            for pattern, new in self.profile("HELPERS", ()):
                said = re.sub(pattern, new, said)
            if said != text:
                write(path, said)
        shutil.copy(self.source / "table.c", out / "table.c")
        text = (self.source / "ram.h").read_text(encoding="utf-8")
        found = self.profile("CHIPS", None)
        if found:
            inside = [(start, start + 0x20) for start in found]
            text = re.sub(r"^#define \w+ 0x([0-9A-F]+)u\n", lambda line: "" if any(
                start <= int(line[1], 16) < end for start, end in inside) else line[0], text, flags=re.M)
        write(out / "ram.h", self.signs.header(self.cursors.header(self.parts.header(text))))
        text = (self.source / "game.h").read_text(encoding="utf-8")
        # (as they were written, with the types of what they point to)
        for name, function in ((one.name, one) for source in program.sources for one in source.functions):
            text, count = re.subn(
                r"^[^\n;#/]*\b" + name + r"\([^;]*\);",
                lambda line: ("GAME_NORETURN " if "NORETURN" in line[0] else "") + tree.prototype(function) + ";", text, flags=re.M)
            if count != 1:
                raise SystemExit(f"game.h declares {name} {count} times")
        write(out / "game.h", text)
        self.note("written", len(program.functions))


def own(function):
    """The variables of a function's own"""
    return {name for name in function.locals if not name.startswith("*")} - {name for _, name in function.params}


def short(value):
    """Whether a value is as short as a name"""
    return value[0] == "c" or value[0] == "leaf" and value[3][0] == "local"


def write(path, text):
    path.write_text(text, encoding="utf-8", newline="\n")


def main():
    if len(sys.argv) < 3 or set(sys.argv[3:]) - {"--own-names"}:
        raise SystemExit("usage: stage.py DECOMPILED OUT [--own-names]")
    import game_profile
    sys.setrecursionlimit(10000)
    stage = Stage(game_profile, sys.argv[1])
    stage.chips()
    stage.values()
    stage.shown()
    stage.write(sys.argv[2])


if __name__ == "__main__":
    main()
