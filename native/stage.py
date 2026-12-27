"""
Name:        stage.py
Description: the native stage: a program's decompiled C read, taken through the passes and written as C for no board
Version:     0.1.0
Created:     24-12-2026
Modified:    26-12-2026
Author:      Sebastian Toyos

Usage: python tools/core/native/stage.py DECOMPILED OUT [--own-names] [--addresses]   (with the game's tools folder in the path, as the decompiler's)
DECOMPILED is what the decompiler wrote, a folder of it for each file's place, with its ram.h, game.h and table.c; OUT gets
the same files; --own-names leaves the file of better names (NATIVE_NAMES) out, for who writes it, and --addresses
the maps of the memories. It says what each pass did and how long it took. The game's profile says, all of it optional:
  NATIVE_CHIPS       (multiplier, divider): the addresses of the board's arithmetic chips
  NATIVE_CHIP_AREA   (first, past the last) of the hardware whose address a variable may hold: said where it is used
  NATIVE_CHIP_KEPT   {(function, variable): number}: what a register holds there, told and not found
  NATIVE_CHIP_NAMES  {function or "*": {parameter: name}}: what is called what it was only for the chip's sake
  NATIVE_CHIP_NEVER  ((function, variable)...): no factor left in the chip, though it looks so
  NATIVE_SETTLED     {(function, parameter): None, a number, or (variable, how)}: what a parameter always is
  NATIVE_AFTER       {(function, called): {parameter: the variable it has after the call, or None: what it had before it}}
  NATIVE_ARGUMENTS   {function of the runtime: the bits of its argument it looks at}
  NATIVE_LISTS       {variable of the first of a list: the list's name}
  NATIVE_BEFORE      (tables the program reads before their first element)
  NATIVE_PARTS       {name: (address, bits, signed)}: the parts of the shared variables ram.h has no name for
  NATIVE_HELPERS     ((pattern, what it becomes)...): the processor's helpers of the runtime, by the names of what they do
  NATIVE_NAMES       a file of better names for the variables this stage makes: FUNCTION OLD NEW, a line each
  NATIVE_TAILS       {end of a register's name: (its high half's, its low half's)}
  NATIVE_MEMORY      the maps of the program's memories (memory.py), the shared ones' first: with them the C has variables, records,
                     tables and pointers of its own, and not one address
  NATIVE_OTHERS      the maps of the game's other programs, for the names two of them have
  NATIVE_HAND        a file of functions written by hand (hand.py)
  NATIVE_KEPT        a file for what the slow passes give, so that a change of names or of functions by hand takes seconds
  NATIVE_INTERRUPTS  {level: the function that handles it}
  NATIVE_STATE       the folder of what the tests know of the original's memory: where it has each variable
"""
import hashlib
import pickle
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
from native.hand import Hand
from native.images import Images, pieces_of
from native.loops import count_up
from native.memory import Memory
from native.names import give_names, rename
from native.parts import Parts
from native.places import Named, Places, over
from native.pointers import Pointers, Typed, rebase
from native.program import Program
from native.plain import Plain
from native.results import give_back, work_apart
from native.settled import comes_back, settle
from native.shape import calls_in_place, shape
from native.signs import Signs
from native.webs import coalesce, forward, own_names


class Stage:
    def __init__(self, profile, source, say=print):
        self.source, self.say, self.started = Path(source), say, time.time()
        self.profile = lambda name, default: getattr(profile, "NATIVE_" + name, default)
        self.program = Program(self.source)
        self.layout, self.state = getattr(profile, "DATA_LAYOUT", None), self.profile("STATE", None)
        self.note("read", len(self.program.functions))
        hand = self.profile("HAND", None)
        self.hand = Hand(Path(hand).read_text(encoding="utf-8") if hand and Path(hand).exists() else "")
        # (when a person has written them all there is nothing to work out)
        self.all_by_hand = not set(self.program.functions) - set(self.hand.whole) - self.hand.without

    def note(self, what, count):
        self.say(f"{time.time() - self.started:7.1f} s  {what}: {count}", flush=True)

    # ---- what the slow passes give, kept from one run to the next ----

    def key(self):
        """What the slow passes start from: the first stage's C, the tool and what the game says of itself"""
        said = hashlib.sha256()
        for path in [*sorted(self.source.rglob("*.[ch]")), *sorted(Path(__file__).parent.glob("*.py"))]:
            said.update(path.as_posix().encode() + path.read_bytes())
        for name in ("CHIPS", "CHIP_AREA", "CHIP_KEPT", "CHIP_NAMES", "CHIP_NEVER", "ARGUMENTS", "SETTLED", "AFTER"):
            value = self.profile(name, None)
            said.update(repr(sorted(value, key=repr) if isinstance(value, (set, frozenset)) else value).encode())
        return said.hexdigest()

    def work(self):
        """The slow passes, or what they gave the last time if nothing they start from has changed"""
        kept = self.profile("KEPT", None)
        key = kept and self.key()
        if kept and Path(kept).exists():
            with open(kept, "rb") as file:
                if pickle.load(file) == key:
                    self.program = pickle.load(file)
                    return self.note("as the last time", len(self.program.functions))
        self.chips()
        self.values()
        if kept:
            with open(kept, "wb") as file:
                pickle.dump(key, file)
                pickle.dump(self.program, file)

    # ---- the passes ----

    def chips(self):
        """The board's multiplier and divider said as * and /"""
        found = self.profile("CHIPS", None)
        if not found:
            return
        program, area = self.program, self.profile("CHIP_AREA", None)
        kept = self.profile("CHIP_KEPT", {})
        settle(program, kept)
        for name, param in kept:
            # (what its callers hand it is another thing from here on)
            forward(program.functions[name], own_names(program.functions[name], only={param}), only=lambda value: value[0] == "c")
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
        comes_back(program, self.profile("AFTER", {}))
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

    def placed(self):
        """Every address as the variable, the record or the table that is there"""
        maps, program = self.profile("MEMORY", ()), self.program
        self.places = None
        if not maps or "--addresses" in sys.argv:
            return

        def read(names):
            return Memory([Path(name).read_text(encoding="utf-8") for name in names], over)
        self.memory = read(maps)
        self.others = [read([maps[0], name]) for name in self.profile("OTHERS", ())]
        for name in self.hand.without:
            del program.functions[name]
        for name in self.hand.whole:
            program.functions[name].body = []
        self.places = Places(program, self.memory)
        program.typed = Named(self.places)
        self.note("places found", self.places.count)

    # ---- the files ----

    def helped(self, text):
        for pattern, new in self.profile("HELPERS", ()):
            text = re.sub(pattern, new, text)
        return text

    def write_placed(self, out):
        """The files of a program whose C has no address"""
        out, program, hand = Path(out), self.program, self.hand
        said, plainer, heads = {}, 0, {}
        for source in program.sources:
            texts = []
            for function in source.functions:
                if function.name in program.functions:
                    one = said[function.name] = program.functions[function.name].write()
                    plainer += Plain(one, self.memory, self.profile("HELPERS", ())).run()
                    texts.append(self.helped(hand.text(one, tree.function_text(one))))
            path = out / source.path.relative_to(self.source)
            path.parent.mkdir(parents=True, exist_ok=True)
            write(path, source.head + "\n\n".join(texts) + "\n")
            heads[source.path.relative_to(self.source).as_posix()] = source.head
        for name, (what, text) in hand.files.items():
            head = re.sub(r"Name:        \S+", f"Name:        {name}", next(iter(heads.values())))
            head = re.sub(r"Description: .*?(?=\n \*    Version:)", lambda _: f"Description: {what}", head, flags=re.S)
            (out / name).parent.mkdir(parents=True, exist_ok=True)
            write(out / name, head + text + "\n")
        self.note("said more plainly", plainer)
        problems = [problem for problem in self.places.problems if problem[0].split()[0] not in hand.instead]
        for problem in problems:
            self.say("not explained:", *problem)
        if problems:
            raise SystemExit(f"{len(problems)} places the memory's map does not explain")
        if hand.problems:
            raise SystemExit("\n\n".join(hand.problems))
        images = Images(self.memory, program, self.source, self.others)
        shared = set(images.reached([images.memory.memories[name] for name in images.shared], overs=False))
        header = self.source / "ram.h"
        head = re.match(r"/\*\*.*?\*/\n#ifndef (\w+)\n#define \w+\n", header.read_text(encoding="utf-8"), re.S)

        def titled(name, what, guard=None):
            text = head[0] if guard else head[0].partition("#ifndef")[0]
            text = re.sub(r"Name:        \S+", f"Name:        {name}", text)
            text = re.sub(r"Description: .*", f"Description: {what}", text)
            return text.replace(head[1], guard) if guard else text
        write(out / "ram.h", titled("ram.h", "the program's variables, the records they are and its tables", head[1])
              + '\n#include "shared.h"\n\n' + self.numbers(out) + images.header(shared) + "\n#endif\n")
        write(out / "ram.c", titled("ram.c", "the program's variables") + '#include "game.h"\n\n' + images.variables() + "\n")
        by_name = self.profile("TABLES_BY_NAME", False)
        what = "the program's tables, and " + ("what each is made of" if by_name else "the piece of the assets each is read from")
        write(out / "data.c", titled("data.c", what) + "/* (the loader writes them, and nothing else) */\n#define GAME_DATA\n"
              + ('#include "game.h"\n#include "game/tables.h"\n\n' + images.tables_by_name(self.profile("TABLE_VARIABLES", {}).get(out.name, ()), self.profile("TABLE_EITHER", ()))
                 if by_name else '#include "game.h"\n#include "game/shape.h"\n\n' + images.data(pieces_of(self.layout))))
        common = out.parent / "shared"
        common.mkdir(exist_ok=True)
        guard = re.sub(r"_[A-Z]+_RAM_H$", "_SHARED_H", head[1])
        write(common / "shared.h", re.sub(r" \*    tools.*\n", " *    tools/decompile.py, with the names of symbols/shared_memory.txt.\n",
              titled("shared.h", "the variables the three programs share, and the records they are", guard))
              + "\n#include <stdbool.h>\n#include <stdint.h>\n\n" + images.shared_header() + "\n#endif\n")
        write(common / "shared.c", "".join(f"{line}\n" for line in re.sub(
            r" \*    tools.*\n", " *    tools/decompile.py, with the names of symbols/shared_memory.txt.\n",
            titled("shared.c", "the variables the three programs share")).splitlines())
              + '#include "shared.h"\n\n' + "\n".join(f"struct {name} {name};" for name in sorted(images.shared)) + "\n")
        state = Path(self.state)
        state.mkdir(parents=True, exist_ok=True)
        write(state / f"{out.name}.c", titled(f"{out.name}.c", "where the original has each of the program's variables, for the tests to compare them")
              + '#include "game.h"\n#include "game/state.h"\n\n' + images.state(out))
        if by_name:
            write(state / f"{out.name}_tables.c", titled(f"{out.name}_tables.c", "where the original has each of the program's tables, for the tests")
                  + '#include "game.h"\n#include "game/shape.h"\n\n' + images.data(None))
        if self.profile("STARTS_ITSELF", False):          # (who runs the game calls its functions by their names)
            (out / "table.c").unlink(missing_ok=True)
        else:
            self.write_table(out / "table.c", titled)
        text = (self.source / "game.h").read_text(encoding="utf-8")
        text = re.sub(r"/\* what the code leaves in its registers.*?\*/\n(extern [^\n]*\n)+\n", "", text, flags=re.S)
        text = re.sub(r"/\* where the code the program holds.*?\*/\n(#define [^\n]*\n)*\n+", "", text, flags=re.S)
        text = text.replace(" and the addresses of the code it holds as values", "")
        for source in program.sources:
            for function in source.functions:
                name = function.name
                line = (r"^[^\n;#/]*\b" + name + r"\([^;]*\);\n")
                if name in said:
                    new = lambda found: ("GAME_NORETURN " if "NORETURN" in found[0] else "") + hand.prototype(said[name]) + ";\n"
                else:
                    new = ""
                text, count = re.subn(line, new, text, flags=re.M)
                if count != 1:
                    raise SystemExit(f"game.h declares {name} {count} times")
        for source in program.sources:      # (what a file by hand gives the others, after what it had)
            given = [line for function in source.functions for line in hand.given(hand.before.get(function.name, ""))]
            if given:
                name = source.path.relative_to(self.source).as_posix()
                text = re.sub(rf"(^/\* {re.escape(name)}: (?:(?!\*/).)*\*/\n)", lambda found: found[0] + "\n".join(given) + "\n", text, count=1, flags=re.M | re.S)
        files = "".join(f"/* {name}: {what} */\n" + "\n".join(hand.given(body)) + "\n\n" for name, (what, body) in hand.files.items())
        files = "".join(f"{one}\n\n" for one in hand.types) + files
        text = re.sub(r"(?=^/\* \w+/\w+\.c: )", lambda _: files, text, count=1, flags=re.M)
        write(out / "game.h", text)
        self.note("written", len(said))

    def numbers(self, out):
        """The numbers the code has a name for, of the ones the decompiler gave it"""
        found = re.search(r"/\* (numbers the code uses, by name).*?\*/\n((?:#define [^\n]*\n)+)", (self.source / "ram.h").read_text(encoding="utf-8"), re.S)
        text = "\n".join(path.read_text(encoding="utf-8") for path in out.rglob("*.c"))
        lines = [line for line in found[2].splitlines() if re.search(rf"\b{line.split()[1]}\b", text)] if found else []
        return "\n".join([f"/* {found[1]} */", *lines, "", ""]) if lines else ""

    def write_table(self, path, titled):
        handlers = self.profile("INTERRUPTS", {})
        events = self.profile("SCREEN_EVENTS", {})
        text = (self.source / "table.c").read_text(encoding="utf-8")
        entry = re.search(r"/\* the code at the reset vector \*/\nvoid game_entry\(void\)\n\{\n.*?\n\}\n", text, re.S)[0]
        if events:
            return write(path, titled("table.c", "where the program starts, and what it does as the screen is drawn") + '#include "game.h"\n\n'
                         "const struct screen_events game_screen_events =\n{\n"
                         + ",\n".join(f"\t.{when} = {name}" for when, name in events.items()) + "\n};\n\n"
                         + entry.replace("the code at the reset vector", "where it starts"))
        write(path, titled("table.c", "where the program starts, and what handles its interrupts") + '#include "game.h"\n\n'
              "/* the interrupts' handlers, by their level */\nvoid (*const game_interrupts[8])(void) =\n{\n"
              + "".join(f"\t[{level}] = {name},\n" for level, name in sorted(handlers.items())) + "};\n\n"
              + entry.replace("the code at the reset vector", "where it starts"))

    def write(self, out):
        if self.places:
            return self.write_placed(out)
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
    if len(sys.argv) < 3 or set(sys.argv[3:]) - {"--own-names", "--addresses"}:
        raise SystemExit("usage: stage.py DECOMPILED OUT [--own-names] [--addresses]")
    import game_profile
    sys.setrecursionlimit(10000)
    stage = Stage(game_profile, sys.argv[1])
    if not stage.all_by_hand:
        stage.work()
        stage.shown()
    stage.placed()
    stage.write(sys.argv[2])


if __name__ == "__main__":
    main()
