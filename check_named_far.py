"""Tries m68000/emit.py's INSIDE_DISTANCE (the profile's NAMED_TABLE_DISTANCE) on made-up memory: no ROM, no game, no analysis.

    python -B check_named_far.py [cases] [seed]

A table read with a signed index from a constant base INSIDE a named piece of the program's data ("0x15128 + (int8)type", the piece
starting at 0x150A8) reads as that many bytes into the piece by its name, TABLE8(object_type_slot_counts, 0x80u + type), where the
base is at most INSIDE_DISTANCE bytes into it (0x40 by default: the option off). With NAMED_TABLE_DISTANCE the distance is the
profile's.
 - the text: with the option off (the default, no profile line) Memory.access gives, for every random piece layout, base and
   index, the same as the m68000/emit.py of f7da376 (loaded from git), byte for byte;
 - the values: with the option on every access that now has a name reads the same address: the piece's start plus the bytes
   the text says plus the index is the base plus the index (the name's address is the layout's), the piece is the one the base
   is in (no other piece starts between), the distance is within the option's, and an access the option off already named is
   named the same;
 - a deliberately broken version (the offset off by one, the piece check dropped, the distance not looked at) fails each
   of these checks.
Exit 1 when a check fails."""
import importlib.util
import random
import re
import subprocess
import sys
import types
from pathlib import Path

CORE = Path(__file__).resolve().parent
BASE = "f7da376"       # the commit the option is added to: m68000/emit.py as it was
sys.dont_write_bytecode = True
sys.path.insert(0, str(CORE))
if "game_profile" not in sys.modules:    # (the game's own profile is not the core's: a stub with what the check needs)
    stub = types.ModuleType("game_profile")
    stub.NAMED_TABLE_OFFSETS = True
    stub.PROGRAM_AREA = (0, 0xC0000)
    stub.WORK_RAM_AREA = (0x104000, 0x108000)
    sys.modules["game_profile"] = stub
from decompiler import memory  # noqa: E402
from m68000 import emit as new  # noqa: E402
from v60 import ir  # noqa: E402

source = subprocess.run(["git", "-C", str(CORE), "show", f"{BASE}:m68000/emit.py"], capture_output=True,
                        text=True, check=True).stdout
spec = importlib.util.spec_from_loader("emit_base", loader=None)
old = importlib.util.module_from_spec(spec)
old.__package__ = "m68000"
exec(compile(source, "emit_base.py", "exec"), old.__dict__)
failures = []


QUIET = [False]


def check(ok, what):
    if not ok:
        failures.append(what)
        if len(failures) <= 12 and not QUIET[0]:
            print("FAIL:", what)


def names_object():
    return types.SimpleNamespace(variables={}, tables={}, hardware={}, scoped={}, scoped_overlays={}, overlays={},
                                 anchors={}, counts={}, structs={}, record_tables={}, registers={}, arrays={}, fields={},
                                 targets={}, field_arrays={}, scoped_arrays={}, rom_structs=set(), board_structs=set())


def layout(rng):
    """(pieces {start: (name, length)}, named starts {start: name}): the program's data cut in pieces, some of the pieces named
    by symbols.txt (a table or a data line), the others by the assets' derived names; the piece starts are in PIECE_STARTS"""
    pieces, at = {}, 0x1000 + rng.randrange(0, 0x100)
    for number in range(rng.randrange(3, 9)):
        length = rng.choice([0x10, 0x40, 0x80, 0x100, 0x200, 0x300, 0x400, 0x600])
        gap = rng.choice([0, 0, 2, 0x10])
        pieces[at] = (f"piece_{number}", length, gap)
        at += length + gap
    return pieces


def build(module, pieces, tables):
    """A Memory of 'module' (the old or the new emit) over the layout: 'tables' {start: name} are symbols.txt's tables"""
    module.PIECE_STARTS = sorted(pieces)
    ends = sorted((start + length, start + length + gap) for start, (_, length, gap) in pieces.items())
    module.CODE_BYTES = {byte for low, high in ends for byte in range(low, high)}    # (the gaps between pieces are code)
    module.CODE_BYTES |= set(range(ends[-1][1], ends[-1][1] + 0x800))    # (and the program's tail: every byte that is no piece is code)
    names = names_object()
    names.tables = {start: (name, "u8") for start, name in tables.items()}
    data_names = {start: name for start, (name, _, _) in pieces.items() if start not in tables}
    return module.Memory(names, [], data_names)


def access(mem, base, bits, signed_bits):
    index = ir.op("sext", (ir.Reg(0, signed_bits),), 32)
    address = ir.op("add", (ir.Const(base, 32), index), 32)
    return mem.access(address, bits, lambda expression: "(index)")


def named(found):
    """(name, offset) of a 'TABLEn(name, 0xNu + (index))' text, or None"""
    if not found or found[0] is None:
        return None
    match = re.fullmatch(r"TABLE\d+\((\w+), 0x([0-9A-F]+)u \+ \(index\)\)", found[0])
    return (match.group(1), int(match.group(2), 16)) if match else None


def piece_of(pieces, address):
    for start, (name, length, _) in pieces.items():
        if start <= address < start + length:
            return start, name
    return None


def run(memory_class_new, cases, seed, broken=False):
    rng = random.Random(seed)
    memory.ROM_AREAS = ((0, 0xC0000),)
    far_named = 0
    start_failures = len(failures)
    for case in range(cases):
        pieces = layout(rng)
        tables = {start: name for start, (name, _, _) in pieces.items() if rng.random() < 0.4}
        # symbols.txt's tables get their own names: the tables dict's element is named by the table's name
        tables = {start: pieces[start][0] for start in tables}
        for module in (old, new):
            module.PIECE_STARTS = sorted(pieces)
        old_mem = build(old, pieces, tables)
        new_mem = build(new, pieces, tables)
        for module in (new,):
            module.LOADED_INSIDE = True
        for bits in (8, 16, 32):
            for signed_bits in (8, 16):
                for _ in range(12):
                    start, (name, length, _) = rng.choice(sorted(pieces.items()))
                    base = start + rng.choice([0, 1, 2, 0x20, 0x3F, 0x40, 0x41, 0x80, 0x100, 0x1FF, 0x200, 0x3FF, length - 1,
                                               length, length + 1, rng.randrange(0, length + 8)])
                    if base < 0x1000:
                        continue
                    # --- option off: the same as the old emit, and an unset profile is 0x40
                    new.INSIDE_DISTANCE = 0x40
                    old.INSIDE_DISTANCE = 0x40
                    before = access(old_mem, base, bits, signed_bits)
                    off = access(new_mem, base, bits, signed_bits)
                    check(before == off, f"option off differs: base {base:X} bits {bits}: {before} / {off}")
                    # --- option on
                    distance = rng.choice([0x40, 0x100, 0x200, 0x400])
                    new.INSIDE_DISTANCE = distance
                    on = access(new_mem, base, bits, signed_bits)
                    if broken:
                        on = memory_class_new(on, base, pieces, distance)
                    if named(before) is not None:
                        check(on == before, f"option on changes a name it had: base {base:X}: {before} / {on}")
                    found = named(on)
                    if found is not None and before is None:
                        far_named += 1
                    if found is not None:
                        owner = piece_of(pieces, base)
                        new_name = named(before) is None     # (a name the old code gave is the old code's: checked equal above)
                        check(owner is not None or not new_name, f"named {found} for {base:X}, in no piece (before {before}, distance {distance:X}, pieces { {hex(k): (v[0], hex(v[1]), v[2]) for k, v in sorted(pieces.items())} })")
                        if owner:
                            by_name = {n: s for s, (n, _, _) in pieces.items()}
                            check(by_name.get(found[0]) is not None, f"the name {found[0]} is no piece's")
                            check(by_name[found[0]] + found[1] == base,
                                  f"{found[0]} + {found[1]:X} is not {base:X} (distance {distance:X})")
                            check(found[1] <= distance, f"{found[0]} + {found[1]:X}: past the distance {distance:X}")
                            check(by_name[found[0]] == owner[0], f"{found[0]} is not the piece {base:X} is in")
                    else:
                        # not named: it must be because no named start is within the distance in the same piece
                        starts = sorted(set(pieces) )
                        owner = piece_of(pieces, base)
                        expect = owner is not None and 0 < base - owner[0] <= distance and before is None \
                            and base not in pieces
                        # (a base at a table's own start, or in the middle of a piece with no name, is the old code's)
                        if expect and owner[0] in pieces:
                            check(found is not None or before is not None or base in pieces,
                                  f"base {base:X} is {base - owner[0]:X} into {owner[1]} (distance {distance:X}) and has no name")
    return len(failures) - start_failures, far_named


def broken_offset(text, base, pieces, distance):
    """a deliberately wrong version of the new text: the offset one more"""
    found = text[0] if text else None
    if not found:
        return text
    return (re.sub(r"0x([0-9A-F]+)u", lambda m: f"0x{int(m.group(1), 16) + 1:X}u", found, count=1),) + tuple(text[1:])


def broken_far(text, base, pieces, distance):
    """a version that never names past 0x40 (the option not looked at)"""
    return text if named(text) is None or named(text)[1] <= 0x40 else (None, False, False)


def broken_piece(text, base, pieces, distance):
    """a version that names a base inside another piece by the previous piece's name"""
    found = named(text)
    if found is None:
        return text
    other = next((n for s, (n, _, _) in sorted(pieces.items()) if n != found[0]), found[0])
    return (f"TABLE8({other}, 0x{found[1]:X}u + (index))", False, False)


def main():
    cases = int(sys.argv[1]) if len(sys.argv) > 1 else 400
    seed = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    check(new.INSIDE_DISTANCE == 0x40, "no profile line: the distance is not 0x40")
    memory_failures, far = run(None, cases, seed)
    print(f"good version: {memory_failures} failures, {far} accesses named far (past 0x40) by the option")
    check(far > 0, "the option names nothing: the check proves nothing")
    for label, breaker in (("offset one more", broken_offset), ("option not looked at", broken_far),
                           ("another piece's name", broken_piece)):
        before = len(failures)
        shown = len(failures)
        saved = list(failures)
        QUIET[0] = True
        found, _ = run(breaker, cases, seed + 1, broken=True)
        QUIET[0] = False
        print(f"broken ({label}): {found} failures {'(caught)' if found else '(NOT caught)'}")
        del failures[len(saved):]
        if not found:
            failures.append(f"a broken version ({label}) passes the check")
    if failures:
        print(f"{len(failures)} failures")
        return 1
    print("ok")
    return 0


sys.exit(main())
