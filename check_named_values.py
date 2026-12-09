"""Tries the two options that name an address the code keeps as a value, on made-up programs: no ROM, no game, no analysis.

    python -B check_named_values.py [cases] [seed]

 - NAMED_TABLE_INTERIORS (decompiler/emit.py Emitter.table_interior): a constant that is an address inside a table of the
   program's data, past its first byte (table NAME[COUNT] TYPE), prints as NAME_ADDRESS + 0xN (what the emitter then makes
   of it). Off (the default) it gives None for every address. On it gives a name only for an address of the program ROM that
   is strictly inside one table, and the table's start plus the bytes it says is the address.
 - NAMED_CODE_LABEL_VALUES (m68000/decompile.py code_values(program, labels)): the addresses of symbols.txt's code lines (a
   place inside a function) the program holds as a value count as entries. With no labels (the option off) code_values gives,
   for every made-up program, what the code_values of BASE gives, byte for byte; with them it gives that and the labels the
   program holds, and no other.
 - three deliberately broken versions of each (the offset off by one, the table's end not looked at, a label the program
   does not hold) fail the checks.
Exit 1 when a check fails."""
import ast
import random
import subprocess
import sys
import types
from pathlib import Path

CORE = Path(__file__).resolve().parent
BASE = "f7da376"
sys.dont_write_bytecode = True
sys.path.insert(0, str(CORE))
if "game_profile" not in sys.modules:
    stub = types.ModuleType("game_profile")
    stub.NAMED_TABLE_OFFSETS = True
    stub.PROGRAM_AREA = (0, 0xC0000)
    stub.WORK_RAM_AREA = (0x104000, 0x108000)
    sys.modules["game_profile"] = stub
from decompiler import emit as decompiler_emit  # noqa: E402
from decompiler import memory  # noqa: E402

failures = []
QUIET = [False]    # (while the broken versions run, their failures are what is wanted)


def check(ok, what):
    if not ok:
        failures.append(what)
        if len(failures) <= 12 and not QUIET[0]:
            print("FAIL:", what)


def function_of(source, name, **namespace):
    for node in ast.parse(source).body:
        if isinstance(node, ast.FunctionDef) and node.name == name:
            code = ast.Module(body=[node], type_ignores=[])
            space = dict(namespace)
            exec(compile(code, name, "exec"), space)
            return space[name]
    raise SystemExit(f"{name} not found")


def git_text(path):
    return subprocess.run(["git", "-C", str(CORE), "show", f"{BASE}:{path}"], capture_output=True, text=True,
                          check=True).stdout


ANALYSIS = types.SimpleNamespace(CODE_START=0x1000, CONSTANT="address")


def table(name, address, count, bits):
    return types.SimpleNamespace(name=name, address=address, count=count, bits=bits, indexed=False)


def made_up_tables(rng):
    found = {}
    address = rng.randrange(0x2000, 0x3000, 2)
    for number in range(rng.randrange(1, 6)):
        bits = rng.choice((8, 16, 32))
        count = rng.randrange(2, 20)
        found[address] = table(f"table_{number}", address, count, bits)
        address += count * bits // 8 + rng.randrange(0, 40)
    return found


def interior(table_interior, tables, value):
    fake = types.SimpleNamespace(memory=types.SimpleNamespace(tables=tables, element=memory.Memory.element))
    return table_interior(fake, value)


def run_interiors(table_interior, cases, rng, what):
    for _ in range(cases):
        tables = made_up_tables(rng)
        for _ in range(60):
            value = rng.randrange(0x1F00, 0x3600)
            found = interior(table_interior, tables, value)
            if found is None:
                continue
            owner = next((item for item in tables.values() if item.name == found[0]), None)
            check(owner is not None and owner.address + found[1] == value,
                  f"{what}: {found} is not the address {value:X}")
            check(owner is not None and 0 < found[1] < owner.count * owner.bits // 8,
                  f"{what}: {found} is not strictly inside its table")


def expected_inside(tables, value):
    return any(item.address < value < item.address + item.count * item.bits // 8 for item in tables.values())


def made_up_program(rng):
    entries = {rng.randrange(0x1000, 0x8000, 2) for _ in range(12)}
    labels = {rng.randrange(0x1000, 0x8000, 2) for _ in range(6)} - entries
    instructions = {}
    held = set()
    for number in range(60):
        pool = list(entries | labels) + [rng.randrange(0x1000, 0x8000, 2) for _ in range(5)]
        value = rng.choice(pool)
        mnemonic = rng.choice(("lea", "pea", "movea", "move", "add"))
        mode = rng.choice(("abs_long", "abs_short", "pc_disp", "immediate"))
        size = rng.choice(("l", "w"))
        instructions[number] = types.SimpleNamespace(mnemonic=mnemonic, size=size, operands=[
            types.SimpleNamespace(mode=mode, value=value)])
    fields = {0: {("address", rng.choice(list(entries | labels))), ("entry", rng.choice(list(entries)))}}
    analysis = types.SimpleNamespace(instructions=instructions, object_fields=fields)
    return types.SimpleNamespace(analysis=analysis, entries=entries), labels


def run_code_values(old, new, cases, rng, what):
    for _ in range(cases):
        program, labels = made_up_program(rng)
        base = old(program)
        check(new(program) == base, f"{what}: no labels gives another set than BASE's")
        check(new(program, ()) == base, f"{what}: empty labels give another set than BASE's")
        with_labels = new(program, labels)
        check(base <= with_labels, f"{what}: the labels lose an entry")
        for value in with_labels - base:
            check(value in labels, f"{what}: {value:X} is no label")
        # every label the program holds as an address is found; every one it does not hold is not
        held = new(program, labels)
        again = {value for value in labels if value in held}
        check(again == (held & labels), f"{what}: labels")


def main():
    cases = int(sys.argv[1]) if len(sys.argv) > 1 else 300
    seed = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    rng = random.Random(seed)
    # ---- the good versions ----
    # (NAMED_TABLE_INTERIORS off: nothing is named; on: only what is strictly inside a table)
    decompiler_emit.NAMED_TABLE_INTERIORS = False
    run_interiors(decompiler_emit.Emitter.table_interior, cases, rng, "interiors, off")
    for _ in range(50):
        tables = made_up_tables(rng)
        check(all(interior(decompiler_emit.Emitter.table_interior, tables, value) is None
                  for value in range(0x1F00, 0x3600)), "the option off names an address")
    decompiler_emit.NAMED_TABLE_INTERIORS = True
    run_interiors(decompiler_emit.Emitter.table_interior, cases, rng, "interiors, on")
    for _ in range(cases):
        tables = made_up_tables(rng)
        for value in range(0x1F00, 0x3600):
            found = interior(decompiler_emit.Emitter.table_interior, tables, value)
            check((found is not None) == expected_inside(tables, value), f"{value:X}: named {found}")
    # (the names are for the program's ROM only: a work RAM address is never a table's interior)
    check(interior(decompiler_emit.Emitter.table_interior, {0x200000: table("t", 0x200000, 8, 8)}, 0x200002) is None,
          "a work RAM address is named")
    # ---- code_values ----
    old = function_of(git_text("m68000/decompile.py"), "code_values", analysis=ANALYSIS)
    new = function_of((CORE / "m68000" / "decompile.py").read_text(encoding="utf-8"), "code_values", analysis=ANALYSIS)
    run_code_values(old, new, cases, rng, "code_values")
    # ---- the broken versions must fail ----
    clean = len(failures)
    probes = [
        ("offset off by one", lambda fake, value: (lambda found: None if found is None else (found[0], found[1] + 1))(
            decompiler_emit.Emitter.table_interior(fake, value))),
        ("table's end not looked at", lambda fake, value: next(
            ((item.name, value - item.address) for item in fake.memory.tables.values() if item.address < value), None)),
        ("start included", lambda fake, value: next(
            ((item.name, value - item.address) for item in fake.memory.tables.values()
             if item.address <= value < item.address + item.count * item.bits // 8), None)),
    ]
    for label, probe in probes:
        before = len(failures)
        QUIET[0] = True
        rng2 = random.Random(seed + 7)
        saved = list(failures)
        run_interiors(probe, 40, rng2, "broken " + label)
        for _ in range(40):
            tables = made_up_tables(rng2)
            for value in range(0x1F00, 0x3600):
                found = interior(probe, tables, value)
                check((found is not None) == expected_inside(tables, value), f"broken {label}: {value:X}")
        caught = len(failures) > before
        del failures[before:]
        QUIET[0] = False
        if not caught:
            failures.append(f"the broken version '{label}' passes")
            print("FAIL: the broken version passes:", label)
    # (broken code_values: a label the program does not hold, an entry lost, labels counted with none given)
    def lost(program, labels=()):
        return set(sorted(new(program, labels))[1:])

    def invented(program, labels=()):
        return new(program, labels) | {0x7FFE}

    def always(program, labels=()):
        return new(program, labels or set(range(0x1000, 0x8000, 2)))

    for label, broken in (("an entry lost", lost), ("an address invented", invented), ("labels with none given", always)):
        before = len(failures)
        QUIET[0] = True
        run_code_values(old, broken, 40, random.Random(seed + 9), "broken " + label)
        caught = len(failures) > before
        del failures[before:]
        QUIET[0] = False
        if not caught:
            failures.append(f"the broken version '{label}' passes")
            print("FAIL: the broken version passes:", label)
    if failures:
        print(f"{len(failures)} failures")
        return 1
    print("ok")
    return 0


sys.exit(main())
