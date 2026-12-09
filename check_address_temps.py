"""Tries expressions.table_bases' `temps` (the profile's CONSTANT_ADDRESS_TEMPS) on made-up IR: no ROM, no game, no analysis.

    python -B check_address_temps.py [programs] [seed]

"addq.b #1, (A6,D7.w)" on a counter by an index reads and writes the byte at a sum the lift binds once in a temporary
("t = A6 + D7; v = load t; store t, v + 1"). With the option on, a register that holds the address of a variable (or of a
table) on every way to it makes that sum the constant plus the rest, so that the read and the write reach the variable by name.
 - by hand: the sum becomes the address (the read and the write use it, and so a second read through the same temporary);
   it does not where the register is not the same constant on every way to it, where the constant is not a variable's or a
   table's (the sprite RAM's), after the index changed, after a call or an effect, after the temporary is set again, or where
   the sum has another temporary or a read of memory in it;
 - random programs (a block, or a branch with two ways and the join; calls that hand a register back; the same temporaries set
   again): with the option off (the defaults) every statement and the count are the same as f7da376's expressions.py, loaded from
   git; with `loads` and `temps` both off nothing changes; with it on, running the function (registers and memory made up) does
   the same reads and writes at the same addresses with the same values, and ends with the same registers;
 - and four versions of the option made worse on purpose (it forgets a call, a register set again, a temporary set again, or
   lets a read of memory into the sum) must each fail on those programs.
Exit 1 when a check fails."""
import copy
from concurrent.futures import ThreadPoolExecutor
import importlib.util
import random
import subprocess
import sys
from pathlib import Path

CORE = Path(__file__).resolve().parent
BASE = "f7da376"       # the commit the option is added to: expressions.py as it was
sys.dont_write_bytecode = True
sys.path.insert(0, str(CORE))
from decompiler import expressions as new  # noqa: E402
from decompiler.function import Block, Function  # noqa: E402
from v60 import ir  # noqa: E402


def load(source, name):
    spec = importlib.util.spec_from_loader(name, loader=None)
    module = importlib.util.module_from_spec(spec)
    module.__package__ = "decompiler"
    exec(compile(source, name + ".py", "exec"), module.__dict__)
    return module


source = (CORE / "decompiler" / "expressions.py").read_text(encoding="utf-8")
base_source = subprocess.run(["git", "-C", str(CORE), "show", f"{BASE}:decompiler/expressions.py"], capture_output=True,
                             text=True, check=True).stdout
old = load(base_source, "expressions_base")

A6, A5, D7, D0 = 14, 13, 7, 0
VARIABLE, TABLE, SPRITES, OTHER = 0x104000, 0x15128, 0x180000, 0x20
TABLES = {TABLE}
VARIABLES = {VARIABLE}
failures = []


def check(ok, what):
    if not ok:
        failures.append(what)
        print("FAIL:", what)


def is_table(value):
    return value in TABLES


def is_base(value):
    return value in TABLES or value in VARIABLES


def reg(index):
    return ir.Reg(index, 32)


def const(value, bits=32):
    return ir.Const(value, bits)


def temp(name, bits=32):
    return ir.Temp(name, bits)


def add(left, right):
    return ir.op("add", (left, right), 32)


def function(statements, end=None, blocks=None):
    found = {1: Block(1, list(statements), end if end is not None else ir.Return())}
    found.update(blocks or {})
    return Function(1, "f1", found)


def calls(functions):
    """{id(call): the registers it hands back}: a call's return_address stands for the register it changes here"""
    out = {}
    for function_ in functions.blocks.values():
        for statement in function_.statements:
            if isinstance(statement, ir.Call):
                out[id(statement)] = {statement.return_address}
    return out


def run_table_bases(module, function_, **options):
    return module.table_bases(function_, calls(function_), (), is_base if options.get("temps") else is_table, **options)


def shown(function_):
    return {label: [repr(statement) for statement in block.statements] + [repr(block.end)]
            for label, block in function_.blocks.items()}


# ---- by hand ----
def counter(index=reg(D7)):
    """addq.b #1, (A6,D7.w): the sum is bound once, the byte read and written at it"""
    return [ir.SetTemp(temp("a"), add(reg(A6), index)), ir.SetTemp(temp("v", 8), ir.Load(temp("a"), 8)),
            ir.Store(temp("a"), add(temp("v", 8), const(1, 8)), 8)]


def hand():
    wanted = add(const(VARIABLE), reg(D7))
    # the read and the write go to the sum
    f = function([ir.SetReg(A6, const(VARIABLE))] + counter())
    run_table_bases(new, f, loads=False, temps=True)
    block = f.blocks[1].statements
    check(block[1].value == wanted, f"the sum is not the constant plus the index: {block[1].value}")
    check(block[2].value == ir.Load(wanted, 8) and block[3].address == wanted,
          f"the read or the write does not go to the sum: {block[2].value} {block[3].address}")
    # the same function with the option off is left as it is
    f = function([ir.SetReg(A6, const(VARIABLE))] + counter())
    before = shown(f)
    check(run_table_bases(new, f) == 0 and shown(f) == before, "the option off changed the function")
    # a second read through the temporary
    f = function([ir.SetReg(A6, const(VARIABLE))] + counter() + [ir.SetTemp(temp("w", 8), ir.Load(temp("a"), 8))])
    run_table_bases(new, f, loads=False, temps=True)
    check(f.blocks[1].statements[-1].value == ir.Load(wanted, 8), "a second read through the temporary is left")
    # a table's address is one too
    f = function([ir.SetReg(A6, const(TABLE))] + counter())
    run_table_bases(new, f, loads=False, temps=True)
    check(f.blocks[1].statements[3].address == add(const(TABLE), reg(D7)), "a table's address is not taken")
    # not where it must not
    cases = {
        "the register is not set": counter(),
        "a constant that is neither": [ir.SetReg(A6, const(SPRITES))] + counter(),
        "set to something else": [ir.SetReg(A6, const(VARIABLE)), ir.SetReg(A6, add(reg(A6), reg(D7)))] + counter(),
    }
    for name, statements in cases.items():
        f = function(statements)
        run_table_bases(new, f, loads=False, temps=True)
        check(f.blocks[1].statements[-1].address == temp("a"), f"the write was changed: {name}")
    # the index changed, a call or an effect between the sum and the write
    for name, between in {"the index changed": ir.SetReg(D7, const(5)), "a call": ir.Call(target=9, return_address=D7),
                          "a call that changes nothing the sum has": ir.Call(target=9, return_address=3),
                          "an effect": ir.Effect("effect", ())}.items():
        f = function([ir.SetReg(A6, const(VARIABLE)), ir.SetTemp(temp("a"), add(reg(A6), reg(D7))), between,
                      ir.Store(temp("a"), const(1, 8), 8)])
        run_table_bases(new, f, loads=False, temps=True)
        check(f.blocks[1].statements[-1].address == temp("a"), f"the write was changed: {name}")
    # the temporary set again; another temporary or a read of memory in the sum
    f = function([ir.SetReg(A6, const(VARIABLE)), ir.SetTemp(temp("a"), add(reg(A6), reg(D7))),
                  ir.SetTemp(temp("a"), const(0x104100)), ir.Store(temp("a"), const(1, 8), 8)])
    run_table_bases(new, f, loads=False, temps=True)
    check(f.blocks[1].statements[-1].address == temp("a"), "the write was changed after the temporary was set again")
    for name, rest in {"a temporary": temp("b"), "a read of memory": ir.Load(const(0x104010), 16)}.items():
        f = function([ir.SetReg(A6, const(VARIABLE)), ir.SetTemp(temp("a"), add(reg(A6), rest)),
                      ir.Store(temp("a"), const(1, 8), 8)])
        run_table_bases(new, f, loads=False, temps=True)
        check(f.blocks[1].statements[-1].address == temp("a"), f"the write was changed: {name} in the sum")
    # two ways in: the same constant, then not
    same = {2: Block(2, [ir.SetReg(A6, const(VARIABLE))], ir.Goto(4)), 3: Block(3, [ir.SetReg(A6, const(VARIABLE))], ir.Goto(4)),
            4: Block(4, counter(), ir.Return())}
    other = {2: Block(2, [ir.SetReg(A6, const(VARIABLE))], ir.Goto(4)), 3: Block(3, [ir.SetReg(A6, const(OTHER))], ir.Goto(4)),
             4: Block(4, counter(), ir.Return())}
    for blocks, expected in ((same, add(const(VARIABLE), reg(D7))), (other, temp("a"))):
        f = function([], ir.Branch(reg(D0), 2, 3), dict(blocks))
        run_table_bases(new, f, loads=False, temps=True)
        check(f.blocks[4].statements[-1].address == expected, f"two ways in: {f.blocks[4].statements[-1].address}")


# ---- random ----
def evaluate(value, state):
    if isinstance(value, ir.Const):
        return value.value & ((1 << value.bits) - 1)
    if isinstance(value, ir.Reg):
        return state["regs"][value.index] & 0xFFFFFFFF
    if isinstance(value, ir.Temp):
        return state["temps"][value.name] & ((1 << value.bits) - 1)
    if isinstance(value, ir.Load):
        address = evaluate(value.address, state) & 0xFFFFFF
        found = state["memory"].get(address)
        if found is None:
            found = (address * 2654435761 + state["seed"]) & ((1 << value.bits) - 1)
        state["events"].append(("load", address, value.bits, found & ((1 << value.bits) - 1)))
        return found & ((1 << value.bits) - 1)
    if isinstance(value, ir.Op):
        args = [evaluate(argument, state) for argument in value.args]
        if value.name == "add":
            result = args[0] + args[1]
        elif value.name == "eq":
            result = int(args[0] == args[1])
        else:
            raise ValueError(value.name)
        return result & ((1 << value.bits) - 1)
    raise ValueError(value)


def run(function_, seed):
    state = {"regs": {index: (seed * (index + 3) * 40503) & 0xFFFFFF for index in range(16)}, "temps": {}, "memory": {},
             "events": [], "seed": seed}
    state["regs"][D7] = (seed * 7) & 0x3E
    label, steps = function_.entry, 0
    while label is not None and steps < 60:
        steps += 1
        block = function_.blocks[label]
        for statement in block.statements:
            if isinstance(statement, ir.SetReg):
                state["regs"][statement.index] = evaluate(statement.value, state)
            elif isinstance(statement, ir.SetTemp):
                state["temps"][statement.temp.name] = evaluate(statement.value, state)
            elif isinstance(statement, ir.Store):
                address = evaluate(statement.address, state) & 0xFFFFFF
                value = evaluate(statement.value, state) & ((1 << statement.bits) - 1)
                state["memory"][address] = value
                state["events"].append(("store", address, statement.bits, value))
            elif isinstance(statement, ir.Call):       # hands back the register return_address says, in a way that is made up
                state["regs"][statement.return_address] = (state["regs"][statement.return_address] * 31 + 17) & 0x3E
                state["events"].append(("call", statement.target))
            elif isinstance(statement, ir.Effect):
                state["events"].append(("effect",))
        end = block.end
        if isinstance(end, ir.Goto):
            label = end.target
        elif isinstance(end, ir.Branch):
            label = end.target if evaluate(end.condition, state) else end.otherwise
        else:
            label = None
    return state["events"], dict(state["regs"])


def random_statements(rng, names, count):
    out = []
    for _ in range(count):
        choice = rng.random()
        name = rng.choice(names)
        if choice < 0.10:
            out.append(ir.SetReg(rng.choice((A6, A5)), const(rng.choice((VARIABLE, VARIABLE, TABLE, SPRITES, OTHER)))))
        elif choice < 0.18:
            out.append(ir.SetReg(D7, rng.choice((const(rng.choice((0, 2, 6))), add(reg(D7), const(rng.choice((1, 2))))))))
        elif choice < 0.40:
            base = reg(rng.choice((A6, A5)))
            rest = rng.choice((reg(D7), reg(D7), reg(D7), const(rng.choice((2, 4))), temp(rng.choice(names)), ir.Load(const(0x104010), 16)))
            out.append(ir.SetTemp(temp(name), add(base, rest) if rng.random() < 0.85 else add(rest, base)))
        elif choice < 0.55:
            out.append(ir.SetTemp(temp(rng.choice(names) + "v", 8), ir.Load(temp(name), 8)))
        elif choice < 0.72:
            out.append(ir.Store(temp(name), add(temp(rng.choice(names) + "v", 8), const(1, 8)), 8))
        elif choice < 0.78:
            out.append(ir.SetTemp(temp(name), const(rng.choice((0x104100, 0x20)))))
        elif choice < 0.84:
            out.append(ir.SetTemp(temp(name + "v", 8), ir.Load(add(reg(rng.choice((A6, A5))), const(4)), 8)))
        elif choice < 0.90:
            out.append(ir.Call(target=9, return_address=rng.choice((D7, A6, 3))))
        else:
            out.append(ir.Effect("effect", ()))
    return out


def initial(rng):
    """everything a temporary is read through starts set: a program that reads one that was never set is not one"""
    names = ["a", "b", "c"]
    return [ir.SetTemp(temp(name), const(0x104200)) for name in names] + \
           [ir.SetTemp(temp(name + "v", 8), const(1, 8)) for name in names], names


def random_program(rng):
    start, names = initial(rng)
    statements = start + random_statements(rng, names, rng.randint(4, 14))
    if rng.random() < 0.5:
        return function(statements)
    left = random_statements(rng, names, rng.randint(0, 3))
    right = random_statements(rng, names, rng.randint(0, 3))
    if rng.random() < 0.6:       # both ways the same constant: the join knows it
        value = rng.choice((VARIABLE, TABLE))
        left.insert(0, ir.SetReg(A6, const(value)))
        right.insert(0, ir.SetReg(A6, const(value)))
    blocks = {2: Block(2, left, ir.Goto(4)), 3: Block(3, right, ir.Goto(4)),
              4: Block(4, random_statements(rng, names, rng.randint(2, 6)), ir.Return())}
    return function(statements, ir.Branch(ir.op("eq", (reg(D0), const(1)), 1), 2, 3), blocks)


def one_program(module, original, number, label):
    """(statements changed, [what failed]) for one program"""
    changed, found = 0, []
    # nothing changes with both off, and the defaults are the base's
    copy_off, copy_old = copy.deepcopy(original), copy.deepcopy(original)
    found_off = module.table_bases(copy_off, calls(copy_off), (), is_table)
    found_old = old.table_bases(copy_old, calls(copy_old), (), is_table)
    if found_off != found_old or shown(copy_off) != shown(copy_old):
        found.append(f"{label}: program {number}: the defaults differ from {BASE}")
    copy_none = copy.deepcopy(original)
    if module.table_bases(copy_none, calls(copy_none), (), is_base, loads=False, temps=False)             or shown(copy_none) != shown(original):
        found.append(f"{label}: program {number}: loads and temps off changed something")
    # on: the same reads and writes, and the same registers at the end
    for options in ({"loads": False, "temps": True}, {"loads": True, "temps": True}):
        on = copy.deepcopy(original)
        changed += module.table_bases(on, calls(on), (), is_base, **options)
        for state in (1, 2, 3, 4):
            if run(on, state) != run(original, state):
                found.append(f"{label}: program {number}: {options}: running it differs (state {state})")
                break
    return changed, found


def random_checks(module, label, programs, seed, report=True):
    """the programs are made one after the other (one generator), checked in threads, the results joined in their order"""
    rng = random.Random(seed)
    originals = [random_program(rng) for _ in range(programs)]
    with ThreadPoolExecutor(max_workers=16) as pool:
        results = list(pool.map(lambda number: one_program(module, originals[number], number, label), range(programs)))
    changed = sum(found[0] for found in results)
    bad = sum(1 for found in results if found[1])
    if report:
        for found in results:
            for message in found[1]:
                check(False, message)
    return changed, bad


def broken(replacements, name):
    text = source
    for old_text, new_text in replacements:
        if text.count(old_text) != 1:
            raise SystemExit(f"{name}: the check's own edit does not fit expressions.py ({old_text!r} found {text.count(old_text)} times)")
        text = text.replace(old_text, new_text)
    return load(text, "expressions_broken")


BROKEN = {
    "forgets a call": [("                elif isinstance(statement, (ir.Call, ir.Effect)):\n                    bound.clear()",
                        "                elif isinstance(statement, (ir.Call, ir.Effect)):\n                    pass")],
    "forgets a register set again": [("                    for name in [name for name, (_, registers) in bound.items() if statement.index in registers]:\n"
                                      "                        del bound[name]", "                    pass")],
    "forgets a temporary set again": [("                bound.pop(statement.temp.name, None)", "                pass")],
    "lets a read of memory into the sum": [("for node in ir.walk(folded)):\n                    statement.value = folded",
                                            "for node in ()):\n                    statement.value = folded")],
}


if __name__ == "__main__":
    programs = int(sys.argv[1]) if len(sys.argv) > 1 else 4000
    seed = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    hand()
    changed, bad = random_checks(new, "on", programs, seed)
    check(changed > 0, "the option never changed anything on those programs")
    print(f"{programs} random programs, {changed} statements changed with the option on")
    for name, replacements in BROKEN.items():
        try:
            module = broken(replacements, name)
        except SyntaxError as error:
            check(False, f"the version that {name} does not compile: {error}")
            continue
        _, found = random_checks(module, name, programs, seed, report=False)
        check(found > 0, f"the version that {name} passes: the check does not see it")
        print(f"  the version that {name}: {found} programs fail, as they must")
    print("FAILED" if failures else "ok")
    sys.exit(1 if failures else 0)
