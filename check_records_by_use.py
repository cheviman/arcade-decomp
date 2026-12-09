"""Tries pointers.py's BY_USE_RECORDS (POINTERS_BY_USE_RECORDS) on made-up IR: no ROM, no game, no analysis.

    python -B check_records_by_use.py [programs] [seed]

ENTRY_BY_USE says a parameter register a function passes on as it came in, to a function that takes a structure there, is that
structure in the function too. It stopped at the records of the program's data (ROM_STRUCTS); with BY_USE_RECORDS the records
are taken too, so that a cursor a function walks through (a field at a time, "(A0)+") reads as the record's fields.
 - by hand: a function that passes A0 on as it found it to one that takes a record there reads its own accesses through A0
   (a cursor that advances field by field too, in a chain, through a tail call, past the end of the record into the next one)
   as that record's fields; one that changes A0 before the call, passes it on to callees that say two things (a record and an
   object), or has a kind for it already (its callers', or a param line's), does not; the work RAM's structures are the same;
 - random programs (calls in any order, loops included, parameters hinted at random, records and objects): with the option off
   everything the typing says (fields, accesses, entry and exit kinds, what each function takes by use) is the same as 27a7101's
   pointers.py, loaded from git, with ENTRY_BY_USE on in both; with it on, every access the option off types is typed the same,
   and the only ones it adds are accesses through the registers the callers do not know about.
Exit 1 when a check fails."""
import importlib.util
import random
import subprocess
import sys
import types
from pathlib import Path

CORE = Path(__file__).resolve().parent
BASE = "27a7101"       # the commit the option is added to: pointers.py as it was
sys.dont_write_bytecode = True
sys.path.insert(0, str(CORE))
from decompiler import pointers as new  # noqa: E402
from decompiler.function import Block, Function  # noqa: E402
from v60 import ir  # noqa: E402

source = subprocess.run(["git", "-C", str(CORE), "show", f"{BASE}:decompiler/pointers.py"], capture_output=True,
                        text=True, check=True).stdout
spec = importlib.util.spec_from_loader("pointers_base", loader=None)
old = importlib.util.module_from_spec(spec)
old.__package__ = "decompiler"
exec(compile(source, "pointers_base.py", "exec"), old.__dict__)

A0, A1, A2, D0 = 8, 9, 10, 0
STRUCTS = {"object": 0x80, "enemy": 0x40, "record": 0x0A, "other": 0x08}
ROM = {"record", "other"}
OBJECT, ENEMY, RECORD, OTHER = ("object", 0), ("enemy", 0), ("record", 0), ("other", 0)
failures = []


def check(ok, what):
    if not ok:
        failures.append(what)
        print("FAIL:", what)


def reg(index):
    return ir.Reg(index, 32)


def const(value):
    return ir.Const(value, 32)


def at(register, offset):
    return reg(register) if not offset else ir.op("add", [reg(register), const(offset)], 32)


def load(name, register, offset, bits=8):
    return ir.SetTemp(ir.Temp(name, bits), ir.Load(at(register, offset), bits))


def store(register, offset, value=0, bits=8):
    return ir.Store(at(register, offset), const(value), bits)


def advance(register, by):
    return ir.SetReg(register, ir.op("add", [reg(register), const(by)], 32))


def function(entry, statements, end=None):
    return Function(entry, f"f{entry:X}", {entry: Block(entry, list(statements), end if end is not None else ir.Return())})


class Flow:
    def __init__(self, functions):
        self.functions = functions
        self.summaries = {entry: types.SimpleNamespace(base={("r", A0, "x"), ("r", A1, "x"), ("r", A2, "x")}, passes={},
                                                       writes=set()) for entry in functions}

    def call_targets(self, call):
        return [call.target]

    def statement_writes(self, statement):
        return set()


def run(module, functions, hints=None, records=None):
    """(the typing, fields, accesses); 'records': BY_USE_RECORDS for the module that has it"""
    module.STRUCTS = dict(STRUCTS)
    module.ROM_STRUCTS = set(ROM)
    module.RUNS = set(ROM)
    module.ENTRY_BY_USE = True
    if records is not None:
        module.BY_USE_RECORDS = records
    signatures = {entry: types.SimpleNamespace(params={("r", index) for index in (A0, A1, A2)}, results=set())
                  for entry in functions}
    typed = module.Program(functions, Flow(functions), signatures, {entry: {} for entry in functions}, (),
                           hints=hints or {})
    fields, accesses = typed.run()
    return typed, fields, accesses


def summary(functions, fields):
    """{entry: [(struct, offset) of each access the function's statements make, in order]}"""
    out = {}
    for entry, function_ in functions.items():
        found = []
        for block in function_.blocks.values():
            for statement in list(block.statements) + [block.end]:
                if isinstance(statement, ir.Store):
                    hit = fields[entry].get(id(statement))
                    found.append(hit[:2] if hit else None)
                for expression in ir.statement_expressions(statement):
                    for node in ir.walk(expression):
                        if isinstance(node, ir.Load):
                            hit = fields[entry].get(id(node))
                            found.append(hit[:2] if hit else None)
        out[entry] = found
    return out


# ---- by hand ----
def hand():
    G, F, W, H, I, K, J, L, M, N, P, Q = 0x200, 0x100, 0x300, 0x400, 0x500, 0x600, 0x700, 0x800, 0x900, 0xA00, 0xB00, 0xC00
    O = 0xD00      # takes A0 as an object (the work RAM's structure)
    functions = {
        G: function(G, [load("t", A0, 4)]),                                         # takes A0 as a record
        F: function(F, [ir.Call(target=G), load("t", A0, 6)]),                      # passes it on, then reads it
        W: function(W, [ir.Call(target=G), load("a", A0, 0, 16), advance(A0, 2), load("b", A0, 0, 16), advance(A0, 2),
                        load("c", A0, 0, 32), advance(A0, 4), load("d", A0, 0, 8)]),     # walks it field by field, into the next
        H: function(H, [advance(A0, 8), ir.Call(target=G), load("t", A0, 2)]),      # changes A0 first
        K: function(K, [load("t", A0, 2)]),                                         # takes A0 as an "other" record
        I: function(I, [ir.Call(target=G), ir.Call(target=K), load("t", A0, 2)]),   # two callees disagree
        J: function(J, [ir.Call(target=F), load("t", A0, 8), store(A0, 2)]),        # a chain: F, then G
        L: function(L, [load("t", A0, 8)], end=ir.TailCall(target=G)),              # a tail call
        M: function(M, [load("t", A1, 2), ir.Call(target=G)]),                      # passes A0 only: A1 unknown
        N: function(N, [ir.Call(target=G), load("t", A0, 2)]),                      # its caller says A0 is an "other" record
        O: function(O, [load("t", A0, 0x28)]),                                      # takes A0 as an object
        P: function(P, [ir.Call(target=O), load("t", A0, 0x30)]),                   # passes it on to the object's: either way
        Q: function(Q, [ir.Call(target=G), ir.Call(target=O), load("t", A0, 2)]),   # a record and an object
    }
    caller = 0xE00
    functions[caller] = function(caller, [ir.Call(target=N)])
    hints = {G: {A0: RECORD}, K: {A0: OTHER}, O: {A0: OBJECT}, caller: {A0: OTHER}}
    for records in (False, True):
        _, fields, _ = run(new, functions, hints, records)
        found = summary(functions, fields)
        record = lambda offset: ("record", offset)    # noqa: E731
        want = {
            F: [record(6)] if records else [None],
            W: [record(0), record(2), record(4), record(8)] if records else [None, None, None, None],
            H: [None],
            I: [None],
            J: [record(8), record(2)] if records else [None, None],
            L: [record(8)] if records else [None],
            M: [None],
            P: [("object", 0x30)],                                                  # a structure of the work RAM: always
            Q: [("object", 2)],                                                    # the structure of the work RAM wins
        }
        for entry, expected in want.items():
            check(found[entry] == expected, f"records {records}: {functions[entry].name}: {found[entry]} (wanted {expected})")
        check(found[G] == [("record", 4)], f"records {records}: G's own hint: {found[G]}")
        # N: its caller says the other record: what the callers say wins over what N's own use says
        check(found[N][0] is None or found[N][0][0] == "other", f"records {records}: N is no record of G's: {found[N]}")


# ---- random ----
def random_program(rng, count):
    entries = [0x100 * (number + 1) for number in range(count)]
    functions, hints = {}, {}
    for entry in entries:
        statements = []
        for _ in range(rng.randint(1, 7)):
            choice = rng.random()
            register = rng.choice((A0, A1, A2))
            if choice < 0.25:
                statements.append(load("t%d" % len(statements), register, rng.choice((0, 2, 4, 6, 8, 0x10, 0x28, 0x30))))
            elif choice < 0.4:
                statements.append(store(register, rng.choice((0, 2, 4, 6, 0x20, 0x31))))
            elif choice < 0.7:
                statements.append(ir.Call(target=rng.choice(entries)))
            elif choice < 0.8:
                statements.append(ir.SetReg(register, ir.op("add", [reg(rng.choice((A0, A1, A2))),
                                                                    const(rng.choice((0, 2, 4, 8, 0x80)))], 32)))
            elif choice < 0.9:
                statements.append(ir.SetReg(register, const(rng.choice((0x180000, 0x180080, 0x104000, 0x13FB8)))))
            else:
                statements.append(ir.Effect("effect", ()))
        end = ir.Return() if rng.random() < 0.8 else ir.TailCall(target=rng.choice(entries))
        blocks = {entry: Block(entry, statements, end)}
        if rng.random() < 0.4:          # a second block, a branch or a loop
            label = entry + 1
            blocks[label] = Block(label, [load("u", rng.choice((A0, A1)), rng.choice((0, 2, 0x30)))], ir.Return())
            blocks[entry].end = ir.Branch(ir.op("eq", [reg(D0), const(0)], 1), label, entry if rng.random() < 0.3 else label)
            if rng.random() < 0.5:
                blocks[label].end = ir.Goto(entry)
        functions[entry] = Function(entry, f"f{entry:X}", blocks)
        if rng.random() < 0.4:
            hints[entry] = {rng.choice((A0, A1, A2)): rng.choice((OBJECT, ENEMY, RECORD, OTHER))}
    return functions, hints


def everything(typed):
    return typed.entry_kinds, typed.exit_kinds, typed.by_use


def random_checks(programs, seed):
    rng = random.Random(seed)
    added = 0
    for number in range(programs):
        functions, hints = random_program(rng, rng.randint(2, 7))
        typed_old, fields_old, accesses_old = run(old, functions, hints)
        typed_off, fields_off, accesses_off = run(new, functions, hints, False)
        typed_on, fields_on, accesses_on = run(new, functions, hints, True)
        check(fields_old == fields_off and accesses_old == accesses_off and everything(typed_old) == everything(typed_off),
              f"program {number}: option off differs from {BASE}")
        for entry in functions:
            for key, hit in fields_off[entry].items():
                if fields_on[entry].get(key) != hit:
                    check(False, f"program {number}: {functions[entry].name}: a typed access changed with the option on")
            added += len(fields_on[entry]) - len(fields_off[entry])
            # what the option adds is a record's (or the program ROM, where two records meet), never a structure of the work RAM's
            for key, hit in fields_on[entry].items():
                if key not in fields_off[entry]:
                    check(hit[0] in ROM or hit[0] == "rom", f"program {number}: {functions[entry].name}: the option typed an access as {hit[0]}")
    return added


def profile_check():
    """The setting is read from the game's profile where one is loaded, and the module's own is the default."""
    functions = {0x100: function(0x100, [load("t", A0, 0, 8)])}
    module = types.ModuleType("game_profile")
    module.POINTERS_BY_USE_RECORDS = True
    sys.modules["game_profile"] = module
    try:
        new.BY_USE_RECORDS = False
        typed, _, _ = run(new, functions, {})
        check(typed.by_use_records is True, "the profile's POINTERS_BY_USE_RECORDS is not read")
        module.POINTERS_BY_USE_RECORDS = False
        typed, _, _ = run(new, functions, {})
        check(typed.by_use_records is False, "the profile's POINTERS_BY_USE_RECORDS False is not read as off")
    finally:
        del sys.modules["game_profile"]
    typed, _, _ = run(new, functions, {})
    check(typed.by_use_records is False, "off by default")


if __name__ == "__main__":
    programs = int(sys.argv[1]) if len(sys.argv) > 1 else 300
    seed = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    hand()
    profile_check()
    added = random_checks(programs, seed)
    print(f"{programs} random programs, {added} accesses typed that the option off leaves untyped")
    print("FAILED" if failures else "ok")
    sys.exit(1 if failures else 0)
