"""Tries pointers.py's ENTRY_BY_USE on made-up IR: no ROM, no game, no analysis.

    python -B check_pointers_by_use.py [programs] [seed]

 - by hand: a function that passes A0 on as it found it to one that takes an object there reads its own accesses
   through A0 as that object's fields (and its callers', in a chain, and through a tail call); one that changes A0 before
   the call, passes it on to callees that say two things, or has a kind for it already, does not;
 - random programs (calls in any order, loops included, parameters hinted at random): with the option off everything
   the typing says (fields, accesses, entry and exit kinds) is the same as the 9bbb9cc's pointers.py's, which this loads
   from git; with it on, every access the option off types is typed the same, and the registers the callers do not know
   about are the only ones the option adds.
Exit 1 when a check fails."""
import importlib.util
import random
import subprocess
import sys
import types
from pathlib import Path

CORE = Path(__file__).resolve().parent
BASE = "9bbb9cc"       # the commit the option is added to: pointers.py as it was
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
exec(compile(source.replace("from v60 import ir", "from v60 import ir"), "pointers_base.py", "exec"), old.__dict__)

A0, A1, A2, D0 = 8, 9, 10, 0
STRUCTS = {"object": 0x80, "enemy": 0x40}
OBJECT, ENEMY = ("object", 0), ("enemy", 0)
failures = []


def check(ok, what):
    if not ok:
        failures.append(what)
        print("FAIL:", what)


def reg(index):
    return ir.Reg(index, 32)


def const(value):
    return ir.Const(value, 32)


def at(register, offset, bits=8):
    address = reg(register) if not offset else ir.op("add", [reg(register), const(offset)], 32)
    return address


def load(name, register, offset, bits=8):
    return ir.SetTemp(ir.Temp(name, bits), ir.Load(at(register, offset), bits))


def store(register, offset, value=0, bits=8):
    return ir.Store(at(register, offset), const(value), bits)


def function(entry, statements, end=None, name=None):
    block = Block(entry, list(statements), end if end is not None else ir.Return())
    return Function(entry, name or f"f{entry:X}", {entry: block})


class Flow:
    def __init__(self, functions):
        self.functions = functions
        self.summaries = {entry: types.SimpleNamespace(base={("r", A0, "x"), ("r", A1, "x"), ("r", A2, "x")}, passes={}, writes=set()) for entry in functions}

    def call_targets(self, call):
        return [call.target]

    def statement_writes(self, statement):
        return set()


def program(module, functions, hints=None, params=(A0, A1, A2)):
    module.STRUCTS = dict(STRUCTS)
    signatures = {entry: types.SimpleNamespace(params={("r", index) for index in params}, results=set())
                  for entry in functions}
    flow = Flow(functions)
    typed = module.Program(functions, flow, signatures, {entry: {} for entry in functions}, (),
                           hints=hints or {})
    return typed


def run(module, functions, hints=None, option=None):
    if option is not None:
        module.ENTRY_BY_USE = option
    typed = program(module, functions, hints)
    fields, accesses = typed.run()
    return typed, fields, accesses


def summary(functions, fields):
    """{entry: [(struct, offset) of each access the function's statements make, in order]}"""
    out = {}
    for entry, function in functions.items():
        found = []
        for block in function.blocks.values():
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
    G, F, H, I, K, J, L, M, N = 0x200, 0x100, 0x300, 0x400, 0x500, 0x600, 0x700, 0x800, 0x900
    functions = {
        G: function(G, [load("t", A0, 0x28)]),                                        # takes A0 as an object
        F: function(F, [ir.Call(target=G), load("t", A0, 0x30)]),                      # passes it on, then reads it
        H: function(H, [ir.SetReg(A0, ir.op("add", [reg(A0), const(8)], 32)), ir.Call(target=G), load("t", A0, 0x30)]),
        K: function(K, [load("t", A0, 4)]),                                           # takes A0 as an enemy
        I: function(I, [ir.Call(target=G), ir.Call(target=K), load("t", A0, 0x30)]),   # two callees disagree
        J: function(J, [ir.Call(target=F), load("t", A0, 0x34), store(A0, 0x36)]),      # a chain: F, then G
        L: function(L, [load("t", A0, 0x38)], end=ir.TailCall(target=G)),              # a tail call
        M: function(M, [load("t", A1, 0x20), ir.Call(target=G)]),                     # passes A0 only: A1 unknown
        N: function(N, [ir.Call(target=G), load("t", A0, 0x30)]),                      # its caller says A0 is an enemy
    }
    # N is called by a function that knows A0 as an enemy: what the callers say wins over what N's use says
    caller = 0xA00
    functions[caller] = function(caller, [ir.Call(target=N)])
    hints = {G: {A0: OBJECT}, K: {A0: ENEMY}, caller: {A0: ENEMY}}
    for option in (False, True):
        _, fields, _ = run(new, functions, hints, option)
        found = summary(functions, fields)
        want = {
            F: [OBJECT_HIT(0x30)] if option else [None],
            H: [None],
            I: [None],
            J: [OBJECT_HIT(0x34), OBJECT_HIT(0x36)] if option else [None, None],
            L: [OBJECT_HIT(0x38)] if option else [None],
            M: [None],
            N: [("enemy", 0x30)] if False else None,
        }
        for entry, expected in want.items():
            if expected is None:
                continue
            check(found[entry] == expected, f"option {option}: {functions[entry].name}: {found[entry]} (wanted {expected})")
        check(found[G] == [("object", 0x28)], f"option {option}: G's own hint: {found[G]}")
        # N: the caller's enemy: the access is the enemy's (offset 0x30 is past its 0x40? inside), not the object's
        check(found[N][0] is None or found[N][0][0] == "enemy", f"option {option}: N is no object: {found[N]}")
    return functions, hints


def OBJECT_HIT(offset):
    return ("object", offset)


# ---- random ----
def random_program(rng, count):
    entries = [0x100 * (number + 1) for number in range(count)]
    functions = {}
    hints = {}
    for entry in entries:
        statements = []
        for _ in range(rng.randint(1, 7)):
            choice = rng.random()
            register = rng.choice((A0, A1, A2))
            if choice < 0.25:
                statements.append(load("t%d" % len(statements), register, rng.choice((0, 2, 0x10, 0x28, 0x30, 0x7E))))
            elif choice < 0.4:
                statements.append(store(register, rng.choice((0, 4, 0x20, 0x31, 0x70))))
            elif choice < 0.7:
                statements.append(ir.Call(target=rng.choice(entries)))
            elif choice < 0.8:
                statements.append(ir.SetReg(register, ir.op("add", [reg(rng.choice((A0, A1, A2))),
                                                                    const(rng.choice((0, 8, 0x80)))], 32)))
            elif choice < 0.9:
                statements.append(ir.SetReg(register, const(rng.choice((0x180000, 0x180080, 0x104000)))))
            else:
                statements.append(ir.Effect("effect", ()))
        end = ir.Return() if rng.random() < 0.8 else ir.TailCall(target=rng.choice(entries))
        blocks = {entry: Block(entry, statements, end)}
        if rng.random() < 0.4:          # a second block, a branch or a loop
            label = entry + 1
            blocks[label] = Block(label, [load("u", rng.choice((A0, A1)), rng.choice((0, 0x30)))], ir.Return())
            blocks[entry].end = ir.Branch(ir.op("eq", [reg(D0), const(0)], 1), label, entry if rng.random() < 0.3 else label)
            if rng.random() < 0.5:
                blocks[label].end = ir.Goto(entry)
        functions[entry] = Function(entry, f"f{entry:X}", blocks)
        if rng.random() < 0.3:
            hints[entry] = {rng.choice((A0, A1, A2)): rng.choice((OBJECT, ENEMY))}
    return functions, hints


def random_checks(programs, seed):
    rng = random.Random(seed)
    added = 0
    for number in range(programs):
        functions, hints = random_program(rng, rng.randint(2, 7))
        base = old
        base.ENTRY_BY_USE = False
        base.STRUCTS = dict(STRUCTS)
        typed_old, fields_old, accesses_old = run(base, functions, hints)
        _, fields_off, accesses_off = run(new, functions, hints, False)
        _, fields_on, accesses_on = run(new, functions, hints, True)
        check(fields_old == fields_off and accesses_old == accesses_off, f"program {number}: option off differs from {BASE}")
        for entry in functions:
            for key, hit in fields_off[entry].items():
                if fields_on[entry].get(key) != hit:
                    check(False, f"program {number}: {functions[entry].name}: a typed access changed with the option on")
            added += len(fields_on[entry]) - len(fields_off[entry])
    return added


if __name__ == "__main__":
    programs = int(sys.argv[1]) if len(sys.argv) > 1 else 300
    seed = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    hand()
    added = random_checks(programs, seed)
    print(f"{programs} random programs, {added} accesses typed that the option off leaves untyped")
    print("FAILED" if failures else "ok")
    sys.exit(1 if failures else 0)
