"""Tries cprint.py's CAST_BOUNDS and emit.py's CAST_IMPLICIT on made-up IR: no ROM, no game, no analysis.

    python -u check_casts.py [programs] [seed] [--keep DIR]

 - the text: with both options off every program prints as the cprint.py of 27a7101 does (loaded from git), byte for
   byte (the plain value, the narrowed assignment, the switch);
 - the values: the same programs, printed with the options off and on, compiled as C (Visual Studio's cl through vcvars64:
   no other compiler here) and run on edge and random inputs, give the same result, and the result the IR means (a
   small evaluator of the IR, below). The programs are: a value of 8, 16 or 32 bits (random trees of add, sub, mul, and,
   or, xor, not, neg, shifts by numbers, comparisons, select, division by a number, zero and sign extensions, cuts, reads
   of memory, and the shapes the 68000 makes of a register's part: (x & ~0xFF00) | (y & 0xFF00), b << 8 | c), a value
   assigned to a variable of 8 or 16 bits (decompiler/emit.py narrowed), a value stored in 8 or 16 bits (stored), and
   a switch on a sign extension (switch_value).
Prints how many casts each option takes out of the printed C. Exit 1 when a check fails."""
import importlib.util
import os
import random
import re
import subprocess
import sys
import tempfile
from pathlib import Path

CORE = Path(__file__).resolve().parent
BASE = "27a7101"       # the commit the options are added to: cprint.py as it was
sys.dont_write_bytecode = True
sys.path.insert(0, str(CORE))
from decompiler import cprint as new  # noqa: E402
from decompiler import emit  # noqa: E402
from v60 import ir  # noqa: E402

source = subprocess.run(["git", "-C", str(CORE), "show", f"{BASE}:decompiler/cprint.py"], capture_output=True,
                        text=True, check=True).stdout
spec = importlib.util.spec_from_loader("cprint_base", loader=None)
old = importlib.util.module_from_spec(spec)
old.__package__ = "decompiler"
exec(compile(source, "cprint_base.py", "exec"), old.__dict__)

failures = []
VARIABLES = {0: ("a", 8), 1: ("b", 16), 2: ("c", 32), 3: ("d", 16), 4: ("e", 8), 5: ("f", 32)}
CAST = re.compile(r"\((?:u?int(?:8|16|32)_t)\)")


def check(ok, what):
    if not ok:
        failures.append(what)
        if len(failures) <= 12:
            print("FAIL:", what)


class Names:
    """What the printer asks the emitter: the variables the registers are, and nothing else."""

    def register_node(self, node):
        return VARIABLES[node.index]

    def memory(self, node):
        return None

    def board_register(self, address):
        return None

    def link(self, node):
        return False

    def pointer(self, node):
        return False


# ---- the IR's meaning ----

def mask(bits):
    return (1 << bits) - 1


def signed(value, bits):
    return value - (1 << bits) if value >> (bits - 1) else value


def memory_value(address, bits):
    return (((address & 0xFFFFFFFF) * 2654435761 & 0xFFFFFFFF) >> 7) & mask(bits)


def evaluate(node, env):
    """The value of 'node' (a number of node.bits bits) with the variables 'env' (register index -> value)."""
    bits = node.bits
    if isinstance(node, ir.Const):
        return node.value & mask(bits)
    if isinstance(node, ir.Reg):
        return env[node.index] & mask(bits)
    if isinstance(node, ir.Load):
        return memory_value(evaluate(node.address, env), bits)
    name, args = node.name, node.args
    a = evaluate(args[0], env)
    if name in ("zext", "fits"):
        return a
    if name == "trunc":
        return a & mask(bits)
    if name == "sext":
        return signed(a, args[0].bits) & mask(bits)
    if name == "not":
        return ~a & mask(bits)
    if name == "neg":
        return -a & mask(bits)
    b = evaluate(args[1], env) if len(args) > 1 else None
    if name == "select":
        return evaluate(args[1], env) if a else evaluate(args[2], env)
    width = args[0].bits
    table = {"add": lambda: a + b, "sub": lambda: a - b, "mul": lambda: a * b, "and": lambda: a & b,
             "or": lambda: a | b, "xor": lambda: a ^ b, "shl": lambda: a << b, "shr": lambda: a >> b,
             "sar": lambda: signed(a, width) >> b, "udiv": lambda: a // b, "urem": lambda: a % b,
             "eq": lambda: int(a == b), "ne": lambda: int(a != b), "ult": lambda: int(a < b),
             "ule": lambda: int(a <= b), "lt": lambda: int(signed(a, width) < signed(b, width)),
             "le": lambda: int(signed(a, width) <= signed(b, width))}
    return table[name]() & mask(bits)


# ---- made-up programs ----

def const(value, bits):
    return ir.Const(value, bits)


def adapt(node, bits, rng):
    """'node' as a value of 'bits' bits: widened with zeros or with its sign, or cut."""
    if node.bits == bits:
        return node
    if node.bits < bits:
        return ir.sext(node, bits) if rng.random() < 0.3 else ir.zext(node, bits)
    return ir.trunc(node, bits)


def interesting(bits, rng):
    pick = rng.random()
    if pick < 0.35:
        return rng.choice([0, 1, 2, 3, 7, 8, 0x7F, 0x80, 0xFF, 0x100, 0x7FFF, 0x8000, 0xFFFF, 0xFF00, 0xFFFF00FF,
                           0xFFFFFF00, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF, 0xFFFF0000, 0x1F, 0x3FF]) & mask(bits)
    return rng.randrange(1 << bits) if pick < 0.7 else rng.randrange(min(1 << bits, 300))


def leaf(bits, rng):
    pick = rng.random()
    if pick < 0.55:
        choices = [index for index, (_, width) in VARIABLES.items() if width == bits]
        if choices:
            return ir.Reg(rng.choice(choices), bits)
        index = rng.choice(list(VARIABLES))
        return adapt(ir.Reg(index, VARIABLES[index][1]), bits, rng)
    if pick < 0.9:
        return const(interesting(bits, rng), bits)
    address = const(rng.randrange(1 << 20), 32) if rng.random() < 0.5 else ir.Reg(2, 32)
    return ir.Load(address, bits)


def shapes(bits, depth, rng):
    """The shapes the 68000's code makes of a part of a register: a byte kept and another put in, a word of two bytes."""
    if bits == 16 and rng.random() < 0.5:
        keep = adapt(gen(16, depth - 1, rng), 32, rng)
        low = gen(32, depth - 1, rng)
        merged = ir.op("or", (ir.op("and", (keep, const(0xFFFF00FF, 32)), 32), ir.op("and", (low, const(0xFF00, 32)), 32)), 32)
        return ir.trunc(merged, 16)
    if bits == 32 and rng.random() < 0.5:
        high = ir.op("shl", (ir.zext(gen(rng.choice([8, 16]), depth - 1, rng), 32), const(rng.choice([8, 7, 1, 2, 5, 16, 20]), 8)), 32)
        return ir.op(rng.choice(["or", "add"]), (high, ir.zext(gen(8, depth - 1, rng), 32)), 32)
    if bits == 16:
        return ir.trunc(ir.op("and", (gen(32, depth - 1, rng), const(rng.choice([0xFFFF, 0xFFFFF, 0xFF]), 32)), 32), 16)
    return None


def gen(bits, depth, rng):
    if depth <= 0 or rng.random() < 0.12:
        return leaf(bits, rng)
    if rng.random() < 0.18:
        found = shapes(bits, depth, rng)
        if found is not None:
            return found
    kind = rng.random()
    if kind < 0.40:
        name = rng.choice(["add", "sub", "mul", "and", "or", "xor", "add", "and", "or"])
        return ir.op(name, (gen(bits, depth - 1, rng), gen(bits, depth - 1, rng)), bits)
    if kind < 0.47:
        return ir.op(rng.choice(["not", "neg"]), (gen(bits, depth - 1, rng),), bits)
    if kind < 0.62:
        name = rng.choice(["shl", "shl", "shr", "sar"])
        return ir.op(name, (gen(bits, depth - 1, rng), const(rng.randrange(bits if name != "shl" else min(bits, 24)), 8)), bits)
    if kind < 0.74:
        source = rng.choice([8, 16, 32])
        inner = gen(source, depth - 1, rng)
        return adapt(inner, bits, rng) if inner.bits != bits else inner
    if kind < 0.82:
        width = rng.choice([8, 16, 32])
        name = rng.choice(["eq", "ne", "ult", "ule", "lt", "le"])
        flag = ir.op(name, (gen(width, depth - 1, rng), gen(width, depth - 1, rng)), 1)
        return ir.zext(flag, bits) if bits > 1 else flag
    if kind < 0.90:
        flag = ir.op(rng.choice(["eq", "ult"]), (gen(8, depth - 1, rng), gen(8, depth - 1, rng)), 1)
        return ir.op("select", (flag, gen(bits, depth - 1, rng), gen(bits, depth - 1, rng)), bits)
    if kind < 0.95:
        return ir.op(rng.choice(["udiv", "urem"]), (gen(bits, depth - 1, rng), const(rng.randrange(1, 1 << min(bits, 9)), bits)), bits)
    return ir.Load(adapt(gen(16, depth - 1, rng), 32, rng), bits)


# ---- C ----

PRELUDE = """#include <stdint.h>
#include <stdio.h>
static uint32_t mem(uint32_t a, int bits) { return ((a * 2654435761u) >> 7) & (bits == 32 ? 0xFFFFFFFFu : ((1u << bits) - 1u)); }
static uint32_t mem_read8(uint32_t a) { return mem(a, 8); }
static uint32_t mem_read16(uint32_t a) { return mem(a, 16); }
static uint32_t mem_read32(uint32_t a) { return mem(a, 32); }
#define PARAMS uint8_t a, uint16_t b, uint32_t c, uint16_t d, uint8_t e, uint32_t f
#define ARGS(row) (uint8_t)(row)[0], (uint16_t)(row)[1], (row)[2], (uint16_t)(row)[3], (uint8_t)(row)[4], (row)[5]
"""


def rows(rng, count):
    edge = [0, 1, 0x7F, 0x80, 0xFF, 0x100, 0x7FFF, 0x8000, 0xFFFF, 0x10000, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF,
            0xFF00, 0x1234, 0xFFFF00FF]
    found = [[rng.choice(edge) & mask(VARIABLES[i][1]) if True else 0 for i in range(6)] for _ in range(count // 2)]
    found += [[rng.randrange(1 << VARIABLES[i][1]) for i in range(6)] for _ in range(count - count // 2)]
    return found


def count_casts(text):
    return len(CAST.findall(text))


def variants(make):
    """The C of one program with each setting of the options: (off, bounds, implicit, both); 'make' prints it."""
    found = []
    for bounds, implicit in ((False, False), (True, False), (False, True), (True, True)):
        new.CAST_BOUNDS, new.CAST_IMPLICIT = bounds, implicit
        found.append(make(new))
    new.CAST_BOUNDS = new.CAST_IMPLICIT = False
    return found


class Writer:
    """What emit.py's narrowed, stored and switch_value need of the function writer, and nothing more."""
    narrowed = emit.FunctionWriter.narrowed
    stored = emit.FunctionWriter.stored
    switch_value = emit.FunctionWriter.switch_value
    expr = emit.FunctionWriter.expr
    exact = emit.FunctionWriter.exact

    def __init__(self, printer):
        self.printer = printer
        self.widths = {name: bits for name, bits in VARIABLES.values()}
        self.scratch_context = set()
        self.emitter = type("Emitter", (), {"context": set()})()

    def register_read(self, node):
        return VARIABLES[node.index]


emit_source = subprocess.run(["git", "-C", str(CORE), "show", f"{BASE}:decompiler/emit.py"], capture_output=True,
                             text=True, check=True).stdout
emit_spec = importlib.util.spec_from_loader("emit_base", loader=None)
emit_old = importlib.util.module_from_spec(emit_spec)
emit_old.__package__ = "decompiler"
exec(compile(emit_source, "emit_base.py", "exec"), emit_old.__dict__)


class OldWriter(Writer):
    narrowed = emit_old.FunctionWriter.narrowed
    stored = emit_old.FunctionWriter.stored


def build(programs, seed):
    rng = random.Random(seed)
    cases = []    # (kind, node, extra, texts of each variant)
    for number in range(programs):
        kind = rng.choice(["value", "value", "value", "narrow", "stored", "switch"])
        bits = rng.choice([8, 16, 32, 32, 16])
        depth = rng.randrange(1, 5)
        if kind == "value":
            node = gen(bits, depth, rng)
            extra = None
        elif kind == "narrow":
            node = gen(rng.choice([16, 32, 32]), depth, rng)
            extra = rng.choice([8, 16])
        elif kind == "stored":
            node = gen(32, depth, rng)
            extra = rng.choice([8, 16])
        else:
            width = rng.choice([8, 16])
            node = ir.sext(adapt(gen(rng.choice([8, 16, 32]), depth, rng), width, rng), 32)
            limit = 1 << (width - 1) if rng.random() < 0.7 else 1 << (width + 1)
            extra = sorted(rng.sample(range(limit), min(limit, rng.randrange(1, 6))))
        cases.append((kind, node, extra))
    return cases


def text_of(kind, node, extra, printer_module, base=False):
    """The C of one program: with 'base', as 27a7101 printed it (the printer and emit.py's methods from git)."""
    printer = printer_module.Printer(Names())
    if kind == "value":
        return printer.exact(node).text
    writer = Writer(printer)
    if kind == "narrow":
        return (OldWriter if base else Writer)(printer).narrowed(node, extra)
    if kind == "stored":
        return (OldWriter if base else Writer)(printer).stored(node, extra)
    return writer.exact(node) if base else writer.switch_value(node, extra)


def main():
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    programs = int(args[0]) if args else 2000
    seed = int(args[1]) if len(args) > 1 else 1
    keep = Path(sys.argv[sys.argv.index("--keep") + 1]) if "--keep" in sys.argv else None
    cases = build(programs, seed)
    rng = random.Random(seed + 1)
    inputs = rows(rng, 96)
    lines = [PRELUDE, "static const uint32_t IN[%d][6] = {" % len(inputs)]
    lines += ["{" + ", ".join(f"0x{v:X}u" for v in row) + "}," for row in inputs] + ["};"]
    texts = []
    total = [0, 0, 0, 0]
    for number, (kind, node, extra) in enumerate(cases):
        found = variants(lambda module: text_of(kind, node, extra, module))
        # the text: 27a7101's printer and the new one with the options off are the same
        reference = text_of(kind, node, extra, old, True)
        check(found[0] == reference, f"program {number} ({kind}): off prints {found[0]!r}, 27a7101 {reference!r}")
        for index, text in enumerate(found):
            total[index] += count_casts(text)
        texts.append(found)
        for index, text in enumerate(found):
            if kind in ("value", "narrow", "stored"):
                if kind == "value":
                    body = f"return (uint32_t)({text});"
                elif kind == "narrow":
                    body = f"uint{extra}_t v = {text}; return v;"
                else:
                    body = f"uint{extra}_t v = (uint{extra}_t)({text}); return v;"
                lines.append(f"static uint32_t p{number}_{index}(PARAMS) {{ {body} }}")
            else:
                cases_c = "".join(f"case {n}: return {n + 100}u; " for n in extra)
                lines.append(f"static uint32_t p{number}_{index}(PARAMS) {{ switch ({text}) {{ {cases_c}default: return 7u; }} }}")
    lines.append("int main(void)\n{")
    lines.append("\tunsigned bad = 0;")
    lines.append("\tfor (int i = 0; i < %d; i++)\n\t{" % len(inputs))
    for number in range(len(cases)):
        lines.append(f"\t\t{{ uint32_t o = p{number}_0(ARGS(IN[i])), b = p{number}_1(ARGS(IN[i])), c = p{number}_2(ARGS(IN[i])), "
                     f"d = p{number}_3(ARGS(IN[i])); "
                     f"if (i < 12) printf(\"%d %d %u\\n\", {number}, i, o); "
                     f"if (o != b || o != c || o != d) {{ bad++; if (bad < 20) printf(\"DIFF %d %d off=%u bounds=%u "
                     f"implicit=%u both=%u\\n\", {number}, i, o, b, c, d); }} }}")
    lines.append("\t}\n\tprintf(\"bad %u\\n\", bad);\n\treturn bad != 0;\n}")
    work = Path(tempfile.mkdtemp(prefix="check_casts_")) if keep is None else keep
    work.mkdir(parents=True, exist_ok=True)
    c_file = work / "casts.c"
    c_file.write_text("\n".join(lines), encoding="utf8")
    bat = work / "build.cmd"
    bat.write_text('@echo off\r\ncall "C:\\Program Files (x86)\\Microsoft Visual Studio\\18\\BuildTools\\VC\\Auxiliary\\Build\\vcvars64.bat" >nul 2>nul\r\n'
                   f'cd /d "{work}"\r\ncl /nologo /Od /W0 /TC /std:c11 casts.c /Fe:casts.exe >build.log 2>&1\r\n', encoding="ascii")
    built = subprocess.run(["cmd", "/c", str(bat)], capture_output=True, text=True)
    exe = work / "casts.exe"
    if not exe.exists():
        print((work / "build.log").read_text(errors="replace")[:3000])
        check(False, "the C did not compile")
    else:
        run = subprocess.run([str(exe)], capture_output=True, text=True)
        wrong = 0
        for row in run.stdout.splitlines():
            if row.startswith("DIFF"):
                check(False, row)
            elif row.startswith("bad"):
                print(row)
            else:
                number, index, got = map(int, row.split())
                kind, node, extra = cases[number]
                env = dict(zip(range(6), inputs[index]))
                if kind == "value":
                    expected = evaluate(node, env)
                elif kind in ("narrow", "stored"):
                    expected = evaluate(node, env) & mask(extra)
                else:
                    value = evaluate(node, env)
                    expected = value + 100 if value in extra else 7
                if got != expected:
                    wrong += 1
                    check(False, f"program {number} ({kind}) input {index}: the C gives {got}, the IR means {expected}: {texts[number][0]!r}")
        print(f"{len(cases)} programs x {len(inputs)} inputs; casts printed: off {total[0]}, CAST_BOUNDS {total[1]}, "
              f"CAST_IMPLICIT {total[2]}, both {total[3]}; C against the IR's meaning: {wrong} wrong in {min(12, len(inputs))} inputs each")
    if keep is None:
        pass
    print("FAILED" if failures else "ok", len(failures))
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
