"""Tries emit.py's COPY_BACK_DIRECT on made-up programs: no ROM, no game, no analysis.

    python -u check_copy_back.py [programs] [seed] [--keep DIR]

The programs are C functions in the shape the emitter's forward_results gets them (decompiler/emit.py FunctionWriter): the
results are variables of the function, copied in from the caller's pointers at the start ("uint32_t x = *p_x;") and out
at every way out ("*p_x = x; return;"), with early returns, nested ifs, calls of the lower functions of the program (by
the pointers of their results, some of them given the same variable twice), a flag (carry) that is read and set, a result
that only starts as the caller's and is written in part by a callee, a variable that starts at zero, reads of a global,
and the Z80's 16-bit registers. The real forward_results, forward_part, forward_flags and shared_results of this commit
run on them (a stand-in for the writer provides the rest: what the analysis would say).

 - the text: with the option off every function comes out as the commit it was added to (f7da376) writes it, line for line
   (and shared_results gives the same sets); with it on, some come out different (the check says how many lines of
   "*p_x = x; ... return;" go);
 - the values: the same programs, compiled as C (Visual Studio's cl through vcvars64) and run on edge and random inputs
   by three drivers (every result its own variable; the same variable given for two results; the address of a global given
   for a result the functions also read) give the same results as the version that forwards nothing, with the option off
   and with it on; the version that writes through blindly (what shared_results finds, ignored) must differ from it in
   the second and the third, or the check has no teeth;
 - a version that drops every copy back (broken on purpose) must differ from the old text, or the comparison of the text
   has no teeth either.
Exit 1 when a check fails."""
import importlib.util
import random
import re
import subprocess
import sys
import tempfile
from pathlib import Path

CORE = Path(__file__).resolve().parent
BASE = "f7da376"       # the commit the option is added to: decompiler/emit.py as it was
sys.dont_write_bytecode = True
sys.path.insert(0, str(CORE))
from decompiler import cpu  # noqa: E402
from decompiler import emit  # noqa: E402

source = subprocess.run(["git", "-C", str(CORE), "show", f"{BASE}:decompiler/emit.py"], capture_output=True,
                        text=True, check=True).stdout
spec = importlib.util.spec_from_loader("emit_base", loader=None)
old = importlib.util.module_from_spec(spec)
old.__package__ = "decompiler"
exec(compile(source, "emit_base.py", "exec"), old.__dict__)

failures = []
TAB = "\t"
COPY_BACK = re.compile(r"^\t+\*p_\w+ = .*;$")


def check(ok, what):
    if not ok:
        failures.append(what)
        if len(failures) <= 12:
            print("FAIL:", what)


# ---- the stand-in for the writer: what the analysis would say ----

class Vars:
    def __init__(self, live):
        self.live = live    # {register: name of the variable that holds what it held at the start}

    def entry_live(self, register):
        return register in self.live

    def entry_name(self, register):
        return self.live.get(register)


class Emitter:
    def __init__(self, name, params, shared, always_d):
        self.names, self.params, self.shared_results, self.always_d = {0: name}, params, shared, always_d

    def always_covers(self, entry, register, mask):
        return self.always_d    # (what the summaries say of a part that starts at zero: it is written on every way out)

    def param_name(self, entry, value):
        return self.params[value]


def stand_in(module, program, shared):
    """A writer of the class FunctionWriter of 'module' (the new emit, or the old one) for 'program's function."""
    class Writer(module.FunctionWriter):
        def __init__(self):
            self.entry = 0
            self.function = type("F", (), {"name": program.name})()
            self.emitter = Emitter(program.name, program.params, shared, program.always_d)
            self.results = program.results
            self.vars = Vars(program.live)
            self.widths = dict(program.widths)
            self.params = []
            self.not_copied = set()
            self.forwarded = set()
    return Writer()


# ---- the programs ----

class Program:
    pass


def expression(rng, names, bits, depth=2):
    mask = f"0x{(1 << bits) - 1:X}u"
    if depth == 0 or rng.random() < 0.3:
        return rng.choice(names + ["a", f"{rng.randrange(1, 1 << bits)}u"])
    left, right = expression(rng, names, bits, depth - 1), expression(rng, names, bits, depth - 1)
    operator = rng.choice(["+", "-", "^", "|", "&", "*"])
    return f"({left} & {right})" if operator == "&" else f"(({left} {operator} {right}) & {mask})"


def build_function(rng, index, bits, callables, has_part):
    """One function in the shape forward_results gets it. 'callables': the functions below it."""
    dead_y = rng.random() < 0.3
    gname = "G" if bits == 32 else "G16"
    program = Program()
    program.name, program.bits, program.has_part, program.gname = f"f{index}", bits, has_part, gname
    program.results = [("r", 1), ("r", 2)] + ([("r", 3)] if has_part else []) + [("f", "cy")]
    program.params = {("r", 1): "x", ("r", 2): "y", ("r", 3): "d", ("f", "cy"): "carry"}
    kind = rng.choice(["live", "live", "dead_always", "dead_partial"]) if has_part else None
    program.part_kind, program.always_d = kind, kind == "dead_always"
    program.live = {1: "x"}
    if kind == "live":
        program.live[3] = "d"
    if not dead_y:
        program.live[2] = "y"
    program.widths = {"x": bits, "y": bits, "d": 32, "carry": 32, "t": 32}
    copy_out = ["*p_x = x;", "*p_y = y;"]
    if has_part:
        copy_out.append("*p_d = (*p_d & 0xFFFFFF00u) | (d & 0xFFu);")
    copy_out.append("*p_carry = carry;")
    readable = ["x", "y", "carry", "t", gname]

    def statement(depth, indent):
        kind = rng.random()
        pad = TAB * indent
        if kind < 0.3:
            return [f"{pad}{rng.choice(['x', 'x', 'y', 't'])} = {expression(rng, readable, bits)};"]
        if kind < 0.42:
            return [f"{pad}carry = ({expression(rng, readable, bits, 1)} < {expression(rng, readable, bits, 1)});"]
        if kind < 0.56 and callables:
            args = ["&x", "&y", "&carry"]
            if rng.random() < 0.15:
                args[1] = "&x"    # the same variable for two results
            elif bits == 32 and rng.random() < 0.1:
                args[2] = "&x"    # (the flag is 32 bits wide: one of a Z80 register of 16 cannot be the same variable)
            if has_part:
                args.insert(2, "&d")
            return [f"{pad}{rng.choice(callables)}({expression(rng, readable, bits, 1)}, {', '.join(args)});"]
        if kind < 0.62 and has_part:
            return [f"{pad}set_low_byte({expression(rng, readable, bits, 1)}, &d);"]
        if kind < 0.8 and depth < 3:
            test = f"{expression(rng, readable, bits, 1)} > {expression(rng, readable, bits, 1)}"
            lines = [f"{pad}if ({test})", f"{pad}{{"] + block(depth + 1, indent + 1, rng.randrange(1, 4))
            if rng.random() < 0.6:
                lines += [f"{pad}{TAB}" + line for line in copy_out] + [f"{pad}{TAB}return;"]
            lines.append(f"{pad}}}")
            return lines
        return [f"{pad}t = {expression(rng, readable, bits)};"]

    def block(depth, indent, count):
        lines = []
        for _ in range(count):
            lines += statement(depth, indent)
        return lines

    body = []
    if kind == "dead_always":
        body.append(f"{TAB}set_low_byte({expression(rng, ['x', 'a'], bits, 1)}, &d);")    # (every way out has it written)
    if dead_y:
        body.append(f"{TAB}y = {expression(rng, ['x', 'a'], bits, 1)};")    # (always written before it is read)
    body += block(0, 1, rng.randrange(3, 8))
    body += [TAB + line for line in copy_out] + [f"{TAB}return;"]
    program.body = body
    return program


def assemble(program, forwarded, rename):
    """The function's text with the variables declared as declarations() does: the forwarded ones left out."""
    scalar = f"uint{program.bits}_t"
    pointers = [f"{scalar} *p_x", f"{scalar} *p_y"] + (["uint32_t *p_d"] if program.has_part else []) + ["uint32_t *p_carry"]
    head = f"void {rename(program.name)}({scalar} a, {', '.join(pointers)})"
    body = [line for line in program.body]
    if body[-1] == "\treturn;":
        body.pop()
    words = set(re.findall(r"(?<![\w.>])[A-Za-z_]\w*", "\n".join(body)))
    lines = []
    for name, register in (("x", 1), ("y", 2), ("d", 3)):
        if name == "d" and not program.has_part or name in forwarded:
            continue
        kind = scalar if name != "d" else "uint32_t"
        if register in program.live:
            cast = "" if program.widths[name] == 32 else f"({scalar})"
            lines.append(f"{kind} {name} = {cast}*p_{name};")
        elif name in words:
            lines.append(f"{kind} {name} = 0;")
    if "carry" not in forwarded:
        lines.append("uint32_t carry = *p_carry;")
    if "t" in words:
        lines.append("uint32_t t = 0;")
    text = [head, "{"] + [TAB + line for line in lines] + ([""] if lines else []) + body + ["}"]
    text = [re.sub(r"\b(f\d+)\(", lambda match: rename(match.group(1)) + "(", line) if line is not text[0] else line
            for line in text]
    return "\n".join(text) + "\n"


def drivers(programs, rename, number):
    """The C of the three drivers: they are the callers shared_results reads, too."""
    top = programs[-1]
    scalar, name = f"uint{top.bits}_t", rename(top.name)
    part = ", &d" if top.has_part else ""
    declare_d = f"{TAB}uint32_t d = *rd;\n" if top.has_part else ""
    give_d = f"{TAB}*rd = d;\n" if top.has_part else ""
    head = f"void {{}}({scalar} a, {scalar} *rx, {scalar} *ry, uint32_t *rc, uint32_t *rd)\n{{\n"
    texts = {
        "normal": head + f"{TAB}{scalar} x = *rx, y = *ry;\n{TAB}uint32_t carry = *rc;\n{declare_d}"
                  f"{TAB}{name}(a, &x, &y{part}, &carry);\n{TAB}*rx = x;\n{TAB}*ry = y;\n{TAB}*rc = carry;\n{give_d}}}\n",
        "same": head + f"{TAB}{scalar} v = *rx;\n{TAB}uint32_t carry = *rc;\n{declare_d}"
                f"{TAB}{name}(a, &v, &v{part}, &carry);\n{TAB}*rx = v;\n{TAB}*ry = v;\n{TAB}*rc = carry;\n{give_d}}}\n",
        "global": head + f"{TAB}{scalar} y = *ry;\n{TAB}uint32_t carry = *rc;\n{declare_d}"
                  f"{TAB}{top.gname} = *rx;\n{TAB}{name}(a, &{top.gname}, &y{part}, &carry);\n"
                  f"{TAB}*rx = {top.gname};\n{TAB}*ry = y;\n{TAB}*rc = carry;\n{give_d}}}\n",
    }
    return {kind: text.replace("{}", rename("drive_" + kind), 1) for kind, text in texts.items()}


def write_suite(programs, module, option, number, variant, driver):
    """The suite's texts as the driver writes them: once with nothing known to be shared, then again with what the texts
    say is (twice: what is rewritten may share others). 'variant' ref forwards nothing; blind never looks at what is shared."""
    rename = lambda name: f"p{number}_{name}_{variant}_{driver}"
    module.COPY_BACK_DIRECT = option
    module.FLAG_FORWARD = True
    shared = {}
    for _ in range(3):
        texts = {}
        for program in programs:
            writer = stand_in(module, program, shared)
            body = writer.forward_results(list(program.body))
            copy = Program()
            copy.__dict__.update(program.__dict__)
            copy.body = body
            texts[program.name] = (assemble(copy, writer.forwarded, rename), body)
        if variant == "blind":
            break
        found = module.shared_results([text for text, _ in texts.values()] + [drivers(programs, rename, number)[driver]])
        shared = {re.sub(rf"^p{number}_(f\d+)_{variant}_{driver}$", r"\1", name): names for name, names in found.items()}
    module.COPY_BACK_DIRECT = False
    return texts


PRELUDE = """#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
uint32_t G;
uint16_t G16;
static void set_low_byte(uint32_t value, uint32_t *p_d)
{
	*p_d = (*p_d & 0xFFFFFF00u) | (value & 0xFFu);
}
"""


def harness(suites):
    lines = ["static const uint32_t EDGE[] = { 0u, 1u, 2u, 0x7Fu, 0x80u, 0xFFu, 0x100u, 0x7FFFu, 0x8000u, 0xFFFFu, 0x10000u, "
             "0x7FFFFFFFu, 0x80000000u, 0xFFFFFFFFu, 0x12345678u };",
             "int main(void)", "{", "\tunsigned runs = 0;"]
    for variant in ("off", "on", "blind"):
        for driver in ("normal", "same", "global"):
            lines.append(f"\tunsigned {variant}_{driver} = 0;")
    lines += ["\tsrand(12345);", "\tfor (int iteration = 0; iteration < 300; iteration++)", "\t{", "\t\tuint32_t inputs[5];",
              "\t\tfor (int i = 0; i < 5; i++) inputs[i] = iteration < 75 ? EDGE[(iteration + i * 3) % 15] : "
              "(((uint32_t)rand() << 16) ^ (uint32_t)rand() ^ ((uint32_t)rand() << 8));"]
    for number, programs in enumerate(suites):
        scalar = f"uint{programs[0].bits}_t"
        for driver in ("normal", "same", "global"):
            lines.append("\t\t{")
            for variant in ("ref", "off", "on", "blind"):
                lines += [f"\t\t\t{scalar} {variant}_x = ({scalar})inputs[1], {variant}_y = ({scalar})inputs[2];",
                          f"\t\t\tuint32_t {variant}_c = inputs[3] & 1u, {variant}_d = inputs[4];",
                          "\t\t\tG = 0x5A5A5A5Au; G16 = 0x5A5Au;",
                          f"\t\t\tp{number}_drive_{driver}_{variant}_{driver}(({scalar})inputs[0], &{variant}_x, &{variant}_y, &{variant}_c, &{variant}_d);",
                          f"\t\t\tuint32_t {variant}_g = G ^ ((uint32_t)G16 << 3);"]
            for variant in ("off", "on", "blind"):
                lines.append(f"\t\t\tif (ref_x != {variant}_x || ref_y != {variant}_y || ref_c != {variant}_c || ref_d != {variant}_d "
                             f"|| ref_g != {variant}_g) {{ {variant}_{driver}++; "
                             f"if ({variant}_{driver} < 3 && {'1' if variant != 'blind' else '0'}) "
                             f"printf(\"DIFF program {number} {driver} {variant} iteration %d\\n\", iteration); }}")
            lines += ["\t\t\truns++;", "\t\t}"]
    lines.append("\t}")
    lines.append('\tprintf("runs %u\\n", runs);')
    for variant in ("off", "on", "blind"):
        for driver in ("normal", "same", "global"):
            lines.append(f'\tprintf("{variant}_{driver} %u\\n", {variant}_{driver});')
    lines.append("\treturn 0;\n}")
    return "\n".join(lines)


def values(suites, keep):
    out = [PRELUDE]
    for number, programs in enumerate(suites):
        cpu.use(cpu.Z80 if programs[0].bits == 16 else cpu.M68000)
        for driver in ("normal", "same", "global"):
            # (each driver has versions of its own: shared_results reads the callers of the functions, and what one
            # driver hands a function would keep the others from being tried)
            for variant, option in (("ref", False), ("off", False), ("on", True), ("blind", True)):
                rename = lambda name, n=number, v=variant, d=driver: f"p{n}_{name}_{v}_{d}"
                if variant == "ref":
                    texts = [assemble(program, set(), rename) for program in programs]
                else:
                    texts = [text for text, _ in write_suite(programs, emit, option, number, variant, driver).values()]
                out += texts + [drivers(programs, rename, number)[driver]]
    out.append(harness(suites))
    work = Path(tempfile.mkdtemp(prefix="check_copy_back_")) if keep is None else keep
    work.mkdir(parents=True, exist_ok=True)
    (work / "copy_back.c").write_text("\n".join(out), encoding="utf8")
    bat = work / "build.cmd"
    bat.write_text('@echo off\r\ncall "C:\\Program Files (x86)\\Microsoft Visual Studio\\18\\BuildTools\\VC\\Auxiliary\\Build\\vcvars64.bat" >nul 2>nul\r\n'
                   f'cd /d "{work}"\r\ncl /nologo /Od /W0 /TC /std:c11 copy_back.c /Fe:copy_back.exe >build.log 2>&1\r\n', encoding="ascii")
    subprocess.run(["cmd", "/c", str(bat)], capture_output=True, text=True)
    exe = work / "copy_back.exe"
    if not exe.exists():
        print((work / "build.log").read_text(errors="replace")[:3000])
        check(False, "the C did not compile")
        return
    counts = {}
    for row in subprocess.run([str(exe)], capture_output=True, text=True).stdout.splitlines():
        if row.startswith("DIFF"):
            print(row)
        else:
            key, number = row.split()
            counts[key] = int(number)
    print("values (runs where the result differs from the copies'):", counts)
    check(counts.get("runs", 0) > 0, "nothing ran")
    for driver in ("normal", "same", "global"):
        # (the option off is the code as it was: it writes through the pointer of a result that is the address of a global
        # the callee reads too, so "global" is told, not checked; the option on does not)
        if driver != "global":
            check(counts.get(f"off_{driver}", -1) == 0, f"the option off computes something else with the {driver} driver")
        check(counts.get(f"on_{driver}", -1) == 0, f"the option on computes something else with the {driver} driver")
    check(counts.get("blind_same", 0) > 0, "writing through blindly gives the same as the copies when one variable is two "
                                          "results: the check has no teeth")
    check(counts.get("blind_global", 0) > 0, "writing through blindly gives the same as the copies when a global is a "
                                            "result: the check has no teeth")


def main():
    arguments = sys.argv[1:]
    keep = None
    if "--keep" in arguments:
        at = arguments.index("--keep")
        keep = Path(arguments[at + 1])
        del arguments[at:at + 2]
    count = int(arguments[0]) if arguments else 80
    seed = int(arguments[1]) if len(arguments) > 1 else 1
    rng = random.Random(seed)
    suites = []
    for _ in range(count):
        bits = rng.choice([32, 32, 16])
        part = bits == 32 and rng.random() < 0.5
        size = rng.randrange(2, 6)
        suites.append([build_function(rng, index, bits, [f"f{i}" for i in range(index)], part) for index in range(size)])

    # ---- the text: with the option off, as the commit before ----
    differences = removed = total = 0
    for number, programs in enumerate(suites):
        cpu.use(cpu.Z80 if programs[0].bits == 16 else cpu.M68000)
        emit.FLAG_FORWARD = old.FLAG_FORWARD = True
        for program in programs:
            for shared in ({}, {program.name: {"p_y"}}, {program.name: {"p_x", "p_y", "p_carry"}}):
                emit.COPY_BACK_DIRECT = False
                before_writer, after_writer = stand_in(old, program, shared), stand_in(emit, program, shared)
                before = before_writer.forward_results(list(program.body))
                after = after_writer.forward_results(list(program.body))
                check(before == after and before_writer.forwarded == after_writer.forwarded,
                      f"program {number} {program.name}: the option off writes it differently from {BASE}")
                emit.COPY_BACK_DIRECT = True
                writer = stand_in(emit, program, shared)
                direct = writer.forward_results(list(program.body))
                emit.COPY_BACK_DIRECT = False
                total += 1
                if direct != before:
                    differences += 1
                    removed += sum(1 for line in before if COPY_BACK.match(line)) - sum(1 for line in direct if COPY_BACK.match(line))
        texts = [assemble(program, set(), lambda name: f"{name}_a") for program in programs] \
            + list(drivers(programs, lambda name: f"{name}_a", number).values())
        emit.COPY_BACK_DIRECT = False
        check(emit.shared_results(texts) == old.shared_results(texts), f"program {number}: shared_results changed with the option off")
    print(f"text: {total} functions written, {differences} differently with the option on; "
          f"{removed} lines of results written back before a return are gone")
    check(differences > 0, "the option on changes nothing: nothing to check the values of")

    # ---- a version that drops every copy back must differ from the old text ----
    different = 0
    for programs in suites:
        cpu.use(cpu.Z80 if programs[0].bits == 16 else cpu.M68000)
        for program in programs:
            reference = stand_in(old, program, {}).forward_results(list(program.body))
            different += [line for line in program.body if not COPY_BACK.match(line)] != reference
    check(different > 0, "a version that drops every copy back writes the same text as the old one: no teeth")
    print(f"text: a version that drops every copy back differs from the old text in {different} functions")

    values(suites, keep)
    if failures:
        print(f"{len(failures)} checks failed")
        return 1
    print("all checks pass")
    return 0


if __name__ == "__main__":
    sys.exit(main())
