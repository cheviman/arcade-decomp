"""Tries z80/indexes.py (the profile's SOUND_INDEXED_JUMPS) and decompiler/emit.py's WORD_TABLES on made-up blocks: no
ROM, no game, no analysis.

    python -B check_indexed_jumps.py [programs] [seed]       (--broken: the checks must fail on wrong versions)

The blocks are the shapes of the sound program's four jumps through a table of code addresses (ld hl,TABLE; ld c,(index
* 2); add hl,bc; ld e,(hl); inc hl; ld d,(hl); ex de,hl; jp (hl)), written as the lifter and the passes before this one
leave them, with random bytes around them and a made-up table in a made-up program ROM:
 - the jump goes where it went: for every value the index can have (the bytes the code takes, up to the table's last
   entry), the address the jump reads is the same as before, and so is every register that is live when the block is
   left (the register the code jumps through too, when it is, and then it stays set as it was);
 - the switch the writer makes of it (emit.word_switch_index) has, for each case address, the numbers of the entries that
   hold it, and the index the temporary holds is one of them;
 - what is dead after the jump goes, and what is read after it, or is live, stays;
 - a jump through a table it does not know, or an offset it cannot halve (then it is the offset shifted right by one),
   is as correct.
Exit 1 when a check fails. --broken runs the same checks on versions of z80/indexes.py with a mistake each (the index
the offset itself, a shift the wrong way, the temporary set after the register it reads is changed, a statement that is
read taken out): every one must fail one."""
import collections
import random
import sys
import types
from pathlib import Path

CORE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(CORE))
from decompiler import emit  # noqa: E402
from decompiler.function import Block, Function  # noqa: E402
from v60 import ir  # noqa: E402
from z80 import indexes  # noqa: E402

BC, DE, HL, A, B, C = 0, 1, 2, 6, 11, 12
TABLE = 0x2417
COUNT = 300
failures = []


def check(ok, what):
    if not ok:
        failures.append(what)
        print("FAIL:", what)


def reg(index, bits=None):
    return ir.Reg(index, bits or (16 if index <= 5 else 8))


def c8(value):
    return ir.const(value, 8)


def c16(value):
    return ir.const(value, 16)


def op(name, *args, bits=8):
    return ir.op(name, tuple(args), bits)


def rol1(x):
    return op("or", op("shl", x, c8(1)), op("shr", x, c8(7)))


class Flow:
    """What writes_register and read_after ask a data flow summary: nothing here calls or does effects."""

    def statement_writes(self, statement):
        return []


# ---- a small evaluator of the IR the blocks use ----

MASK = {8: 0xFF, 16: 0xFFFF, 32: 0xFFFFFFFF}


def value_of(node, regs, temps, rom):
    if isinstance(node, ir.Const):
        return node.value & MASK[node.bits]
    if isinstance(node, ir.Reg):
        return regs[node.index] & MASK[node.bits]
    if isinstance(node, ir.Temp):
        return temps[node.name] & MASK[node.bits]
    if isinstance(node, ir.Load):
        address = value_of(node.address, regs, temps, rom) & 0xFFFF
        if node.bits == 8:
            return rom.get(address, 0)
        return rom.get(address, 0) | (rom.get(address + 1, 0) << 8)
    args = [value_of(arg, regs, temps, rom) for arg in node.args]
    name = node.name
    if name in ("zext", "fits", "trunc"):
        result = args[0]
    elif name == "add":
        result = args[0] + args[1]
    elif name == "sub":
        result = args[0] - args[1]
    elif name == "mul":
        result = args[0] * args[1]
    elif name == "shl":
        result = args[0] << args[1]
    elif name == "shr":
        result = args[0] >> args[1]
    elif name == "or":
        result = args[0] | args[1]
    elif name == "and":
        result = args[0] & args[1]
    else:
        raise ValueError(name)
    return result & MASK[node.bits]


def run(statements, switch, regs, rom):
    """The registers after the block's statements, the temporaries, and the address the switch jumps to."""
    regs, temps = collections.defaultdict(int, regs), {}
    for statement in statements:
        if isinstance(statement, ir.SetReg):
            regs[statement.index] = value_of(statement.value, regs, temps, rom)
        elif isinstance(statement, ir.SetTemp):
            temps[statement.temp.name] = value_of(statement.value, regs, temps, rom)
        else:
            raise ValueError(statement)
    return regs, temps, value_of(switch.address, regs, temps, rom)


def table_rom(random_):
    """A made-up program ROM: a table of code addresses at TABLE, some of them the same code, some unused (0)."""
    rom = {}
    handlers = [0x1000 + 0x40 * number for number in range(30)]
    entries = []
    for number in range(COUNT):
        entries.append(0 if random_.random() < 0.05 else random_.choice(handlers))
    for number, entry in enumerate(entries):
        rom[TABLE + 2 * number] = entry & 0xFF
        rom[TABLE + 2 * number + 1] = entry >> 8
    for address in list(range(0, 0x140)) + list(range(0x4000, 0x4100)):
        rom[address] = random_.randrange(256)
    return rom, entries


# ---- the blocks ----

def shapes():
    """(name, statements, end address, the values of the registers the block takes, which indexes are valid)"""
    out = []
    # run_fm_channel: c = (a - 0xD0) << 1; b = 0; hl = TABLE + c; hl = (hl); a = (de); jp (hl)
    out.append(("shl", [ir.SetReg(C, op("shl", op("sub", reg(A), c8(0xD0)), c8(1))), ir.SetReg(B, c8(0)),
                        ir.SetReg(HL, op("add", c16(TABLE), op("zext", reg(C), bits=16), bits=16)),
                        ir.SetReg(HL, ir.Load(reg(HL), 16)), ir.SetReg(A, ir.Load(reg(DE), 8))],
                reg(HL), {A: range(0xD0, 0x100)}))
    # fm_effect_run: a -= 0xD0; c = rol(a); b = 0; hl = TABLE + c; hl = (hl); jp (hl)
    out.append(("rol", [ir.SetReg(A, op("sub", reg(A), c8(0xD0))), ir.SetReg(C, rol1(reg(A))), ir.SetReg(B, c8(0)),
                        ir.SetReg(HL, op("add", c16(TABLE), op("zext", reg(C), bits=16), bits=16)),
                        ir.SetReg(HL, ir.Load(reg(HL), 16))],
                reg(HL), {A: range(0xD0, 0x100)}))
    # pcm: the read is the block's end, and a is read after it is set
    out.append(("end", [ir.SetReg(C, op("shl", op("sub", reg(A), c8(0xD0)), c8(1))), ir.SetReg(B, c8(0)),
                        ir.SetReg(HL, op("add", c16(TABLE), op("zext", reg(C), bits=16), bits=16)),
                        ir.SetReg(A, ir.Load(reg(DE), 8))],
                ir.Load(reg(HL), 16), {A: range(0xD0, 0x100)}))
    # sound_command: the offset is a word, the high byte of which is a register, its low byte a doubled nibble
    out.append(("word", [ir.SetReg(A, op("and", ir.Load(reg(DE), 8), c8(15))), ir.SetReg(B, op("fits", op("shr", reg(DE), c8(8), bits=16))),
                         ir.SetReg(HL, op("add", c16(TABLE), op("or", op("shl", op("zext", reg(B), bits=16), c8(8), bits=16),
                                                              op("zext", rol1(reg(A)), bits=16), bits=16), bits=16)),
                         ir.SetReg(A, op("and", ir.Load(reg(DE), 8), c8(0xF0)))],
                 ir.Load(reg(HL), 16), {DE: list(range(0, 16)) + list(range(0x100, 0x110))}))
    # x + x
    out.append(("double", [ir.SetReg(C, op("add", reg(A), reg(A))),
                           ir.SetReg(HL, op("add", c16(TABLE), op("zext", reg(C), bits=16), bits=16)),
                           ir.SetReg(HL, ir.Load(reg(HL), 16))],
                reg(HL), {A: range(0, 0x20)}))
    # an offset the code works out and the check cannot halve by its shape: shifted right by one
    out.append(("other", [ir.SetReg(C, op("and", ir.Load(reg(DE), 8), c8(0x3E))),
                          ir.SetReg(HL, op("add", c16(TABLE), op("zext", reg(C), bits=16), bits=16)),
                          ir.SetReg(HL, ir.Load(reg(HL), 16))],
                reg(HL), {DE: range(0x4000, 0x4040)}))
    return out


def count_entries(rom_entries):
    return [number for number, entry in enumerate(rom_entries) if entry]


def one(name, statements, end, domain, random_, tables, live_out, after_reads, module):
    rom, entries = table_rom(random_)
    keys = sorted({entry for entry in entries if entry})
    # a distractor: a later statement that reads a register, and a store the check does not look at
    original = [statement for statement in statements] + after_reads
    block_original = Block(1, list(original), ir.Switch(end, {key: key for key in keys}))
    copy = [ir.SetReg(s.index, s.value) if isinstance(s, ir.SetReg) else s for s in original]
    switch = ir.Switch(end, {key: key for key in keys})
    for statement, made in zip(original, copy):
        if hasattr(statement, "origin"):
            made.origin = statement.origin
    changed = module.table_jump_index(copy, switch, Flow(), tables, live_out)
    return rom, entries, keys, block_original, copy, switch, changed


def inputs(domain, random_):
    names = {A: 0, B: 0, C: 0, DE: 0x4000, HL: 0}
    cases = [{}]
    for register, values in domain.items():
        cases = [{**case, register: value} for case in cases for value in values]
    for case in cases:
        yield {**names, **case}


def check_module(module, programs, seed, label=""):
    random_ = random.Random(seed)
    emit.WORD_TABLES = {TABLE: (0, COUNT)}
    converted = 0
    for program in range(programs):
        for name, statements, end, domain in shapes():
            # (the statements are the shape's own: made new each time, as the writer's are)
            shape = [s for s in shapes() if s[0] == name][0]
            statements, end, domain = shape[1], shape[2], shape[3]
            live_out = set(random_.sample([("r", HL, "x"), ("r", C, "x"), ("r", B, "x"), ("r", A, "x")], random_.randrange(0, 3)))
            reads_after = []
            kind = random_.choice((None, None, "c", "hl"))
            if kind == "c":
                reads_after = [ir.SetReg(BC, op("add", reg(BC), op("zext", reg(C), bits=16), bits=16))]   # reads c
            elif kind == "hl":
                reads_after = [ir.SetReg(DE, op("add", reg(HL), c16(1), bits=16))]    # reads hl
            tables = {TABLE: (0, COUNT)}
            rom, entries, keys, original, copy, switch, changed = one(name, statements, end, domain, random_, tables,
                                                                      live_out, reads_after, module)
            check(changed, f"{label}{name}: the jump through the table was not changed")
            if not changed:
                continue
            converted += 1
            regs_live = {entry[1] for entry in live_out}
            for given in inputs(domain, random_):
                memory = rom
                before = run(original.statements, original.end, given, memory)
                after = run(copy, switch, given, memory)
                check(before[2] == after[2], f"{label}{name} {given}: jumps to {after[2]:04X}, was {before[2]:04X}")
                for register in regs_live | ({C, BC} if kind == "c" else {HL, DE} if kind == "hl" else set()):
                    check(before[0][register] == after[0][register],
                          f"{label}{name} {given}: r{register} is {after[0][register]:04X}, was {before[0][register]:04X}")
            # the writer's switch: every entry that holds a case address is one of its numbers, the temporary's value one of them
            emit.WORD_READER = lambda address, rom=rom: rom.get(address, 0) | (rom.get(address + 1, 0) << 8)
            found = emit.word_switch_index(switch.address, keys)
            check(found is not None, f"{label}{name}: no switch on the index")
            if found is None:
                continue
            index, numbers = found
            for key in keys:
                check(numbers[key] == [number for number, entry in enumerate(entries) if entry == key],
                      f"{label}{name}: the entries of {key:04X} are {numbers[key]}")
            for given in inputs(domain, random_):
                regs, temps, target = run(copy, switch, given, rom)
                value = value_of(index, regs, temps, rom)
                check(value < COUNT and entries[value] == target,
                      f"{label}{name} {given}: the index {value} holds {entries[value] if value < COUNT else None:04X}, the jump goes to {target:04X}")
    return converted


def check_unknown():
    """A jump through a table that is not one of the jumps (nothing changes), through a register set elsewhere (nothing
    changes), with the table read by anything else."""
    tables = {0x1234: (0, 4)}
    statements = [ir.SetReg(C, op("shl", reg(A), c8(1))),
                  ir.SetReg(HL, op("add", c16(TABLE), op("zext", reg(C), bits=16), bits=16)),
                  ir.SetReg(HL, ir.Load(reg(HL), 16))]
    switch = ir.Switch(reg(HL), {0x1000: 0x1000})
    check(not indexes.table_jump_index(statements, switch, Flow(), tables, set()), "a table that is not one of the jumps changed")
    check(len(statements) == 3 and switch.address == reg(HL), "a jump left as it was was touched")
    statements = [ir.SetReg(HL, ir.Load(reg(HL), 16))]
    switch = ir.Switch(reg(HL), {0x1000: 0x1000})
    check(not indexes.table_jump_index(statements, switch, Flow(), {TABLE: (0, 4)}, set()), "a jump through a register set elsewhere changed")


def broken_versions():
    """Versions of the module with a mistake each: {label: module}."""
    import importlib.util
    source = (CORE / "z80" / "indexes.py").read_text(encoding="utf-8")
    mistakes = {
        "the index is the offset": ("    index_value = half(offset, statements, place, flow)\n    if index_value is None:\n",
                                    "    index_value = offset\n    if index_value is None:\n"),
        "a rotate is a shift": ("return shifted.args[0]\n        # a word",
                                "return ir.op(\"shl\", (shifted.args[0], ir.const(1, 8)), bits)\n        # a word"),
        "the high byte at 8": ("ir.const(7, high.args[1].bits)", "ir.const(8, high.args[1].bits)"),
        "the register read after is dead": ("if read_after(statements, last + 1, flow, register) or any(", "if any("),
        "doubling is the sum": ("if name == \"add\" and args[0] == args[1]:\n        return args[0]",
                                "if name == \"add\" and args[0] == args[1]:\n        return value"),
        "what is read goes": ("if read_after(statements, before + 1, flow, register) or", "if"),
        "the temporary after the register": ("    statements.insert(place, setting)\n",
                                             "    statements.insert(len(statements), setting)\n"),
    }
    out = {}
    for label, (old, new) in mistakes.items():
        text = source
        if old not in text:
            raise SystemExit(f"--broken: the mistake '{label}' does not apply")
        text = text.replace(old, new, 1)
        module = types.ModuleType("z80.indexes_broken")
        module.__package__ = "z80"
        exec(compile(text, "indexes_broken.py", "exec"), module.__dict__)
        out[label] = module
    return out


def main():
    arguments = [argument for argument in sys.argv[1:] if not argument.startswith("--")]
    programs = int(arguments[0]) if arguments else 6
    seed = int(arguments[1]) if len(arguments) > 1 else 1
    if "--broken" in sys.argv:
        survived = []
        for label, module in broken_versions().items():
            before = len(failures)
            try:
                check_module(module, programs, seed, f"[{label}] ")
            except Exception as problem:    # (a version that stops is a version that fails)
                failures.append(f"[{label}] stops: {problem!r}")
            if len(failures) == before:
                survived.append(label)
        print(f"{len(failures)} failures in {len(broken_versions())} broken versions")
        if survived:
            print("SURVIVED (the check does not catch them):", ", ".join(survived))
            return 1
        return 0
    converted = check_module(indexes, programs, seed)
    check_unknown()
    print(f"{converted} blocks changed, {len(failures)} failures")
    return 1 if failures or not converted else 0


if __name__ == "__main__":
    sys.exit(main())
