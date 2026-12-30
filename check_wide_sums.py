# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        check_wide_sums.py
Description: runs the blocks decompiler/wide_sums.py changes, before and after, from random states
Version:     0.1.0
Created:     29-12-2026
Modified:    29-12-2026
Author:      Sebastian Toyos

Usage: python tools/check_wide_sums.py [--runs N] [--part N/M]   (the game's shim; 200 runs a block by default;
       --part: the Nth of M parts of the functions, to run them at the same time)

Every block whose sums become one runs both ways on the same registers, flags and memory, all random: the registers,
the flags, the memory written and the way the block ends have to be the same. The
blocks that always run just before it run first, as what the pass knows can come from them. The stack pointer and the parameters the
names say point at an object start where those are, as the pass takes for granted.
"""
import copy
import random
import sys
from pathlib import Path

CORE = Path(__file__).resolve().parent
sys.path[:0] = [str(CORE)]
import disassemble  # noqa: E402
import game_profile  # noqa: E402
from decompiler import stack  # noqa: E402
from decompiler import wide_sums  # noqa: E402
from konami_cpu import analysis, decompile, function as functions  # noqa: E402
from v60 import ir  # noqa: E402

MASKS = ir.MASKS


def signed(value, bits):
    return value - (1 << bits) if value >> (bits - 1) & 1 else value


def daa(a, h, c):
    """The CPU's DAA: (the byte, its carry), as runtime/src/konami_ops.c"""
    fix, top, below = 0, a & 0xF0, a & 0x0F
    if below > 9 or h:
        fix |= 6
    if top > 0x80 and below > 9 or top > 0x90 or c:
        fix |= 0x60
    total = fix + a
    return total & 0xFF, c | (total >> 8 & 1)


class Machine:
    def __init__(self, seed, registers, flags):
        self.seed, self.registers, self.flags = seed, dict(registers), dict(flags)
        self.memory, self.temps, self.log, self.slots = {}, {}, [], {}

    def found(self, address):
        """What the memory holds before the block writes it: a byte that looks random"""
        mixed = (self.seed * 0x9E3779B1 ^ address * 0x85EBCA77) & 0xFFFFFFFF
        mixed = (mixed ^ mixed >> 15) * 0xC2B2AE3D & 0xFFFFFFFF
        return (mixed ^ mixed >> 13) >> 8 & 0xFF

    def byte(self, address):
        address &= 0xFFFF
        if address not in self.memory:
            return self.found(address)
        return self.memory[address]

    def value(self, node):
        if isinstance(node, ir.Const):
            return node.value
        if isinstance(node, ir.Reg):
            return self.registers[node.index]
        if isinstance(node, ir.Flag):
            return self.flags[node.name]
        if isinstance(node, ir.Temp):
            return self.temps[node.name]
        if isinstance(node, ir.Stack):
            value = 0
            for offset in range(node.offset, node.offset + node.bits // 8):
                value = value << 8 | self.slots.setdefault(offset, self.found(0x5F00 + offset))
            return value
        if isinstance(node, ir.Load):
            address, found = self.value(node.address), 0
            for offset in range(node.bits // 8):
                found = found << 8 | self.byte(address + offset)
            return found
        name, args = node.name, [self.value(arg) for arg in node.args]
        width, mask = node.args[0].bits, MASKS[node.bits]
        if name in ("add", "sub", "mul", "and", "or", "xor"):
            a, b = args
            return {"add": a + b, "sub": a - b, "mul": a * b, "and": a & b, "or": a | b, "xor": a ^ b}[name] & mask
        if name in ("not", "neg"):
            return (~args[0] if name == "not" else -args[0]) & mask
        if name in ("shl", "shr", "sar"):
            count = args[1] & 31
            return (args[0] << count if name == "shl" else args[0] >> count if name == "shr"
                    else signed(args[0], width) >> count) & mask
        if name in ("eq", "ne", "ult", "ule", "lt", "le"):
            a, b = args if name[0] in "enu" else [signed(arg, width) for arg in args]
            return int({"eq": a == b, "ne": a != b, "ult": a < b, "ule": a <= b, "lt": a < b, "le": a <= b}[name])
        if name in ("zext", "trunc"):
            return args[0] & mask
        if name == "sext":
            return signed(args[0], args[1]) & mask
        if name == "select":
            return args[1] if args[0] else args[2]
        if name in ("carry_add", "carry_sub"):
            a, b, c = args
            return int(a + b + c > MASKS[width]) if name == "carry_add" else int(a < b + c)
        if name in ("overflow_add", "overflow_sub"):
            a, b, c = signed(args[0], width), signed(args[1], width), args[2]
            total = a + b + c if name == "overflow_add" else a - b - c
            return int(total != signed(total & MASKS[width], width))
        if name in ("helper:daa", "helper:daa_cy"):
            return daa(*args)[name == "helper:daa_cy"]
        if name in ("helper:bcd_add8", "helper:bcd_add8_carry"):
            a, b, c = args
            total = a + b + c
            return daa(total & 0xFF, (a ^ b ^ total) >> 4 & 1, total >> 8 & 1)[name == "helper:bcd_add8_carry"]
        if name == "helper:bcd_add16":
            a, b = args
            one, carry = self.bcd(a & 0xFF, b & 0xFF, 0)
            return self.bcd(a >> 8, b >> 8, carry)[0] << 8 | one
        return hash((name, node.bits) + tuple(args)) & mask    # (any other helper: the same for the same values)

    @staticmethod
    def bcd(a, b, c):
        total = a + b + c
        return daa(total & 0xFF, (a ^ b ^ total) >> 4 & 1, total >> 8 & 1)

    def run(self, block):
        for statement in block.statements:
            if isinstance(statement, ir.SetTemp):
                self.temps[statement.temp.name] = self.value(statement.value)
            elif isinstance(statement, ir.SetReg):
                self.registers[statement.index] = self.value(statement.value)
            elif isinstance(statement, ir.SetFlag):
                self.flags[statement.name] = self.value(statement.value)
            elif isinstance(statement, ir.Store):
                address, value = self.value(statement.address), self.value(statement.value)
                for offset in range(statement.bits // 8):
                    self.memory[address + offset & 0xFFFF] = value >> (statement.bits - 8 - 8 * offset) & 0xFF
            elif isinstance(statement, ir.SetStack):
                value = self.value(statement.value)
                for offset in range(statement.bits // 8):
                    self.slots[statement.offset + offset] = value >> (statement.bits - 8 - 8 * offset) & 0xFF
            else:    # (a call: what it was given, and new values for everything)
                self.log.append((str(statement), dict(self.registers), dict(self.flags), self.seen()))
                self.seed += 1
                maker = random.Random(self.seed)
                self.registers = {index: maker.getrandbits(16) if index != functions.lift.S else value
                                  for index, value in self.registers.items()}
        self.log.append([self.value(node) for node in ir.statement_expressions(block.end)])

    def seen(self):
        """The memory written that is not what was there"""
        return {address: value for address, value in self.memory.items() if value != self.found(address)}


def way_to(blocks, entry, label):
    """The blocks that always run before 'label', one after the other, and it: what the pass knows comes from them"""
    before = {}
    for other, block in blocks.items():
        for following in block.successors():
            before.setdefault(following, set()).add(other)
    way = [label]
    while way[0] != entry and len(before.get(way[0], ())) == 1:
        previous = next(iter(before[way[0]]))
        if previous in way:
            break
        way.insert(0, previous)
    return way


def main():
    arguments = sys.argv[1:]
    runs = int(arguments[arguments.index("--runs") + 1]) if "--runs" in arguments else 200
    decompile.configure()    # (as the generator: what reading a place does, among others)
    symbols = analysis.load_symbols(decompile.SYMBOLS)
    program = functions.Program(analysis.rom.build_program(analysis.rom.load_set(game_profile.ROOT / "rom")), symbols)
    builder = functions.Builder(program)
    rom = analysis.rom.build_program(analysis.rom.load_set(game_profile.ROOT / "rom"))
    folds = decompile.sum_folds(disassemble.load_names(decompile.SYMBOLS, decompile.REGISTERS), rom)
    checked, sums, problems, kept = 0, set(), [], {}
    part, parts = map(int, arguments[arguments.index("--part") + 1].split("/")) if "--part" in arguments else (1, 1)
    for entry in sorted(program.entries)[part - 1::parts]:
        try:
            function = builder.build(entry)
            stack.analyse(function)
        except (functions.Unsupported, stack.StackError):
            continue
        before = copy.deepcopy({label: block for label, block in function.blocks.items()})
        done, left = folds(function, program.names[entry])
        kept.update(left)
        if not done or set(done) <= sums:
            continue
        sums |= set(done)
        first, count = game_profile.STRUCT_ARRAYS["object"]
        for label, block in function.blocks.items():
            if [str(one) for one in block.statements] == [str(one) for one in before[label].statements]:
                continue
            checked += 1
            way = way_to(before, entry, label)
            for run in range(runs):
                maker = random.Random(entry * 1000 + run)
                objects = [first + 0x60 * number for number in range(count)]
                registers = {index: maker.getrandbits(16) for index in range(64)}
                for index in (functions.lift.X, functions.lift.Y, functions.lift.U):
                    registers[index] = maker.choice(objects)
                registers[functions.lift.S] = 0x5F00
                flags = {name: maker.getrandbits(1) for name in functions.lift.FLAGS}
                one, other = Machine(run + 1, registers, flags), Machine(run + 1, registers, flags)
                for step in way:
                    one.run(before[step])
                    other.run(function.blocks[step])
                if (one.registers, one.flags, one.log, one.seen()) != (other.registers, other.flags, other.log,
                                                                       other.seen()):
                    problems.append(f"{program.names[entry]} {label:06X}: run {run} differs")
                    break
    print(f"{len(sums)} sums, {checked} blocks, {runs} runs each: {len(problems)} problems")
    for problem in problems:
        print("  " + problem)
    for origin, why in sorted(kept.items()):
        print(f"  left as it was: {origin:06X}: {why}")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
