# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        translate.py
Description: translates a Z80 program into C an instruction at a time, each with the cycles it takes
Version:     0.1.0
Created:     23-12-2026
Modified:    23-12-2026
Author:      Sebastian Toyos

translate(program, name) gives the C of the whole program (z80/analysis.py's) as one function that goes on from the
address in z80.pc: a switch with a case for every instruction, since a Z80's program goes back to whatever it left in
its stack. An instruction starts with Z80_AT(address, cycles), where the function returns to its board if it is due
(an interrupt, a timer, the end of the time it was given). It reads and writes with the cycle, counted from its start,
at which MAME's core does each access, so the board's chips get them on time; what it does to the flags, bits 3 and 5
included, is MAME's too. The runtime gives z80/cpu.h: the registers, the arithmetic and the accesses.

Two things are not MAME's: bits 3 and 5 of the flags after BIT n,(HL), which come from a register the programs cannot
see, are left clear; and SCF and CCF must follow an instruction that changes the flags, or the translation stops.
"""
from . import disassembler as dis
from . import timing

PAIRS = ("bc", "de", "hl", "sp", "ix", "iy", "af")
CONDITIONS = {"nz": "!(z80.f & Z80_Z)", "z": "(z80.f & Z80_Z)", "nc": "!(z80.f & Z80_C)", "c": "(z80.f & Z80_C)",
              "po": "!(z80.f & Z80_P)", "pe": "(z80.f & Z80_P)", "p": "!(z80.f & Z80_S)", "m": "(z80.f & Z80_S)"}
ARITHMETIC = ("add", "adc", "sub", "sbc", "and", "xor", "or", "cp")
SHIFTS = ("rlc", "rrc", "rl", "rr", "sla", "sra", "sll", "srl")
KEEP_FLAGS = ("ld", "push", "ex", "exx", "nop", "di", "ei", "im", "jp", "jr", "djnz", "call", "ret", "retn", "reti",
              "rst", "set", "res", "out", "halt")
FETCH, READ, PORT = 4, 3, 4     # cycles


class Untranslated(Exception):
    pass


def halves(register):
    """An index register's half as C: its register and the shift"""
    return register[:2], 8 if register[2] == "h" else 0


def get(register):
    if register in PAIRS:
        return f"z80.{register}" if register in ("sp", "ix", "iy") else f"Z80_{register.upper()}"
    if register in timing.INDEX_BYTES:
        pair, shift = halves(register)
        return f"(uint8_t)(z80.{pair} >> {shift})"
    return f"z80.{register}"


def put(register, value):
    if register in ("sp", "ix", "iy"):
        return f"z80.{register} = (uint16_t)({value});"
    if register in PAIRS:
        return f"z80_set_{register}({value});"
    if register in timing.INDEX_BYTES:
        pair, shift = halves(register)
        return f"z80.{pair} = (uint16_t)((z80.{pair} & 0x{0xFF00 >> shift:04X}u) | (uint32_t)({value}) << {shift});"
    return f"z80.{register} = (uint8_t)({value});"


def place(operand):
    """The address of a memory operand"""
    if operand.mode == "direct":
        return f"0x{operand.value:04X}u"
    if operand.mode == "indexed":
        return f"(uint16_t)(z80.{operand.reg} {'-' if operand.disp < 0 else '+'} {abs(operand.disp)})"
    return get(operand.reg)


def prefixes(instruction, mem):
    """The cycles of an instruction's opcodes: the prefixes' and its own"""
    first = mem.r8(instruction.address)
    return FETCH * (2 if first in timing.PREFIXES else 1)


def when(instruction, operand, mem):
    """The cycle at which an instruction with one memory operand reaches it (the first of the two of a 16-bit one)"""
    start = prefixes(instruction, mem)
    if operand.mode == "indexed":
        return 2 * FETCH + READ + 5         # the displacement and the address; the opcode after CB or the constant go
    if operand.mode == "direct":            # with them
        return start + 2 * READ
    if instruction.mnemonic == "ld" and instruction.operands[1].mode == "immediate":
        return start + READ
    return start


class Translation:
    def __init__(self, program):
        self.program = program
        self.mem = program.mem
        self.instructions = program.analysis.instructions
        self.targets = {instruction.target for instruction in self.instructions.values() if instruction.target is not None}
        self.targets.update(target for targets in program.analysis.jump_tables.values() for target in targets)
        self.used = set()                   # the labels some goto goes to

    def go(self, address):
        if address not in self.instructions:
            raise Untranslated(f"goes to {address:04X}, which is no code")
        self.used.add(address)
        return f"goto at_{address:04X};"

    def lines(self, instruction):
        """The C of an instruction, after its Z80_AT"""
        m, ops, mem = instruction.mnemonic, instruction.operands, self.mem
        after = (instruction.address + instruction.length) & 0xFFFF
        start = prefixes(instruction, mem)
        taken, not_taken = timing.cycles(instruction)

        if m == "nop":
            return []
        if m == "ld":
            return self.load(instruction, start)
        if m in ("add", "adc", "sbc") and len(ops) == 2 and timing.is_pair(ops[0]):
            value = f"z80_{m}16({get(ops[0].reg)}, {get(ops[1].reg)})"
            return [put(ops[0].reg, value)]
        if m in ARITHMETIC:
            return [f"z80_{m}({self.value(instruction, ops[-1])});"]
        if m in ("inc", "dec"):
            if timing.is_pair(ops[0]):
                return [put(ops[0].reg, f"{get(ops[0].reg)} {'+' if m == 'inc' else '-'} 1")]
            return self.change(instruction, ops[0], f"z80_{m}(%s)")
        if m in SHIFTS:
            return self.change(instruction, ops[-1], f"z80_{m}(%s)")
        if m == "set":
            return self.change(instruction, ops[1], f"%s | 0x{1 << ops[0].value:02X}u")
        if m == "res":
            return self.change(instruction, ops[1], f"%s & 0x{0xFF & ~(1 << ops[0].value):02X}u")
        if m == "bit":
            other = {"reg": self.value(instruction, ops[1]) if ops[1].mode == "reg" else "",
                     "indexed": f"{place(ops[1])} >> 8"}.get(ops[1].mode, "0")
            return [f"z80_bit({self.value(instruction, ops[1])} & 0x{1 << ops[0].value:02X}u, (uint8_t)({other}));"]
        if m in ("rlca", "rrca", "rla", "rra", "daa", "cpl", "neg", "exx"):
            return [f"z80_{m}();"]
        if m in ("scf", "ccf"):
            before = [each for each in self.instructions.values()
                      if each.address + each.length == instruction.address and each.flow == dis.FLOW_NORMAL]
            if instruction.address in self.targets or len(before) != 1 or before[0].mnemonic in KEEP_FLAGS:
                raise Untranslated("needs the flags the instruction before it leaves")
            return [f"z80_{m}();"]
        if m == "ex":
            if ops[0].mode == "reg_indirect":
                return [put(ops[1].reg, f"z80_exchange({get(ops[1].reg)}, {start})")]
            return ["z80_exchange_af();" if ops[0].reg == "af" else "z80_exchange_de_hl();"]
        if m == "push":
            return [f"z80_push({get(ops[0].reg)}, {start + 1});"]
        if m == "pop":
            return [put(ops[0].reg, f"z80_pop({start})")]
        if m in ("ldi", "ldd", "ldir", "lddr"):
            step = 1 if m[2] == "i" else -1
            result = [f"z80_move({step}, {start});"]
            if m.endswith("r"):
                self.used.add(instruction.address)
                result += ["if (Z80_BC)", "{", "\tz80.time += 5;", f"\tz80_move_again(0x{instruction.address >> 8:02X}u);",
                           f"\tgoto at_{instruction.address:04X};", "}"]
            return result
        if m == "in" and ops[1].mode == "port":
            return [f"z80.a = z80_in((uint16_t)(z80.a << 8 | 0x{ops[1].value:02X}u), {start + READ});"]
        if m == "out" and ops[0].mode == "port":
            return [f"z80_out((uint16_t)(z80.a << 8 | 0x{ops[0].value:02X}u), z80.a, {start + READ});"]
        if m == "di":
            return ["z80.iff1 = z80.iff2 = false;"]
        if m == "ei":
            return ["z80_ei();"]
        if m == "im":
            if ops[0].value != 1:
                raise Untranslated("an interrupt mode other than 1")
            return []
        if m == "djnz":
            return ["if (--z80.b)", "{", f"\tz80.time += {taken - not_taken};", f"\t{self.go(instruction.target)}", "}"]
        if m in ("jp", "jr"):
            if instruction.target is None:
                return [f"z80.pc = {get(ops[0].reg)};", "continue;"]
            if not instruction.condition:
                return [self.go(instruction.target)]
            jump = ([f"\tz80.time += {taken - not_taken};"] if taken != not_taken else []) + [f"\t{self.go(instruction.target)}"]
            return [f"if ({CONDITIONS[instruction.condition]})", *(["{", *jump, "}"] if len(jump) > 1 else jump)]
        if m in ("call", "rst"):
            at = start + 2 * READ + 1 if m == "call" else start + 1
            call = [f"z80_push(0x{after:04X}u, {at});", self.go(instruction.target)]
            if not instruction.condition:
                return call
            return [f"if ({CONDITIONS[instruction.condition]})", "{", f"\tz80.time += {taken - not_taken};",
                    *("\t" + line for line in call), "}"]
        if m in ("ret", "retn", "reti"):
            back = [f"z80.pc = z80_pop({start + (1 if instruction.condition else 0)});", "continue;"]
            if m != "ret":
                return ["z80_restore_interrupts();", *back]
            if not instruction.condition:
                return back
            return [f"if ({CONDITIONS[instruction.condition]})", "{", f"\tz80.time += {taken - not_taken};",
                    *("\t" + line for line in back), "}"]
        raise Untranslated("no translation for it")

    def value(self, instruction, operand):
        if operand.mode == "reg":
            return get(operand.reg)
        if operand.mode == "immediate":
            return f"0x{operand.value:02X}u"
        return f"z80_read({place(operand)}, {when(instruction, operand, self.mem)})"

    def change(self, instruction, operand, expression):
        """A read, a change and a write of the same place"""
        if operand.mode == "reg":
            return [put(operand.reg, expression % get(operand.reg))]
        at = when(instruction, operand, self.mem)
        result = [f"const uint16_t place = {place(operand)};",
                  f"const uint8_t value = (uint8_t)({expression % f'z80_read(place, {at})'});", "",
                  f"z80_write(place, value, {at + READ + 1});"]
        if instruction.copy_to:
            result.append(put(instruction.copy_to, "value"))
        return ["{", *("\t" + line if line else "" for line in result), "}"]

    def load(self, instruction, start):
        destination, source = instruction.operands
        if timing.is_pair(destination) or timing.is_pair(source):
            if source.mode == "immediate":
                return [put(destination.reg, f"0x{source.value:04X}u")]
            if source.mode == "reg" and destination.mode == "reg":
                return [put(destination.reg, get(source.reg))]
            if destination.mode == "reg":
                return [put(destination.reg, f"z80_read16({place(source)}, {start + 2 * READ})")]
            return [f"z80_write16({place(destination)}, {get(source.reg)}, {start + 2 * READ});"]
        if "i" in (destination.reg, source.reg) or "r" in (destination.reg, source.reg):
            raise Untranslated("the refresh and interrupt registers are not kept")
        if destination.mode == "reg":
            if destination.reg == source.reg:
                return []
            return [put(destination.reg, self.value(instruction, source))]
        return [f"z80_write({place(destination)}, {self.value(instruction, source)}, "
                f"{when(instruction, destination, self.mem)});"]


def translate(program, name):
    """(the C function 'name', the instructions with no translation as text)"""
    translation = Translation(program)
    texts, problems = {}, []
    for address, instruction in sorted(program.analysis.instructions.items()):
        try:
            texts[address] = translation.lines(instruction)
        except Untranslated as problem:
            problems.append(f"{address:04X} {instruction.text}: {problem}")
            texts[address] = [f"z80_no_code(0x{address:04X}u);", "return;"]
    result = [f"void {name}(void)", "{", "\tfor (;;)", "\t{", "\t\tswitch (z80.pc)", "\t\t{"]
    expected = None
    for address, lines in texts.items():
        instruction = program.analysis.instructions[address]
        if expected not in (None, address):
            result += [f"\t\t\tz80.pc = 0x{expected:04X}u;", "\t\t\tcontinue;"]
        if address in program.names:
            result += ["", f"\t\t/* ---- {program.names[address]} ---- */"]
        result.append(f"\t\tcase 0x{address:04X}: /* {instruction.text.replace('  ', ' ')} */")
        if address in translation.used:
            result.append(f"\t\tat_{address:04X}:")
        waits = "_INPUT" if instruction.mnemonic == "in" else ""
        result.append(f"\t\t\tZ80_AT{waits}(0x{address:04X}u, {timing.cycles(instruction)[1]});")
        result += ["\t\t\t" + line if line else "" for line in lines]
        stops = instruction.flow in (dis.FLOW_JUMP, dis.FLOW_RETURN)
        expected = None if stops else (address + instruction.length) & 0xFFFF
        if not stops and expected in texts:
            result.append("\t\t\t/* fall through */")
    if expected is not None:
        result += [f"\t\t\tz80.pc = 0x{expected:04X}u;", "\t\t\tcontinue;"]
    result += ["", "\t\tdefault:", "\t\t\tz80_no_code(z80.pc);", "\t\t\treturn;", "\t\t}", "\t}", "}"]
    return "\n".join(result) + "\n", problems
