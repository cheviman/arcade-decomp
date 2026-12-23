# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        cycles.py
Description: how many cycles each instruction takes on a 68000 with no wait states, for a translation that keeps the
             time (m68000/translate.py with the profile's TIMED)
Version:     0.1.0
Created:     22-12-2026
Modified:    22-12-2026
Author:      Sebastian Toyos

cost(instruction) gives the cycles that are always taken and the C of those that depend on the registers as the
instruction starts (None when nothing does). branch_costs(instruction) gives what a branch takes, by the way it goes.

The times are the 68000 User's Manual's (section 8), with what MAME's cycle by cycle core corrects of it: a
translation has to take what that core takes, and check(folder) compares each address with what the reference measured
(the CPU_cycles.txt of yref --trace).
"""
# the effective address's time, for a byte or a word and for a long
ADDRESS_TIME = {
    "dreg": (0, 0), "areg": (0, 0), "indirect": (4, 8), "postinc": (4, 8), "predec": (6, 10), "disp": (8, 12),
    "index": (10, 14), "abs_short": (8, 12), "abs_long": (12, 16), "pc_disp": (8, 12), "pc_index": (10, 14),
    "immediate": (4, 8), "quick": (0, 0),
}
# a MOVE's destination
WRITE_TIME = dict(ADDRESS_TIME, predec=(4, 8))
JUMP_TIME = {"indirect": 8, "disp": 10, "index": 14, "abs_short": 10, "abs_long": 12, "pc_disp": 10, "pc_index": 14}
LEA_TIME = {"indirect": 4, "disp": 8, "index": 12, "abs_short": 8, "abs_long": 12, "pc_disp": 8, "pc_index": 12}
REGISTERS = ("dreg", "areg")
SHIFTS = ("asl", "asr", "lsl", "lsr", "rol", "ror", "roxl", "roxr")


class Unknown(Exception):
    """An instruction with no time here"""


def register(operand):
    """The C of a register operand (m68000/emit_c.py's names)"""
    return operand.reg


def address_time(operand, size):
    return ADDRESS_TIME[operand.mode][size == "l"]


def cost(instruction):
    """(the cycles always taken, the C of those that depend on the registers or None)"""
    name, size, operands = instruction.mnemonic, instruction.size, instruction.operands
    long = size == "l"
    first = operands[0] if operands else None
    last = operands[-1] if operands else None

    if name in ("nop", "swap", "ext", "stop"):
        return 4, None
    if name == "exg":
        return 6, None
    if name == "moveq":
        return 4, None
    if name in ("move", "movea"):
        if last.mode in ("sr", "ccr"):
            return 12 + address_time(first, "w"), None
        if first.mode == "sr":
            return (6 if last.mode in REGISTERS else 8 + address_time(last, "w")), None
        if "usp" in (first.mode, last.mode):
            return 4, None
        return 4 + address_time(first, size) + WRITE_TIME[last.mode][long], None
    if name == "movem":
        # the list, on either side: a word or two of each register
        store = first.mode == "reglist"
        registers = first if store else last
        place = last if store else first
        each = (8 if long else 4) * len(registers.registers)
        base = {"indirect": 8, "predec": 8, "postinc": 8, "disp": 12, "index": 14, "abs_short": 12, "abs_long": 16,
                "pc_disp": 12, "pc_index": 14}[place.mode]
        return base + (0 if store else 4) + each, None
    if name == "movep":
        return 24 if long else 16, None
    if name == "lea":
        return LEA_TIME[first.mode], None
    if name == "pea":
        return 8 + LEA_TIME[first.mode], None
    if name in ("adda", "suba", "cmpa"):
        if name == "cmpa":
            return 6 + address_time(first, size), None
        if not long:
            return 8 + address_time(first, size), None
        return (8 if first.mode in REGISTERS + ("immediate",) else 6) + address_time(first, size), None
    if name in ("addq", "subq"):
        if last.mode == "dreg":
            return 8 if long else 4, None
        if last.mode == "areg":
            return 8, None
        return (12 if long else 8) + address_time(last, size), None
    if name in ("addi", "subi", "andi", "ori", "eori", "cmpi") or (
            name in ("add", "sub", "and", "or", "eor", "cmp") and first.mode == "immediate" and last.mode != "dreg"):
        if last.mode in ("sr", "ccr"):
            return 20, None
        compare = name in ("cmpi", "cmp")
        if last.mode == "dreg":
            return ((14 if compare else 16) if long else 8), None
        if compare:
            return (12 if long else 8) + address_time(last, size), None
        return (20 if long else 12) + address_time(last, size), None
    if name in ("add", "sub", "and", "or", "eor", "cmp"):
        if last.mode == "dreg":
            if name == "cmp":
                return (6 if long else 4) + address_time(first, size), None
            if name == "eor":
                return 8 if long else 4, None
            if not long:
                return 4 + address_time(first, size), None
            return (8 if first.mode in REGISTERS + ("immediate",) else 6) + address_time(first, size), None
        return (12 if long else 8) + address_time(last, size), None
    if name == "cmpm":
        return 20 if long else 12, None
    if name in ("addx", "subx"):
        if first.mode == "dreg":
            return 8 if long else 4, None
        return 30 if long else 18, None
    if name in ("abcd", "sbcd"):
        return 6 if first.mode == "dreg" else 18, None
    if name == "nbcd":
        return 6 if last.mode == "dreg" else 8 + address_time(last, "b"), None
    if name in ("clr", "neg", "negx", "not"):
        if last.mode == "dreg":
            return 6 if long else 4, None
        return (12 if long else 8) + address_time(last, size), None
    if name == "tst":
        return 4 + address_time(last, size), None
    if name == "tas":
        return 4 if last.mode == "dreg" else 10 + address_time(last, "b"), None
    if name in SHIFTS:
        if len(operands) == 1 and last.mode != "dreg":
            return 8 + address_time(last, "w"), None
        base = 8 if long else 6
        if len(operands) == 1:
            return base + 2, None
        if first.mode in ("quick", "immediate"):
            return base + 2 * first.value, None
        return base, f"2 * (int)({register(first)} & 63u)"
    if name in ("btst", "bchg", "bset", "bclr"):
        fixed = first.mode in ("immediate", "quick")
        if last.mode != "dreg":
            return (4 if name == "btst" else 8) + (4 if fixed else 0) + address_time(last, "b"), None
        base = {"btst": 6, "bchg": 6, "bset": 6, "bclr": 8}[name] + (4 if fixed else 0)
        if name == "btst":
            return base, None
        if fixed:
            return base + (2 if first.value & 16 else 0), None
        return base, f"(({register(first)} & 16u) ? 2 : 0)"
    if name in ("mulu", "muls"):
        source = address_time(first, "w")
        if first.mode == "immediate":
            bits = first.value & 0xFFFF
            if name == "muls":
                bits = (bits ^ bits << 1) & 0xFFFF
            return 38 + source + 2 * bin(bits).count("1"), None
        raise Unknown(instruction.text)    # (needs the operand; no program with TIMED has one yet)
    if name in ("divu", "divs") and first.mode in ("dreg", "immediate"):
        divisor = register(first) if first.mode == "dreg" else f"{first.value & 0xFFFF}u"
        return address_time(first, "w"), f"m68k_{name}_cycles({register(last)}, {divisor})"
    if name == "scc":
        if last.mode == "dreg":
            if instruction.condition in ("t", "f"):
                return 6 if instruction.condition == "t" else 4, None
            return 4, "scc"    # 2 more when the condition holds: the translator writes it
        return 8 + address_time(last, "b"), None
    if name == "bcc":
        return (12 if instruction.length > 2 else 8), None    # not taken; branch_costs has the others
    if name == "dbcc":
        return 12, None
    if name == "bra":
        return 10, None
    if name == "bsr":
        return 18, None
    if name == "jmp":
        return JUMP_TIME[first.mode], None
    if name == "jsr":
        return 8 + JUMP_TIME[first.mode], None
    if name == "rts":
        return 16, None
    if name in ("rte", "rtr"):
        return 20, None
    if name == "link":
        return 16, None
    if name == "unlk":
        return 12, None
    raise Unknown(instruction.text)


def branch_costs(instruction):
    """What a Bcc or a DBcc takes: (going on, going to the target, a DBcc whose count ran out)"""
    if instruction.mnemonic == "bcc":
        return 12 if instruction.length > 2 else 8, 10, None
    return 12, 10, 14


# an interrupt taken between two instructions, up to its handler's first one
INTERRUPT = 44


def possible(instruction):
    """Every time it can take, for check()"""
    base, extra = cost(instruction)
    if instruction.mnemonic in ("bcc", "dbcc"):
        return {count for count in branch_costs(instruction) if count}
    if extra is None:
        return {base}
    if "63u" in extra:
        return {base + 2 * count for count in range(64)}
    if "divu" in extra or "divs" in extra:
        return set(range(base + 10, base + 180))
    return {base, base + 2}


def check(instructions, path):
    """The addresses whose measured times (yref --trace's CPU_cycles.txt) are not the ones here: a list of lines, and
    how many addresses were compared"""
    wrong, seen = [], 0
    for line in open(path, encoding="ascii"):
        if line.startswith("#"):
            continue
        address, *times = line.split()
        address = int(address, 16)
        instruction = instructions.get(address)
        if instruction is None:
            wrong.append(f"{address:06X} is no instruction of the analysis")
            continue
        seen += 1
        measured = {int(cycles): int(count) for cycles, count in (item.split(":") for item in times)}
        allowed = possible(instruction)
        strange = {cycles: count for cycles, count in measured.items()
                   if cycles not in allowed and cycles - INTERRUPT not in allowed}
        if strange:
            wrong.append(f"{address:06X} {instruction.text}: {strange} measured, {sorted(allowed)[:6]} here")
    return wrong, seen
