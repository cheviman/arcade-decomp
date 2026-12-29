# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        check_handed_values.py
Description: runs the functions whose way of taking a value the generator changes, before and after, from random states
Version:     0.1.0
Created:     29-12-2026
Modified:    29-12-2026
Author:      Sebastian Toyos

For konami_cpu/decompile.py, which runs it as it writes the C and stops if one differs: the functions that take A in
place of D and their callers (decompiler/high_params.py), and those that read what a register carries through a variable
of their own (carried_by_name). Both forms start with the same registers, flags and memory, all random, and take the same way: what
they store, what they decide, what each call reads, as the data flow has it, and what they leave where they end have to
be the same. A function that now takes A starts with something else in D, which it must not look at.
"""
import random

from check_wide_sums import Machine
from decompiler import dataflow
from v60 import ir

STEPS = 400    # blocks a run goes through at most (a loop on random values may not end)


def value_of(machine, variable):
    if variable[0] == "f":
        return machine.flags[variable[1]]
    return machine.registers[variable[1]] & dict(dataflow.PARTS)[variable[2]] & 0xFFFF


def handed(machine, variables, bytes_from):
    """The values of the variables; 'bytes_from': the (register, the byte's register) the high byte comes in, or None"""
    found = {}
    for variable in variables:
        if bytes_from is not None and variable[0] == "r" and variable[1] == bytes_from[0]:
            if variable[2] == 1:
                found[variable] = (machine.registers[bytes_from[1]] & 0xFF) << 8
            continue
        found[variable] = value_of(machine, variable)
    return found


def change(machine, variables, maker):
    for variable in sorted(variables, key=repr):
        if variable[0] == "f":
            machine.flags[variable[1]] = maker.getrandbits(1)
        elif variable[0] == "r":
            bits = dict(dataflow.PARTS)[variable[2]] & 0xFFFF
            machine.registers[variable[1]] = machine.registers[variable[1]] & ~bits | maker.getrandbits(16) & bits


def step(flow, machine, statement, taking, pair, maker, log):
    """One statement of a run; what can be seen of it goes to 'log'"""
    if isinstance(statement, ir.SetTemp):
        machine.temps[statement.temp.name] = machine.value(statement.value)
    elif isinstance(statement, ir.SetReg):
        machine.registers[statement.index] = machine.value(statement.value) & 0xFFFF
    elif isinstance(statement, ir.SetFlag):
        machine.flags[statement.name] = machine.value(statement.value)
    elif isinstance(statement, ir.SetStack):
        value = machine.value(statement.value)
        for offset in range(statement.bits // 8):
            machine.slots[statement.offset + offset] = value >> (statement.bits - 8 - 8 * offset) & 0xFF
    elif isinstance(statement, ir.Store):
        address, value = machine.value(statement.address), machine.value(statement.value)
        log.append(("store", address & 0xFFFF, statement.bits, value))
        for offset in range(statement.bits // 8):
            machine.memory[address + offset & 0xFFFF] = value >> (statement.bits - 8 - 8 * offset) & 0xFF
    elif isinstance(statement, ir.Call):
        reads, writes, _ = flow.call_effect(statement)
        targets = [] if statement.slot is not None else flow.call_targets(statement)
        whole = [target for target in targets if target not in taking]
        seen = [handed(machine, flow.summaries[target].reads, None if target in whole else pair) for target in targets]
        log.append(("call", targets or reads and {v: value_of(machine, v) for v in reads}, seen,
                    None if statement.address is None else machine.value(statement.address)))
        change(machine, writes, maker)
    elif isinstance(statement, ir.Effect):
        reads, writes, _ = flow.effect(statement)
        log.append((statement.name, [machine.value(arg) for arg in statement.args], handed(machine, reads, None)))
        change(machine, writes, maker)
    else:
        raise TypeError(f"not a statement: {statement!r}")


def run(flow, function, blocks, machine, taking, pair, leaves, seed, any_way=False):
    """What can be seen of a run of the function's 'blocks'; 'any_way': each branch goes either way at random, whatever its
    condition says (which is seen all the same), so that what few values lead to runs too"""
    maker, log, label = random.Random(seed), [], function.entry
    for _ in range(STEPS):
        block = blocks[label]
        for statement in block.statements:
            step(flow, machine, statement, taking, pair, maker, log)
        end = block.end
        if isinstance(end, ir.TailCall):
            target = end.target & 0xFFFFFF
            summary = flow.summaries[target]
            log.append(("tail", target, handed(machine, summary.reads, pair if target in taking else None)))
            leaves = leaves - summary.always
        else:
            log.append([machine.value(node) for node in ir.statement_expressions(end)])
        following = block.successors()
        if not following:
            log.append(("end", handed(machine, leaves, None)))
            break
        if isinstance(end, ir.Branch):
            label = end.target if (maker.getrandbits(1) if any_way else log[-1][0]) else end.otherwise
        else:
            label = following[maker.randrange(len(following))]
    return log


def compare(flow, function, before, taking=frozenset(), pair=None, runs=20, any_way=0):
    """None, or what differs between the function's blocks as they were ('before') and as they are, in a random run;
    'any_way': how many more runs whose branches go either way (run)"""
    if isinstance(function.entry, tuple):
        return None
    for number in range(runs + any_way):
        maker = random.Random(function.entry * 1000 + number)
        registers = {index: maker.getrandbits(16) for index in range(64)}
        flags = {name: maker.getrandbits(1) for name in ("z", "s", "ov", "cy", "h")}
        one, other = Machine(number + 1, registers, flags), Machine(number + 1, registers, flags)
        if function.entry in taking:
            other.registers[pair[1]] = registers[pair[0]] >> 8
            other.registers[pair[0]] = maker.getrandbits(16)
        leaves = set(flow.exit_live.get(function.entry, ())) | set(flow.context)
        seen = [run(flow, function, blocks, machine, taken, pair, leaves, number, number >= runs)
                for blocks, machine, taken in ((before, one, ()), (function.blocks, other, taking))]
        # (what a call reads is the same whichever way it is handed over)
        if seen[0] != seen[1]:
            for first, second in zip(*seen):
                if first != second:
                    return f"run {number}: {first} is now {second}"
            return f"run {number}: {len(seen[0])} things seen, now {len(seen[1])}"
    return None
