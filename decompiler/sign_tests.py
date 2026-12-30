# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        sign_tests.py
Description: a signed comparison followed on both sides by a test of its overflow, as one test of the difference's sign
Version:     0.1.0
Created:     30-12-2026
Modified:    30-12-2026
Author:      Sebastian Toyos

    CMPA m                  which way round a circle is shorter, of 256 parts: the sign of the difference as it is, at
    BLT less                8 bits, whatever its overflow
    BVS one
    BRA other               if ((int8_t)(a - m) < 0) one; else other;
    less: BVS other
    BRA one

"Less" is the sign or its opposite when the subtraction overflows, so asking for the overflow after it on both sides, each
the other way round, asks for the sign. It works on a function's blocks before the data flow, and leaves out the two
tests nothing leads to any more.
"""
from v60 import ir

# "less", as the flags say it: the sign, or its opposite with overflow
LESS = tuple(ir.op("xor", pair, 1) for pair in ((ir.Flag("s", 1), ir.Flag("ov", 1)), (ir.Flag("ov", 1), ir.Flag("s", 1))))


def after_jumps(blocks, label):
    """Where a jump to 'label' ends up, past the blocks that only jump on"""
    seen = set()
    while label in blocks and label not in seen and not blocks[label].statements \
            and isinstance(blocks[label].end, ir.Goto):
        seen.add(label)
        label = blocks[label].end.target
    return label


def overflow_test(blocks, label):
    """(where it goes with overflow, where without) of a block that only tests it, or None"""
    block = blocks.get(label)
    if block is None or block.statements or not isinstance(block.end, ir.Branch) \
            or block.end.condition != ir.Flag("ov", 1):
        return None
    return after_jumps(blocks, block.end.target), after_jumps(blocks, block.end.otherwise)


def join(function):
    """The tests of 'function' made one, in place: how many"""
    blocks, done = function.blocks, 0
    for label in list(blocks):
        block = blocks.get(label)
        if block is None or not isinstance(block.end, ir.Branch):
            continue
        if block.end.condition not in LESS:
            continue
        less, not_less = overflow_test(blocks, block.end.target), overflow_test(blocks, block.end.otherwise)
        if less is None or not_less is None or less != not_less[::-1]:
            continue
        tests = (block.end.target, block.end.otherwise)
        block.end.condition = ir.Flag("s", 1)
        block.end.target, block.end.otherwise = less[1], less[0]
        done += 1
        reached, pending = set(), [function.entry]
        while pending:
            one = pending.pop()
            if one not in reached and one in blocks:
                reached.add(one)
                pending += blocks[one].successors()
        for one in tests:
            if one not in reached:
                del blocks[one]
    return done
