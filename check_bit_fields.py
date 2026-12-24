# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        check_bit_fields.py
Description: tries decompiler/bit_fields.py on made-up values: what it rewrites is the same value, bit for bit
Version:     0.1.0
Created:     23-12-2026
Modified:    23-12-2026
Author:      Sebastian Toyos

    python -u check_bit_fields.py [values] [seed]

No ROM, no game. Each value is built as a CPU builds one in a register: the low byte or word replaced, the whole of it
shifted, doubled, rotated, exchanged or cut, again and again. The value and its rewriting are worked out for edge and
random inputs, and the bits that are wanted have to be the same. Exit 1 when one is not, or when nothing was rewritten.
"""
import random
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from decompiler import bit_fields  # noqa: E402
from v60 import ir  # noqa: E402

WIDTHS = {0: 32, 1: 32, 2: 16, 3: 8}


def result(node, env):
    full = (1 << node.bits) - 1
    if isinstance(node, ir.Const):
        return node.value & full
    if isinstance(node, ir.Reg):
        return env[node.index] & full
    values = [result(arg, env) for arg in node.args]
    a, name = values[0], node.name
    if name in ("zext", "trunc"):
        return a & full
    if name == "sext":
        width = values[1]
        a &= (1 << width) - 1
        return (a - (1 << width) if a >> width - 1 else a) & full
    b = values[1]
    if name in ("helper:rol", "helper:ror"):
        places = b % node.bits if name == "helper:rol" else -b % node.bits
        return (a << places | a >> node.bits - places) & full
    if name in ("shl", "shr"):
        return (a << b if name == "shl" else a >> b) & full
    return {"and": a & b, "or": a | b, "add": a + b, "mul": a * b}[name] & full


def leaf(chance):
    index = chance.randrange(4)
    return ir.Reg(index, WIDTHS[index])


def fitted(node, bits):
    return node if node.bits == bits else ir.trunc(node, bits) if node.bits > bits else ir.zext(node, bits)


def made(chance):
    bits = chance.choice((16, 32, 32))
    value = fitted(leaf(chance), bits)
    for _ in range(chance.randint(1, 7)):
        kind = chance.randrange(9)
        if kind < 4:
            low = chance.choice((8, 16)) if bits == 32 else 8
            kept = ir.Const((1 << bits) - (1 << low), bits)
            value = ir.Op("or", (ir.Op("and", (value, kept), bits), fitted(fitted(leaf(chance), low), bits)), bits)
        elif kind == 4:
            value = ir.Op("add", (value, value), bits) if getattr(value, "name", "") != "add" and chance.random() < 0.3 \
                else ir.Op("mul", (value, ir.Const(2, bits)), bits)
        elif kind == 5:
            value = ir.Op(chance.choice(("shl", "shr")), (value, ir.Const(chance.randint(1, 9), 8)), bits)
        elif kind == 6:
            value = ir.Op(chance.choice(("helper:rol", "helper:ror")), (value, ir.Const(chance.choice((4, 7, 8, 16)), 8)), bits)
        elif kind == 7:
            value = fitted(fitted(value, 16), bits)
        else:
            value = ir.Op("and", (value, ir.Const(chance.choice((0x7F80, 0xFF0, 0xF0F, 0x8001)), bits)), bits)
    return value


def main():
    count = int(sys.argv[1]) if len(sys.argv) > 1 else 4000
    chance = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
    edges = (0, 1, 0x7F, 0x80, 0xFF, 0x7FFF, 0x8000, 0xFFFF, 0x80000000, 0xFFFFFFFF)
    rewritten = failed = 0
    for _ in range(count):
        node = made(chance)
        wanted = chance.choice((None, 8, 16))
        found = bit_fields.rewritten(node, wanted)
        if found is None:
            continue
        rewritten += 1
        mask = (1 << min(wanted or 32, node.bits)) - 1
        for turn in range(24):
            env = {index: chance.choice(edges) if turn < 10 else chance.getrandbits(32) for index in WIDTHS}
            if (result(node, env) ^ result(found, env)) & mask:
                failed += 1
                if failed <= 5:
                    print(f"FAIL ({wanted}): {node}\n  as {found}\n  with {env}")
                break
    print(f"{count} values, {rewritten} rewritten by their parts, {failed} of them different")
    return 1 if failed or not rewritten else 0


if __name__ == "__main__":
    sys.exit(main())
