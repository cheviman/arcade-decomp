"""
Name:        kept_bits.py
Description: the bits a partial write keeps, where they are a constant on every way to it: that constant
             (memory.KEPT_CONSTANT_BITS)
Version:     0.1.0
Created:     07-12-2026
Modified:    07-12-2026
Author:      Sebastian Toyos

"R = (R & keep) | rest" writes part of R and keeps the rest. knownbits.py folds the kept part where it is known
zero; here it is folded where it is known at all, ones included: the test mode's text cells keep their colour in
the high byte while the loop writes the character into the low one ("mov.b [R18+], R0" after "mov.w #6600, R0"),
and the C writes the cell as what it is, the colour and the character (0x6600u | now_testing[0]), not as a part of
the cell put back into the cell.

The same analysis as knownbits.KnownBits, with each variable's bits known one beside its bits known zero: one
number, the zeros in bits 0-31 and the ones in bits 32-63, so that where ways meet a bit stays known only if both
know it the same (the bitwise and of the two numbers, as knownbits.py merges). Only the kept part of a partial
write of the register it writes is changed; everything else is left to knownbits.py.
"""
from v60 import ir

from . import dataflow
from . import knownbits
from .knownbits import FULL, width_mask


def pack(zero, one):
    return (zero & FULL) | (one & FULL) << 32


def unpack(value):
    return value & FULL, value >> 32 & FULL


class KnownOnes(knownbits.KnownBits):
    """KnownBits whose zero() is a packed number: the bits known zero and, above them, the bits known one."""

    def __init__(self, *arguments, **keywords):
        super().__init__(*arguments, **keywords)
        self.folded = 0

    def zero(self, node, state, temps):
        mask = width_mask(node.bits) & FULL
        if isinstance(node, ir.Const):
            return pack(~node.value & mask, node.value & mask)
        if isinstance(node, (ir.Reg, ir.Temp, ir.Stack)):
            if isinstance(node, ir.Reg):
                value = state.get(node.index, 0)
            elif isinstance(node, ir.Temp):
                value = temps.get(node.name, 0)
            else:
                value = state.get(("s", node.offset), 0)
            zero, one = unpack(value)
            return pack(zero & mask, one & mask)
        if not isinstance(node, ir.Op):
            return 0
        name, args = node.name, node.args

        def known(argument):
            return unpack(self.zero(argument, state, temps))
        if name == "zext":
            zero, one = known(args[0])
            return pack((zero | (mask & ~width_mask(args[0].bits))) & mask, one & mask)
        if name in ("trunc", "fits"):
            zero, one = known(args[0])
            return pack(zero & mask, one & mask)
        if name in ("and", "or", "xor"):
            (zero_a, one_a), (zero_b, one_b) = known(args[0]), known(args[1])
            if name == "and":
                return pack((zero_a | zero_b) & mask, one_a & one_b & mask)
            if name == "or":
                return pack(zero_a & zero_b & mask, (one_a | one_b) & mask)
            return pack(((zero_a & zero_b) | (one_a & one_b)) & mask, ((zero_a & one_b) | (one_a & zero_b)) & mask)
        if name == "shl" and isinstance(args[1], ir.Const) and args[1].value < node.bits:
            count = args[1].value
            zero, one = known(args[0])
            return pack(((zero << count) | ((1 << count) - 1)) & mask, (one << count) & mask)
        if name == "shr" and isinstance(args[1], ir.Const) and args[1].value < node.bits:
            count = args[1].value
            zero, one = known(args[0])
            return pack(((zero >> count) | (mask & ~(mask >> count))) & mask, (one >> count) & mask)
        if name == "select":
            (zero_a, one_a), (zero_b, one_b) = known(args[1]), known(args[2])
            return pack(zero_a & zero_b & mask, one_a & one_b & mask)
        # (a sum, a product and the rest: only the zeros, as knownbits.py has them)
        return pack(self.zeros_of(node, state, temps), 0)

    def zeros_of(self, node, state, temps):
        """knownbits.py's zeros of 'node', its arguments' taken from the packed numbers."""
        plain = knownbits.KnownBits.__new__(knownbits.KnownBits)
        plain.__dict__.update(self.__dict__)
        zeros = {key: unpack(value)[0] for key, value in state.items()}
        temp_zeros = {key: unpack(value)[0] for key, value in temps.items()}
        return knownbits.KnownBits.zero(plain, node, zeros, temp_zeros)

    def step(self, statement, state, temps, rewrite):
        if rewrite and isinstance(statement, ir.SetReg):
            _, _, keep = dataflow.partial_write(statement)
            value = statement.value
            if keep and isinstance(value, ir.Op) and value.name == "or":
                kept = value.args[0]
                zero, one = unpack(self.zero(ir.Reg(statement.index, 32), state, temps))
                # (a constant within the low halfword only: a page's high half kept is a place, which LINKED and
                # IN_PAGE say, not a number)
                if (zero | one) & keep == keep and one & keep and not one & keep & ~0xFFFF:
                    constant = ir.Const(one & keep, kept.bits)
                    statement.value = ir.Op("or", (constant, value.args[1]), value.bits)
                    self.folded += 1
        return super().step(statement, state, temps, False)    # (the rest is knownbits.py's, done before)

    def changer(self, state, temps):
        return lambda current: None


def fold(function, signature, context, call_results, passed=None, handed=None):
    """The kept parts of the function's partial writes that are a constant, folded; returns how many."""
    analysis = KnownOnes(function, signature.results, context, call_results, passed, handed)
    analysis.params = {value[1] for value in signature.params if value[0] == "r"}
    analysis.run()
    return analysis.folded


def fold_all(functions, signatures, context, call_results, passed, handed):
    """fold() in every function, then expressions' simplification where it folded; returns the functions it folded
    in, and stops when nothing folds."""
    from . import expressions
    folded = []
    for entry, function in functions.items():
        if fold(function, signatures[entry], context, call_results[entry], passed.get(entry), handed):
            expressions.simplify_function(function)
            folded.append(entry)
    if not folded:
        raise SystemExit("KEPT_CONSTANT_BITS: no part a partial write keeps is a constant")
    return folded
