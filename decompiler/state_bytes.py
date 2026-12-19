"""
Name:        state_bytes.py
Description: a byte of a native record that is the low byte of a place of the state, and the page added to it, as one
             value (memory.STATE_BYTE_MEMBERS)
Version:     0.1.0
Created:     10-12-2026
Modified:    10-12-2026
Author:      Sebastian Toyos

A member of memory.STATE_BYTE_MEMBERS holds the low byte of the address of a value of the state's in one 256-byte page
of the work RAM (OutRunners' output_test_output.variable, from 20E000); the loader makes it the pointer to that value.
The original reads the byte into a register and adds the page to it: "movz.bw [R11+], R12", then "add.w R24, R12"
(R24 the page's 0x20E000, constants.py). The emitter takes such a sum as the member's pointer (state_byte_place); here
the two statements become one where the register takes the byte and then, in the same block, the page added to it,
with nothing between that reads or writes it but the temporary the addition reads it into, which nothing else reads:
the register holds the sum from the first, as it does from the second in the original, and nothing reads it between.
The merged statement keeps the addition's instruction (a local line there names it). Runs once R24 is a constant and
the dead statements are out (decompile.write_c, cleanup.eliminate: the flags the addition sets are no read of it).

merged() says where it did so; the emitter must then take each such sum as a member's pointer, or the decompile stops
(decompile.state_bytes_taken): a byte of anything else with the page added stays two statements in C.
"""
from v60 import ir

from . import memory

# {function entry: {the instruction of each merged statement}}
MERGED = {}


def is_page_sum(value, register, page, temps):
    """True if 'value' adds 'page' to the register 'register' (directly or through a temporary in 'temps')."""
    if isinstance(value, ir.Temp) and value.name in temps:
        value = temps[value.name]
    if not isinstance(value, ir.Op) or value.name != "add" or len(value.args) != 2:
        return False
    return {type(arg) for arg in value.args} == {ir.Reg, ir.Const} \
        and any(isinstance(arg, ir.Reg) and arg.index == register and arg.bits == 32 for arg in value.args) \
        and any(isinstance(arg, ir.Const) and arg.value == page for arg in value.args)


def reads_register(expression, register):
    return any(isinstance(node, ir.Reg) and node.index == register for node in ir.walk(expression))


def reads_temp(statement, name):
    return any(isinstance(node, ir.Temp) and node.name == name
               for expression in ir.statement_expressions(statement) for node in ir.walk(expression))


def merge(entry, function):
    """Merges each byte read and its page's addition in 'function' (see the module's notes); True if it did."""
    pages = {page for _kind, page in memory.STATE_BYTE_MEMBERS.values()}
    done = False
    for block in function.blocks.values():
        statements = block.statements
        index = 0
        while index < len(statements):
            first = statements[index]
            bare = first.value if isinstance(first, ir.SetReg) else None
            while isinstance(bare, ir.Op) and bare.name in ("zext", "fits"):
                bare = bare.args[0]
            if isinstance(bare, ir.Temp):
                # (a load is the value of a temporary of the block, bound before)
                bare = next((each.value for each in statements[:index]
                             if isinstance(each, ir.SetTemp) and each.temp.name == bare.name), None)
            if not (isinstance(bare, ir.Load) and bare.bits == 8 and first.value.bits == 32):
                index += 1
                continue
            register = first.index
            temps, temp_names, second = {}, [], None
            for later in statements[index + 1:]:
                if isinstance(later, ir.SetTemp) and reads_register(later.value, register):
                    temps[later.temp.name] = later.value
                    temp_names.append(later)
                    continue
                if isinstance(later, ir.SetReg) and later.index == register:
                    second = later
                    break
                if not isinstance(later, (ir.SetTemp, ir.SetReg, ir.Store)) \
                        or any(reads_register(expression, register) for expression in ir.statement_expressions(later)):
                    break
            page = next((each for each in pages if second is not None
                         and is_page_sum(second.value, register, each, temps)), None)
            used = [each for each in temp_names if isinstance(second.value, ir.Temp)
                    and each.temp.name == second.value.name] if page is not None else []
            if page is None or len(temp_names) != len(used) or any(
                    reads_temp(other, each.temp.name) for each in used
                    for other in statements + [block.end] if other is not second and other is not each):
                index += 1
                continue
            merged = ir.SetReg(register, ir.op("add", (first.value, ir.Const(page, 32)), 32))
            merged.origin = getattr(second, "origin", None)
            statements[index] = merged
            for each in used + [second]:
                statements.remove(each)
            MERGED.setdefault(entry, set()).add(merged.origin)
            done = True
            index += 1
    return done
