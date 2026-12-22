"""
Name:        program_joins.py
Description: the reads the C makes at another width than the value's, written as the parts joined
             (memory.PROGRAM_JOINS)
Version:     0.1.0
Created:     22-12-2026
Modified:    22-12-2026
Author:      Sebastian Toyos

The program's data is read in place, at the original's addresses, and a big-endian host's loader turns each value where
it lies; what is saved keeps the V60's order. A read at another width than the value's takes its bytes in the host's
order, so these are written through game/support.h's readers. An entry is an expression as the function's C has it, and
says by its form which reader:

    "mem_read32(X)"              mem_read32_halves(X): two halfwords of the program's data by its address
    "mem_read8(X)"               saved_read8(X): a byte of what is saved, in the V60's order
    "mem_read16(X)"              saved_read16(X): a halfword of what is saved
    "move_halfwords(D, S, N)"    move_bytes(D, S, 2 * N): a copy of data that is not all halfwords (a structure's
                                 values, bytes), so each value keeps the order the host has it in
    "bytes:X"                    program_byte_at(&(X)): a byte of the program's data as the chips hold it
    "X" (anything else)          program_halves32(&(X)): a 32-bit member or element that is two halfwords

    (X, Y)                       the text X as Y

An entry its function's C does not have stops the decompile."""


def stop(reason):
    raise SystemExit(f"PROGRAM_JOINS: {reason}")


def rewrite(texts, names, joins):
    """texts: {entry: C text}, changed in place; names: {entry: function name}."""
    by_name = {names.get(entry): entry for entry in texts}
    for function, expressions in sorted(joins.items()):
        entry = by_name.get(function)
        if entry is None:
            stop(f"{function}: no such function")
        text = texts[entry]
        for expression in expressions:
            if isinstance(expression, tuple):    # (a statement, and what says the same by the value's name)
                if expression[0] not in text:
                    stop(f"{function}: no {expression[0]}")
                text = text.replace(*expression)
                continue
            if expression.startswith("bytes:"):
                expression = expression[len("bytes:"):]
                joined = f"program_byte_at(&({expression}))"
            elif expression.startswith("move_halfwords("):
                head, _, count = expression.rpartition(", ")
                joined = f"move_bytes({head[len('move_halfwords('):]}, 0x{2 * int(count.rstrip('u)'), 16):X}u)"
            elif expression.startswith("mem_read32("):
                joined = "mem_read32_halves(" + expression[len("mem_read32("):]
            elif expression.startswith(("mem_read8(", "mem_read16(")):
                joined = "saved_read" + expression[len("mem_read"):]
            else:
                joined = f"program_halves32(&({expression}))"
            if expression not in text:
                stop(f"{function}: no {expression}")
            text = text.replace(expression, joined)
        texts[entry] = text
