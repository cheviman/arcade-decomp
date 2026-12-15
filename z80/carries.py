"""
Name:        carries.py
Description: the sound program's C without the Z80's carries where a run of its shifts and rotations through the carry
             is a shift of one or two of its bytes (memory.STATE_CARRY_RUNS)
Version:     0.1.0
Created:     13-12-2026
Modified:    13-12-2026
Author:      Sebastian Toyos

license:BSD-3-Clause

The Z80 shifts a 16-bit value by shifting its high byte into the carry and rotating the carry into its low byte (SRL C;
RRA), one bit at a time, and takes bits apart the same way (RRA four times and AND 7). The C writes each instruction:
carry = bend_sign & 1u; bend_sign = bend_sign >> 1; bend = (bend >> 1) | (carry << 7); and so on, five times. Here a
run of such statements (assignments one after another in one block, and "if (carry) x |= 0x80u;") is worked out bit
by bit: each variable's bits as the bits of the values the run starts with that are ORed into each. Where every value
the run leaves that the C reads after it is a window of one value ((wheel >> 4) & 7u) or of two side by side
((((midi_byte & 0x3Fu) << 7) | bend_low) >> 5), the run is written as those values, and the carry and the copies it
went through are gone. A run that does anything else (adds, compares into the bits it leaves) stays as it is.

Only runs that set the carry are looked at, and a run is rewritten only where the carry is not read after it (that is,
the next mention of it sets it again, or there is none). The C without the original's time only (memory.STATE_OWN).
"""
import re

from decompiler import memory
from z80 import screens

WIDTHS = {"uint8_t": 8, "int8_t": 8, "uint16_t": 16, "int16_t": 16, "uint32_t": 32, "int32_t": 32}
CARRY = "carry"
TAKEN = {}    # function -> the runs written as shifts
TOKEN = re.compile(r"\s*(0x[0-9A-Fa-f]+u?|\d+u?|[A-Za-z_]\w*(?:\[[^\]]*\])?|<<|>>|==|.)")


class Unknown(Exception):
    """A statement or an expression the bits are not worked out for."""


def number(value):
    return screens.number(value)


def parse(text, widths, inputs):
    """The bits of the C expression 'text': a list, bit by bit from bit 0, of each bit's frozenset of the run's
    starting values' bits ((name, bit)) ORed into it; the 'widths' of the variables now, 'inputs' their bits now."""
    tokens = [token for token in TOKEN.findall(text) if token.strip()]
    at = [0]

    def peek():
        return tokens[at[0]] if at[0] < len(tokens) else None

    def take(expected=None):
        token = peek()
        if token is None or expected is not None and token != expected:
            raise Unknown(text)
        at[0] += 1
        return token

    def primary():
        token = take()
        if token == "(":
            value = either()
            take(")")
            return value
        if re.fullmatch(r"0x[0-9A-Fa-f]+u?|\d+u?", token):
            value = int(token.rstrip("u"), 0)
            return [frozenset({"1"}) if value >> bit & 1 else frozenset() for bit in range(32)]
        if token in inputs:
            return list(inputs[token]) + [frozenset()] * (32 - len(inputs[token]))
        found = re.fullmatch(r"(\w+)\[(\d+)u?\]", token)
        if found and found[1] in widths.get("[]", {}):    # (a byte of an array a pointer of the run reaches: a value)
            width = widths["[]"][found[1]]
            return [frozenset({(token, bit)}) for bit in range(width)] + [frozenset()] * (32 - width)
        raise Unknown(token)

    def shifts():
        value = primary()
        while peek() in ("<<", ">>"):
            operator = take()
            amount = take()
            if not re.fullmatch(r"\d+u?", amount):
                raise Unknown(amount)
            amount = int(amount.rstrip("u"))
            value = ([frozenset()] * amount + value)[:32] if operator == "<<" else value[amount:] + [frozenset()] * amount
        return value

    def ands():
        value = shifts()
        while peek() == "&":
            take()
            other = shifts()
            if not all(bit <= {"1"} for bit in other):
                raise Unknown(text)    # (an AND of two values that are not a constant)
            value = [bit if mask else frozenset() for bit, mask in zip(value, other)]
        return value

    def either():
        value = ands()
        while peek() == "|":
            take()
            other = ands()
            value = [frozenset({"1"}) if "1" in a | b else a | b for a, b in zip(value, other)]
        return value

    value = either()
    if peek() is not None:
        raise Unknown(text)
    return value


ASSIGN = re.compile(r"^(\t*)(\w+) (\||&|<<|>>)?= (.+);$")
OR_IF = re.compile(r"^(\t*)if \((\w+)\)$")


def statements(lines, at, depth):
    """The statement at lines[at] of a run at 'depth' tabs: (target, its expression, the lines it takes); None where it is
    none a run can take."""
    found = ASSIGN.match(lines[at])
    if found and len(found[1]) == depth:
        target, operator, expression = found[2], found[3], found[4]
        if operator:
            expression = f"{target} {operator} ({expression})"
        return target, expression, 1
    found = OR_IF.match(lines[at])
    if found and len(found[1]) == depth and at + 1 < len(lines):
        inner = re.match(rf"^\t{{{depth + 1}}}(\w+) \|= (0x[0-9A-Fa-f]+u|\d+u);$", lines[at + 1])
        if inner and (at + 2 >= len(lines) or not lines[at + 2].strip().startswith("else")):
            value = int(inner[2].rstrip("u"), 0)
            if value & (value - 1) == 0:
                # (if (c) x |= 2^k, with c a bit: x | (c << k))
                return inner[1], f"{inner[1]} | ({found[2]} << {value.bit_length() - 1})", 2
    return None


def read_after(lines, end, depth, name):
    """Whether the C may read 'name' after the run that ends before lines[end] at 'depth' tabs: its next mention is
    no assignment of it at the run's depth or above, before the run's loop (if it is in one) goes round."""
    for line in lines[end:]:
        here = screens.indent(line)
        if re.search(rf"\b{name}\b", line):
            found = ASSIGN.match(line)
            return not (found and found[2] == name and not found[3] and here <= depth
                        and not re.search(rf"\b{name}\b", found[4]))
        if here < depth and re.match(r"\t*\} while|\t*\}$", line):
            # (the end of a block the run is in: past a loop's end its value may be read when it goes round)
            if line.strip().startswith("} while"):
                return True
            depth = here
        if re.match(rf"^\t{{0,{depth}}}return\b", line) and here <= depth:
            return False
    return False


def window(target, width, inputs):
    """The C of a value whose bits are 'target' (width bits), as a window of one or two of the run's starting values
    ('inputs' {name: width}); None where it is none."""
    target = target[:width]
    if all(not bit for bit in target):
        return "0u"
    names = sorted({bit[0] for bits in target for bit in bits if bit != "1"})
    if any("1" in bits for bits in target) or len(names) > 2:
        return None

    def matches(source):
        """The mask of the bits 'source' (a list of bit sets) has where target has them; None if they differ."""
        mask = 0
        for at, bits in enumerate(target):
            if bits:
                if source[at] != bits:
                    return None
                mask |= 1 << at
        return mask

    def masked(text, used, full):
        return text if used == full else f"{text} & {number(used)}"

    for name in names if len(names) == 1 else ():
        size = inputs[name]
        for shift in range(-size, size + 1):
            source = [frozenset({(name, at + shift)}) if 0 <= at + shift < size else frozenset() for at in range(width)]
            mask = matches(source)
            if mask is None:
                continue
            reach = sum(1 << at for at in range(width) if source[at])
            text = name if shift == 0 else f"{name} >> {shift}" if shift > 0 else f"{name} << {-shift}"
            return text if mask == reach else f"({text}) & {number(mask)}" if shift else f"{name} & {number(mask)}"
    if len(names) == 2:
        for high, low in (names, names[::-1]):
            for step in range(1, 17):
                for shift in range(0, 17):
                    def bit(at):
                        held = set()
                        if 0 <= at < inputs[low]:
                            held.add((low, at))
                        if 0 <= at - step < inputs[high]:
                            held.add((high, at - step))
                        return frozenset(held)
                    source = [bit(at + shift) for at in range(width)]
                    if matches(source) is None or any(source[at] - target[at] for at in range(width) if target[at]):
                        continue
                    if any(source[at] and not target[at] for at in range(width)):
                        continue
                    # (the high value's bits that reach the window only, where it has others past it)
                    used = sum(1 << at for at in range(inputs[high]) if shift <= at + step < shift + width)
                    high_text = high if used == (1 << inputs[high]) - 1 else f"({high} & {number(used)})"
                    text = f"({high_text} << {step}) | {low}"
                    return f"({text}) >> {shift}" if shift else text
    return None


def rewrite_run(lines, start, end, depth, declared):
    """The lines of the run lines[start:end] written as the windows of what it leaves; None where it cannot be."""
    widths = {name: width for name, width in declared.items() if not isinstance(width, dict)}
    widths["[]"] = declared.get("[]", {})
    inputs, assigned, order = {}, [], []
    at = start
    while at < end:
        target, expression, count = statements(lines, at, depth)
        names = set(re.findall(r"\b[A-Za-z_]\w*\b", expression)) - {target}
        for name in names | {target}:
            if name in widths and name not in inputs:
                inputs[name] = [frozenset({(name, bit)}) for bit in range(widths[name])]
        if target not in widths:
            return None
        try:
            value = parse(expression, widths, inputs)
        except Unknown:
            return None
        inputs[target] = value[:widths[target]]
        if target not in assigned:
            assigned.append(target)
        at += count
    starting = {name: widths[name] for name in widths if name != "[]"}
    starting.update({name: width for name, width in widths["[]"].items()})
    live = [name for name in assigned if read_after(lines, end, depth, name)]
    if CARRY in live or CARRY not in assigned:
        return None
    out = {}
    for name in live:
        text = window(inputs[name], widths[name], {**starting, **{f"{array}[0]": width for array, width
                                                                    in widths["[]"].items()}})
        if text is None:
            return None
        out[name] = text
    # (each value set after the ones that read the value it had at the run's start)
    written, pending = [], list(out)
    while pending:
        ready = [name for name in pending if not any(re.search(rf"\b{name}\b", out[other]) for other in pending
                                                       if other != name)]
        if not ready:
            return None
        written.append(ready[0])
        pending.remove(ready[0])
    # (a value the run leaves the same as one set before it: a copy of that one)
    lines_out = []
    for at, name in enumerate(written):
        same = next((other for other in written[:at] if out[other] == out[name]), None)
        if out[name] != name:
            lines_out.append("\t" * depth + f"{name} = {same or out[name]};")
    return lines_out


def declarations_of(text):
    """{local: width} of the function 'text', and under "[]" {pointer: width of what it points at}."""
    found = {}
    arrays = {}
    for kind, names in re.findall(r"^\t((?:const )?\w+) (.*?);$", text, re.M):
        base = kind.replace("const ", "")
        for item in names.split(", "):
            name = re.match(r"\s*(\**)\s*(\w+)", item)
            if not name or base not in WIDTHS:
                continue
            if name[1] == "*":
                arrays[name[2]] = WIDTHS[base]
            elif not name[1]:
                found[name[2]] = WIDTHS[base]
    found["[]"] = arrays
    return found


def rewrite(text):
    """'text' (a function's C) with its runs that set the carry written as shifts; and how many."""
    match = screens.FUNCTION.match(text)
    if not match:
        return text, 0
    declarations, body = screens.split_body(match["body"])
    declared = declarations_of(declarations)
    lines = list(body)
    taken = 0
    at = 0
    while at < len(lines):
        depth = screens.indent(lines[at])
        start, end = at, at
        while end < len(lines) and statements(lines, end, depth):
            end += statements(lines, end, depth)[2]
        if end > start and any(re.match(rf"^\t*{CARRY} =", line) for line in lines[start:end]):
            # (the longest run first, then ones that start further on)
            new = None
            for first in range(start, end):
                if statements(lines, first, depth) is None:
                    continue
                new = rewrite_run(lines, first, end, depth, declared)
                if new is not None:
                    lines[first:end] = new
                    taken += 1
                    end = first + len(new)
                    break
        at = max(end, at + 1)
    if not taken:
        return text, 0
    # (a carry set that is not read after, and the locals the runs no longer use)
    lines = [line for at, line in enumerate(lines)
             if not (re.match(rf"^\t*{CARRY} = [^;(]*;$", line)
                     and not read_after(lines, at + 1, screens.indent(line), CARRY))]
    code = "\n".join(lines)
    for name in screens.local_names(declarations):
        if not re.search(rf"\b{name}\b", code):
            declarations = screens.drop_local(declarations, name)
    declarations, lines = screens.unused_locals(declarations, code.split("\n"))
    body = (declarations + "\n\n" if declarations else "") + "\n".join(lines) + "\n"
    head = text[:match.start("body")]
    return head + body + "}\n", taken


def apply(texts, names):
    """Writes in 'texts' ({entry: C}) the runs of memory.STATE_CARRY_RUNS' functions that set the carry as shifts; the
    number of runs each has to have taken is the setting's."""
    TAKEN.clear()
    # (by the C's names: a function written for every screen by its one name, z80/screens.py)
    entries = {screens.MERGED.get(name, (name,))[0]: entry for entry, name in names.items()}
    for function, count in sorted(memory.STATE_CARRY_RUNS.items()):
        if entries.get(function) not in texts:
            raise SystemExit(f"STATE_CARRY_RUNS: {function} is no function of the C")
        texts[entries[function]], TAKEN[function] = rewrite(texts[entries[function]])
        if TAKEN[function] != count:
            raise SystemExit(f"STATE_CARRY_RUNS: {function} has {TAKEN[function]} runs of the carry written as shifts, "
                             f"not {count}")
