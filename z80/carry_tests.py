"""
Name:        carry_tests.py
Description: the sound program's C without the Z80's carry where a shift's carry is a bit tested once: a named
             condition (memory.STATE_CARRY_TESTS)
Version:     0.1.0
Created:     15-12-2026
Modified:    15-12-2026
Author:      Sebastian Toyos

license:BSD-3-Clause

The Z80 tests a byte's low bit by shifting it out into the carry (SRL B; JR C), so the C writes the carry and the
shift and then tests the carry:
    carry = bend_sign & 1u;
    bend_sign = bend_sign >> 1;
    if (carry == 0u)
    {
        bend_sign--;
z80/carries.py leaves such a run, as its carry is read after it. Here the bit is a condition with the setting's name,
set from the value before the shift: where the value was last written earlier in the same block, with nothing writing
it since, right after that write, and an earlier test of the same bit there ("if ((bend_sign & 1u) == 0u)", OutRunners'
play_midi_message tests bend up first for the bend's sign) reads the condition too; else in the carry's place. A
decrement of the value as the test's first statement is the shift's minus the condition (the condition is 0 or 1):
    bend_down = (bend_sign & 1u) == 0u;
    ...
    if (bend_down)
    ...
    bend_sign = (bend_sign >> 1) - bend_down;
    if (bend_down)
    {
The condition is a byte of the function's (uint8_t, as the rest of the sound C's locals: no bool), the carry's
declaration goes when nothing else names it. Refused: a function of the setting with no such run, a carry the C reads
again, a name the function has already. The C without the original's time only (memory.STATE_OWN).
"""
import re

from decompiler import memory
from z80 import screens

TAKEN = {}    # function -> the condition's name


def stop(function, reason):
    raise SystemExit(f"STATE_CARRY_TESTS: {function}: {reason}")


def writes(line, value):
    """Whether a line of C writes the variable 'value'."""
    return re.search(rf"(?:^|[^.>\w]){value}\s*(?:[-+*/&|^]|<<|>>)?=(?!=)|\b{value}(?:\+\+|--)|(?:\+\+|--){value}\b|"
                     rf"&{value}\b", line) is not None


def rewrite(text, function, name):
    """'text' (the function's C) with its carry tested after a shift as the condition 'name'."""
    match = screens.FUNCTION.match(text)
    if not match:
        stop(function, "no function's C")
    if re.search(rf"\b{name}\b", text):
        stop(function, f"the function names {name} already")
    declarations, body = screens.split_body(match["body"])
    lines = list(body)
    found = None
    for at in range(len(lines) - 2):
        carry = re.fullmatch(r"(\t+)carry = (\w+) & 1u;", lines[at])
        if carry and lines[at + 1] == f"{carry[1]}{carry[2]} = {carry[2]} >> 1;" \
                and lines[at + 2] == f"{carry[1]}if (carry == 0u)":
            found = at, carry[1], carry[2]
            break
    if found is None:
        stop(function, "no carry of a shift tested after it")
    at, indent, value = found
    again = next((line for place, line in enumerate(lines) if re.search(r"\bcarry\b", line) and place not in (at, at + 2)),
                 None)
    if again is not None:
        stop(function, f"the carry is read again: {again.strip()}")
    condition = f"{indent}{name} = ({value} & 1u) == 0u;"
    lines[at + 2] = f"{indent}if ({name})"
    if lines[at + 3] == f"{indent}{{" and lines[at + 4] == f"{indent}\t{value}--;":
        lines[at + 1] = f"{indent}{value} = ({value} >> 1) - {name};"
        del lines[at + 4]
    # (the value's last write before, in the same block with nothing writing it since: the condition goes after it)
    earlier = None
    for place in range(at - 1, -1, -1):
        if screens.indent(lines[place]) < len(indent) and lines[place].strip():
            break
        if writes(lines[place], value):
            if screens.indent(lines[place]) == len(indent) and re.fullmatch(rf"\t+{value} = [^;]*;", lines[place]):
                earlier = place
            break
    if earlier is None:
        lines[at] = condition
    else:
        del lines[at]
        test = f"if (({value} & 1u) == 0u)"
        for place in range(earlier + 1, at):
            if lines[place].strip() == test:
                lines[place] = lines[place].replace(test, f"if ({name})")
        lines.insert(earlier + 1, condition)
    code = "\n".join(lines)
    if not re.search(r"\bcarry\b", code):
        declarations = screens.drop_local(declarations, "carry")
    declarations = declare(declarations, name, function)
    head = text[:match.start("body")]
    return head + declarations + "\n\n" + code + "\n}\n"


def declare(declarations, name, function):
    """'declarations' with 'name' (a byte, 0) among the uint8_t locals, in their order of names."""
    out, done = [], False
    for line in declarations.split("\n"):
        found = re.fullmatch(r"(\tuint8_t )(.*);", line)
        if found and not done:
            items = found[2].split(", ") + [f"{name} = 0"]
            items.sort(key=lambda item: screens.local_name(item) or item)
            line = found[1] + ", ".join(items) + ";"
            done = True
        out.append(line)
    if not done:
        stop(function, "no uint8_t locals to declare the condition with")
    return "\n".join(out)


def apply(texts, names):
    """Writes in 'texts' ({entry: C}) the carry tested after a shift of each function of memory.STATE_CARRY_TESTS
    ({function: the condition's name}) as that condition."""
    TAKEN.clear()
    entries = {screens.MERGED.get(name, (name,))[0]: entry for entry, name in names.items()}
    for function, name in sorted(memory.STATE_CARRY_TESTS.items()):
        if entries.get(function) not in texts:
            raise SystemExit(f"STATE_CARRY_TESTS: {function} is no function of the C")
        if not re.fullmatch(r"[a-z_]\w*", name):
            stop(function, f"{name!r} is no name of a variable")
        texts[entries[function]] = rewrite(texts[entries[function]], function, name)
        TAKEN[function] = name
