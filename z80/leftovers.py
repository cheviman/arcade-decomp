"""
Name:        leftovers.py
Description: the sound program's C without what the Z80's code leaves in it that the C does not need: casts of a value
             to its own type, locals only ever given numbers and never read, empty then-branches (memory.STATE_LEFTOVERS)
Version:     0.1.0
Created:     13-12-2026
Modified:    14-12-2026
Author:      Sebastian Toyos

license:BSD-3-Clause

Each kind memory.STATE_LEFTOVERS names has to take something, or the decompile stops:
- "same_type_casts": (uint8_t)screen where screen is a uint8_t local or parameter (the Z80's register was a byte
  already; the cast comes from the pair the emitter saw), and (uint8_t)*p where p points at a uint8_t, in the
  declarations too: the value without the cast.
- "unread_locals": a local that is only ever given numbers and never read (voice_size = 9u: DE loaded with the stride
  of a walk that never adds it): its lines and its declaration go.
- "empty_branches": `if (a != b) {} else S` (the Z80 jumps over a JP when the test fails) is `if (a == b) S`, for the
  comparisons ==, !=, <, >=, >, <= only.
- "nested_ifs": `if (a) { if (b) S }`, neither with an else, is `if (a && b) S` (&& evaluates b only where a holds, as
  the nested test does).
Only the C without the original's time (memory.STATE_OWN) takes it.
"""
import re

from decompiler import memory
from z80 import copies
from z80 import screens

KINDS = ("same_type_casts", "unread_locals", "empty_branches", "nested_ifs")
TEXT = re.compile(r'"|/\*|//')    # (a line with a string or a comment is left as it is)
OPPOSITE = {"==": "!=", "!=": "==", "<": ">=", ">=": "<", ">": "<=", "<=": ">"}


def same_type_casts(types, declarations, lines):
    """'lines' without casts of a local or parameter to its own type; and how many."""
    taken = 0

    def plain(found):
        nonlocal taken
        if types.get(found[2]) != found[1]:
            return found[0]
        taken += 1
        return found[2]

    def pointed(found):
        nonlocal taken
        if types.get(found[2]) not in (f"{found[1]} *", f"const {found[1]} *"):
            return found[0]
        taken += 1
        return "*" + found[2]

    def plainer(line):
        if TEXT.search(line):
            return line
        line = re.sub(r"\((u?int(?:8|16|32)_t)\)(\w+)\b(?!\s*(?:->|\.|\[|\())", plain, line)
        return re.sub(r"\((u?int(?:8|16|32)_t)\)\*(\w+)\b(?!\s*(?:->|\.|\[|\())", pointed, line)
    out = [plainer(line) for line in lines]
    declarations = "\n".join(plainer(line) for line in declarations.split("\n"))
    return declarations, out, taken


def unread_locals(types, declarations, lines):
    """'declarations' and 'lines' without the locals only ever given numbers; and how many."""
    taken = 0
    for name in screens.local_names(declarations):
        mentions = [line for line in lines if re.search(rf"\b{name}\b", line)]
        if mentions and all(re.fullmatch(rf"\t*{name} = (?:0x[0-9A-Fa-f]+|\d+)u?;", line) for line in mentions):
            lines = [line for line in lines if line not in mentions]
            declarations = screens.drop_local(declarations, name)
            taken += 1
    return declarations, lines, taken


COMPARISON = re.compile(r"(?<![<>=!-])(==|!=|<=|>=|<|>)(?![<>=])")


def empty_branches(types, declarations, lines):
    """'lines' with each empty then-branch followed by an else written as the else under the opposite test; and how
    many."""
    taken = 0
    number = 0
    out = list(lines)
    while number + 3 < len(out):
        found = re.fullmatch(r"(\t*)if \((.*)\)", out[number])
        indent = found and found[1]
        tests = found and not TEXT.search(out[number]) and COMPARISON.findall(found[2])
        if (tests and len(tests) == 1 and not re.search(r"&&|\|\||\?", found[2]) and out[number + 1] == indent + "{"
                and out[number + 2] == indent + "}" and out[number + 3] == indent + "else"):
            out[number:number + 4] = [f"{indent}if ({COMPARISON.sub(OPPOSITE[tests[0]], found[2], count=1)})"]
            taken += 1
        number += 1
    return declarations, out, taken


def operand(test):
    """'test' as an operand of &&: in parentheses where it has a lower operator (||, ?:, an assignment)."""
    return f"({test})" if re.search(r"\|\||\?|[^=!<>]=[^=]", test) else test


def nested_ifs(types, declarations, lines):
    """'lines' with each if whose only statement is an if (neither with an else) written as one if of both tests; and
    how many."""
    taken = 0
    out = list(lines)
    number = 0
    while number + 3 < len(out):
        outer = re.fullmatch(r"(\t*)if \((.*)\)", out[number])
        indent = outer and outer[1]
        inner = outer and out[number + 1] == indent + "{" and re.fullmatch(rf"{indent}\tif \((.*)\)", out[number + 2])
        end = number + 3
        while inner and end < len(out) and out[end] != indent + "}":
            end += 1
        body = out[number + 3:end] if inner else []
        if (inner and end + 1 <= len(out) and body and not TEXT.search(out[number] + out[number + 2])
                and all(line.startswith(indent + "\t\t") or line in (indent + "\t{", indent + "\t}") for line in body)
                and (body[0] == indent + "\t{") == (body[-1] == indent + "\t}")
                and sum(line in (indent + "\t{", indent + "\t}") for line in body) == (2 if body[0] == indent + "\t{" else 0)
                and (end + 1 >= len(out) or out[end + 1] != indent + "else")):
            out[number:end + 1] = ([f"{indent}if ({operand(outer[2])} && {operand(inner[1])})"]
                                   + [line[1:] for line in body])
            taken += 1
            continue
        number += 1
    return declarations, out, taken


def apply(texts, names):
    """Writes in 'texts' ({entry: C}) the sound program's functions without memory.STATE_LEFTOVERS' kinds."""
    unknown = sorted(set(memory.STATE_LEFTOVERS) - set(KINDS))
    if unknown:
        raise SystemExit(f"STATE_LEFTOVERS: {unknown[0]} is no kind of leftover ({', '.join(KINDS)})")
    taken = dict.fromkeys(memory.STATE_LEFTOVERS, 0)
    for entry, text in texts.items():
        match = screens.FUNCTION.match(text)
        if not match:
            continue
        declarations, lines = screens.split_body(match["body"])
        types = copies.types_of(match["params"], declarations)
        changed = 0
        for kind in KINDS:
            if kind in memory.STATE_LEFTOVERS:
                declarations, lines, count = globals()[kind](types, declarations, lines)
                taken[kind] += count
                changed += count
        if changed:
            texts[entry] = (text[:match.start("body")] + (declarations + "\n\n" if declarations else "")
                            + "\n".join(lines) + "\n}\n")
    for kind, count in taken.items():
        if not count:
            raise SystemExit(f"STATE_LEFTOVERS: no {kind} in the C")
