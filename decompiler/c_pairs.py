"""
Name:        c_pairs.py
Description: over the written C: a long over two 16-bit values of the state as the two values (memory.C_PAIRS;
             off by default)
Version:     0.1.0
Created:     22-12-2026
Modified:    22-12-2026
Author:      Sebastian Toyos

The C writes such a long by its halves, the low one first (set_halves32, program_halves32). Where nothing reads it
as one value, the member is what it holds instead: {member: kind}.

"pair": two 16-bit values, member[0] (the low half) and member[1]. "set_halves32(&s->member, v)" is their two
assignments.
"low": a 16-bit value whose high half has a member of its own. "set_halves32(&s->member,
program_halves32(&s->member) | (k))" with k in the low half is "s->member |= k", and "& (~k)" is "&= ~k".

Any other use of a member listed, or a kind that does not fit, stops the pass.
"""
import re
from pathlib import Path


def stop(reason):
    raise SystemExit(f"C_PAIRS: {reason}")


def number(text):
    found = re.fullmatch(r"(0x[0-9A-Fa-f]+|\d+)u?", text)
    return int(found.group(1), 0) if found else None


def constant(value):
    return f"{value}u" if value < 10 else f"0x{value:X}u"


def pair(line, name):
    """The statement that writes the pair 'name', as two."""
    found = re.fullmatch(rf"(\t+)set_halves32\(&([\w>.-]+(?:->|\.){name}), (.+)\);", line)
    if not found:
        return None
    indent, place, value = found.groups()
    whole = number(value)
    if whole is not None:
        low, high = constant(whole & 0xFFFF), constant(whole >> 16 & 0xFFFF)
    elif re.fullmatch(r"\w+", value):    # (a variable: read twice)
        low, high = f"(uint16_t){value}", f"(uint16_t)((uint32_t){value} >> 16)"
    else:
        return None
    return [f"{indent}{place}[0] = {low};", f"{indent}{place}[1] = {high};"]


def low(line, name):
    """The statement that sets or clears bits of 'name', a long's low half."""
    found = re.fullmatch(rf"(\t+)set_halves32\(&([\w>.-]+(?:->|\.){name}), program_halves32\(&\2\) "
                         rf"(\||&) \((~?)([^()~]+)\)\);", line)
    if not found:
        return None
    indent, place, operator, inverted, value = found.groups()
    bits = number(value)
    if bits is None or bits > 0xFFFF or bool(inverted) != (operator == "&"):
        return None
    return [f"{indent}{place} {operator}= {constant(bits ^ 0xFFFF if inverted else bits)};"]


def rewrite(out_dir, members):
    """Rewrites the .c files under 'out_dir' and the declarations of the members in its headers."""
    counts = {kind: 0 for kind in ("pair", "low")}
    out_dir = Path(out_dir)
    for path in sorted(out_dir.rglob("*.c")):
        if "sound" in path.parts:
            continue
        text = path.read_bytes().decode("ascii")
        newline = "\r\n" if "\r\n" in text else "\n"
        lines = []
        for line in text.split(newline):
            new = [line]
            for name, kind in members.items():
                if not re.search(rf"(?:->|\.){name}\b", line):
                    continue
                new = {"pair": pair, "low": low}[kind](line, name) or stop(f"{path.name}: {line.strip()}")
                counts[kind] += 1
            lines += new
        if newline.join(lines) != text:
            path.write_bytes(newline.join(lines).encode("ascii"))
    for path in sorted(out_dir.glob("*.h")):
        text = old = path.read_bytes().decode("ascii")
        for name, kind in members.items():
            declared = f"{name}[2]" if kind == "pair" else name
            text = re.sub(rf"\buint32_t {name};", f"uint16_t {declared};", text)
        if text != old:
            path.write_bytes(text.encode("ascii"))
    return counts


if __name__ == "__main__":    # (py c_pairs.py DIR: a copy rewritten in place, with the profile's members)
    import sys
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
    print(rewrite(sys.argv[1], {**{f"nbg{n}_pages": "pair" for n in range(4)}, "mixer_sprite_control": "low"}))
