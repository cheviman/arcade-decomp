"""
Name:        high_bytes.py
Description: the sound program's C with the sums and round trips the Z80 does on a pair's high byte written as what they
             are on the 16-bit value (memory.STATE_HIGH_BYTES), and its pairs of two bytes as those bytes
             (memory.STATE_PAIR_SPLITS)
Version:     0.1.0
Created:     13-12-2026
Modified:    13-12-2026
Author:      Sebastian Toyos

license:BSD-3-Clause

The Z80 adds to a pitch's octave with LD A,H; ADD A,n; LD H,A, which the C writes byte by byte:
    pitch = (pitch & 0xFFu) | ((uint32_t)(uint8_t)((voice_note & ~0xFu) + (pitch >> 8)) << 8);
(or ((uint32_t)(uint8_t)(k + (p >> 8)) << 8) | (uint8_t)p), and where the result is kept in 16 bits (a uint16_t local
it is given to, or a (uint16_t) cast around it) that is the value plus k times 256: pitch += (voice_note & ~0xFu) << 8;.
And it takes a byte through H and back (LD H,A ... LD A,H), which the C writes (uint16_t)((uint32_t)e << 8) >> 8: that
is (uint8_t)e. A byte's sign spread into a high byte by a test (if ((int8_t)v < 0) s = 0xFFu; else s = 0u;) and
added to a 16-bit local (p += ((uint32_t)s << 8) | v;) is the signed byte added: p += (int8_t)v;. And a 16-bit local
that only ever holds a byte in its high byte (a count in B of BC: parts_left = 0x1A00u; ... parts_left >> 8) is that
byte. Each function memory.STATE_HIGH_BYTES names has as many of those as it says, or the decompile stops.
memory.STATE_PAIR_SPLITS names pairs that hold two bytes (a channel and a place in a queue, revs and a loudness) and
the names of their bytes: a local given only ((uint32_t)h << 8) | l becomes two byte locals; a parameter becomes two
byte parameters, each caller handing the two bytes it gave the pair on the line before. The pair has to be read only
as its high byte (p >> 8), its low byte ((uint8_t)p) or inside (uint8_t)(e - p), which keeps the low byte alone.
Only the C without the original's time (memory.STATE_OWN) takes it.
"""
import re

from decompiler import memory
from decompiler.emit import comment_lines
from z80 import copies
from z80 import screens

LVALUE = r"[A-Za-z_]\w*(?:(?:->|\.)\w+|\[\w+\])*"
WIDE = "(uint32_t)(uint8_t)("


def closing(text, start):
    """The index after the parenthesis that closes the one at text[start]."""
    depth = 0
    for at in range(start, len(text)):
        depth += {"(": 1, ")": -1}.get(text[at], 0)
        if depth == 0:
            return at + 1
    return None


def wrapped(expression):
    """'expression' in parentheses unless it is a name or already in its own."""
    if re.fullmatch(r"[\w\->\.\[\]]+", expression):
        return expression
    if expression.startswith("(") and closing(expression, 0) == len(expression):
        return expression
    return f"({expression})"


def sums(line, types):
    """'line' with its sums on a high byte kept in 16 bits written as sums on the value; and how many."""
    taken = 0
    at = line.find(WIDE)
    while at >= 0:
        inner_start = at + len(WIDE) - 1
        inner_end = closing(line, inner_start)
        inner = line[inner_start + 1:inner_end - 1]
        added = re.fullmatch(rf"(.+) \+ \(({LVALUE}) >> 8\)", inner)
        span = None
        if added and line[inner_end:inner_end + 6] == " << 8)" and line[at - 1] == "(":
            value, k = added[2], added[1]
            open_at, end = at - 1, inner_end + 6
            low = f"({value} & 0xFFu) | "
            if line[:open_at].endswith(low):
                span = (open_at - len(low), end)
            elif line[end:].startswith(f" | (uint8_t){value}"):
                span = (open_at, end + len(f" | (uint8_t){value}"))
                if re.match(r"\w", line[span[1]:span[1] + 1]):
                    span = None
        if span:
            start, end = span
            assigned = re.fullmatch(rf"(\t*)(\w+) = ", line[:start])
            if assigned and line[end:] == ";" and types.get(assigned[2]) == "uint16_t":
                line = (f"{assigned[1]}{value} += {wrapped(k)} << 8;" if assigned[2] == value else
                        f"{line[:start]}{value} + ({wrapped(k)} << 8);")
                taken += 1
            elif line[:start].endswith("(uint16_t)(") and line[end:].startswith(")"):
                line = f"{line[:start]}{value} + ({wrapped(k)} << 8){line[end:]}"
                taken += 1
        at = line.find(WIDE, at + 1)
    return line, taken


def round_trips(line):
    """'line' with its bytes taken through a high byte and back written as the bytes; and how many."""
    taken = 0
    head = "(uint16_t)((uint32_t)"
    at = line.find(head)
    while at >= 0:
        start = at + len(head)
        if line[start] == "(":
            end = closing(line, start)
            expression = line[start:end]
        else:
            found = re.match(LVALUE, line[start:])
            end, expression = start + (found.end() if found else 0), found and found[0]
        before, after = line[:at], line[end + 11:]
        # (the round trip has to be a whole operand: after "(", ",", "= " or "return ", before ")", "," or ";")
        whole = re.search(r"(?:\(|, |[^=!<>]= |\breturn )$", before) and after[:1] in (")", ",", ";")
        if expression and line[end:end + 11] == " << 8) >> 8" and whole:
            # (a cast needs no parentheses of its own: 0x7Fu - ((uint8_t)e) is 0x7Fu - (uint8_t)e)
            if (before.endswith("(") and not re.search(r"[\w\])]\($", before) and after.startswith(")")
                    and not re.match(r"[\[\.(]|->", after[1:3])):
                before, after = before[:-1], after[1:]
            line = f"{before}(uint8_t){wrapped(expression)}{after}"
            taken += 1
        at = line.find(head, at + 1)
    return line, taken


def high_locals(declarations, lines):
    """'declarations' and 'lines' with each 16-bit local that only ever holds a byte in its high byte (a count in B of
    BC: parts_left = 0x1A00u; parts_left = (uint32_t)(uint8_t)((parts_left >> 8) - 1u) << 8; parts_left >> 8 != 0u)
    a byte; and how many."""
    taken = 0
    code = "\n".join(lines)
    for name in screens.local_names(declarations):
        if not re.search(rf"^\tuint16_t (?:[^;*]*, )?{name} = ", declarations, re.M) or re.search(rf"&{name}\b", code):
            continue
        writes = [line for line in lines if re.match(rf"^\t*{name} (?:[-+*/|&^]|<<|>>)?= ", line)]
        if not writes or not all(re.match(rf"^\t*{name} = (?:0x[0-9A-F]{{1,2}}00u|\(uint32_t\).+ << 8);$", line)
                                 for line in writes):
            continue
        rest = re.sub(rf"^\t*{name} = |\(uint8_t\)\({name} >> 8\)|\b{name} >> 8\b", "", code, flags=re.M)
        if re.search(rf"\b{name}\b", rest):
            continue
        out = []
        for line in lines:
            line = re.sub(rf"\(uint8_t\)\({name} >> 8\)|\({name} >> 8\)|\b{name} >> 8\b", name, line)
            write = re.match(rf"^(\t*){name} = (?:0x([0-9A-F]{{1,2}})00u|\(uint32_t\)(.+) << 8);$", line)
            if write:
                value = f"0x{write[2]}u" if write[2] else write[3]
                if value in (f"(uint8_t)({name} - 1u)", f"(uint8_t)({name} + 1u)"):
                    line = f"{write[1]}{name}{value[-5] * 2};"
                else:
                    line = f"{write[1]}{name} = {value};"
            out.append(line)
        lines = out
        found = re.search(rf"\b{name} = (\w+)", declarations)
        declarations = screens.drop_local(declarations, name).rstrip("\n") + f"\n\tuint8_t {name} = {found[1]};"
        code = "\n".join(lines)
        taken += 1
    return declarations, lines, taken


def sign_extensions(types, declarations, lines):
    """'declarations' and 'lines' with a byte's sign spread into a high byte by a test (if ((int8_t)v < 0) s = 0xFFu;
    else s = 0u;) and added to a 16-bit local (p += ((uint32_t)s << 8) | v;) written as the signed byte added
    (p += (int8_t)v;); and how many."""
    taken = 0
    lines = list(lines)
    for number in range(len(lines) - 3):
        found = None not in lines[number:number + 4] and re.fullmatch(r"(\t*)if \(\(int8_t\)(\w+) < 0\)", lines[number])
        if not found:
            continue
        indent, value = found[1], found[2]
        sign = re.fullmatch(rf"{indent}\t(\w+) = 0xFFu;", lines[number + 1])
        if not sign or lines[number + 2] != f"{indent}else" or lines[number + 3] != f"{indent}\t{sign[1]} = 0u;":
            continue
        name = sign[1]
        uses = [at for at, line in enumerate(lines) if line is not None and re.search(rf"\b{name}\b", line) and not
                number <= at <= number + 3]
        added = [re.fullmatch(rf"(\t*)(\w+) \+= \(\(uint32_t\){name} << 8\) \| {value};", lines[at]) for at in uses]
        if (len(uses) != 1 or not added[0] or types.get(added[0][2]) != "uint16_t" or types.get(value) != "uint8_t"
                or types.get(name) != "uint8_t"):
            continue
        lines[uses[0]] = f"{added[0][1]}{added[0][2]} += (int8_t){value};"
        lines[number:number + 4] = [None] * 4
        declarations = screens.drop_local(declarations, name)
        taken += 1
    return declarations, [line for line in lines if line is not None], taken


def pair_reads(function, lines, pair, high, low):
    """'lines' with the reads of the pair 'pair' written as its bytes 'high' and 'low'; stops at any other read."""
    out = []
    for line in lines:
        line = re.sub(rf"\(uint8_t\)\({pair} >> 8\)|\({pair} >> 8\)|\b{pair} >> 8\b", high, line)
        line = re.sub(rf"\(uint8_t\){pair}\b", low, line)
        # ((uint8_t)(e - pair) keeps the difference's low byte, which the pair's high byte does not reach)
        line = re.sub(rf"(\(uint8_t\)\([^;]*? [-+] ){pair}\)", rf"\g<1>{low})", line)
        if re.search(rf"\b{pair}\b", line) and not re.match(rf"\t*{pair} = ", line):
            raise SystemExit(f"STATE_PAIR_SPLITS: {function} reads {pair} otherwise than as its two bytes: {line.strip()}")
        out.append(line)
    return out


def bytes_given(function, line, pair):
    """(indent, high, low) of a line `pair = ((uint32_t)high << 8) | low;`; stops where it is not one."""
    found = re.fullmatch(rf"(\t*){pair} = \((.+) << 8\) \| (.+);", line)
    parts = found and [re.sub(r"^\(uint32_t\)", "", found[2]), found[3]]
    if parts and parts[0].startswith("(") and closing(parts[0], 0) == len(parts[0]):
        parts[0] = parts[0][1:-1]
    if not parts or any(part.count("(") != part.count(")") for part in parts):
        raise SystemExit(f"STATE_PAIR_SPLITS: {function}'s {pair} is not given only (high << 8) | low: {line.strip()}")
    return found[1], parts[0], parts[1]


def split_local(function, declarations, lines, pair, high, low):
    """'declarations' and 'lines' with the local 'pair' as two byte locals."""
    if set(screens.local_names(declarations)) & {high, low}:
        raise SystemExit(f"STATE_PAIR_SPLITS: {function} has a local named {high} or {low} already")
    out = []
    for line in lines:
        if re.match(rf"\t*{pair} (?:[-+*/|&^]|<<|>>)?= ", line):
            indent, high_value, low_value = bytes_given(function, line, pair)
            out += [f"{indent}{high} = {high_value};", f"{indent}{low} = {low_value};"]
        else:
            out.append(line)
    declarations = screens.drop_local(declarations, pair).rstrip("\n") + f"\n\tuint8_t {high} = 0, {low} = 0;"
    return declarations, pair_reads(function, out, pair, high, low)


def split_parameter(function, text, pair, high, low, comment):
    """The function 'text' taking the 16-bit parameter 'pair' as two bytes, with 'comment'."""
    match = screens.FUNCTION.match(text)
    params = match["params"].split(", ")
    if f"uint16_t {pair}" not in params:
        raise SystemExit(f"STATE_PAIR_SPLITS: {function} has no parameter uint16_t {pair}")
    params[params.index(f"uint16_t {pair}")] = f"uint8_t {high}, uint8_t {low}"
    declarations, lines = screens.split_body(match["body"])
    lines = pair_reads(function, lines, pair, high, low)
    # (a local that held the high byte is the parameter now: given only that, once)
    for name in (high, low):
        if name in screens.local_names(declarations):
            sets = [line for line in lines if re.match(rf"\t*{name} (?:[-+*/|&^]|<<|>>)?= ", line)]
            if sets != [line for line in lines if re.fullmatch(rf"\t*{name} = {name};", line)] or len(sets) != 1:
                raise SystemExit(f"STATE_PAIR_SPLITS: {function}'s local {name} holds more than the pair's byte")
            lines = [line for line in lines if line not in sets]
            declarations = screens.drop_local(declarations, name)
    return ("\n".join(comment_lines(comment)) + "\n" + f"{match['returns']}{function}({', '.join(params)})\n{{\n"
            + (declarations + "\n\n" if declarations else "") + "\n".join(lines) + "\n}\n")


def split_calls(function, text, called, position):
    """'text' with each call of 'called' handing the two bytes of the pair it gave a local just before."""
    match = screens.FUNCTION.match(text)
    declarations, lines = screens.split_body(match["body"])
    out = list(lines)
    for number, line in enumerate(lines):
        found = re.search(rf"\b{called}\((.*)\);$", line)
        if not found:
            continue
        arguments = found[1].split(", ")
        pair = arguments[position] if len(arguments) > position else ""
        mentions = [at for at, other in enumerate(lines) if re.search(rf"\b{re.escape(pair)}\b", other)]
        if (not re.fullmatch(r"\w+", pair) or pair not in screens.local_names(declarations)
                or mentions != [number - 1, number]):
            raise SystemExit(f"STATE_PAIR_SPLITS: {function}'s call of {called} does not hand it a local given the pair "
                             f"just before")
        _, high_value, low_value = bytes_given(function, lines[number - 1], pair)
        arguments[position:position + 1] = [high_value, low_value]
        out[number - 1] = None
        out[number] = line[:found.start(1)] + ", ".join(arguments) + line[found.end(1):]
        declarations = screens.drop_local(declarations, pair)
    return (text[:match.start("body")] + (declarations + "\n\n" if declarations else "")
            + "\n".join(line for line in out if line is not None) + "\n}\n")


def pair_splits(texts, entries):
    """Writes in 'texts' memory.STATE_PAIR_SPLITS' pairs as their two bytes."""
    for function, (pair, high, low, comment) in sorted(memory.STATE_PAIR_SPLITS.items()):
        if entries.get(function) not in texts:
            raise SystemExit(f"STATE_PAIR_SPLITS: {function} is no function of the C")
        text = texts[entries[function]]
        match = screens.FUNCTION.match(text)
        if comment is None:
            declarations, lines = screens.split_body(match["body"])
            if pair not in screens.local_names(declarations):
                raise SystemExit(f"STATE_PAIR_SPLITS: {function} has no local {pair}")
            declarations, lines = split_local(function, declarations, lines, pair, high, low)
            texts[entries[function]] = (text[:match.start("body")] + declarations + "\n\n" + "\n".join(lines)
                                        + "\n}\n")
            continue
        texts[entries[function]] = split_parameter(function, text, pair, high, low, comment)
        position = match["params"].split(", ").index(f"uint16_t {pair}")
        for entry, other in texts.items():
            name = screens.FUNCTION.match(other)["name"]
            if name != function and re.search(rf"\b{function}\(", other.split("*/", 1)[-1]):
                texts[entry] = split_calls(name, other, function, position)


def prototypes(lines):
    """sound.h's prototypes with memory.STATE_PAIR_SPLITS' parameters as their two bytes."""
    out = []
    for line in lines:
        for function, (pair, high, low, comment) in memory.STATE_PAIR_SPLITS.items():
            if comment is not None and re.match(rf"\w[\w ]* \*?{function}\(", line):
                line = line.replace(f"uint16_t {pair}", f"uint8_t {high}, uint8_t {low}")
        out.append(line)
    return out


def apply(texts, names):
    """Writes in 'texts' ({entry: C}) the sums and round trips on high bytes of memory.STATE_HIGH_BYTES' functions."""
    entries = {screens.MERGED.get(name, (name,))[0]: entry for entry, name in names.items()}
    pair_splits(texts, entries)
    for function, count in sorted(memory.STATE_HIGH_BYTES.items()):
        if entries.get(function) not in texts:
            raise SystemExit(f"STATE_HIGH_BYTES: {function} is no function of the C")
        text = texts[entries[function]]
        match = screens.FUNCTION.match(text)
        declarations, lines = screens.split_body(match["body"])
        types = copies.types_of(match["params"], declarations)
        taken = 0
        for number, line in enumerate(lines):
            line, added = sums(line, types)
            line, trips = round_trips(line)
            lines[number] = line
            taken += added + trips
        declarations, lines, held = high_locals(declarations, lines)
        declarations, lines, signs = sign_extensions(types, declarations, lines)
        taken += held + signs
        if taken != count:
            raise SystemExit(f"STATE_HIGH_BYTES: {function} has {taken} sums, round trips or locals on a high byte, not "
                             f"{count}")
        texts[entries[function]] = (text[:match.start("body")] + (declarations + "\n\n" if declarations else "")
                                    + "\n".join(lines) + "\n}\n")
