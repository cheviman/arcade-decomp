"""
Name:        handbacks.py
Description: the sound program's routines that hand one byte back twice, in A and in a pair's low byte (LD L,A), written
             as functions that return that byte (memory.STATE_BYTE_HANDBACKS)
Version:     0.1.0
Created:     13-12-2026
Modified:    13-12-2026
Author:      Sebastian Toyos

license:BSD-3-Clause

read_midi_byte leaves the queue's byte in A and in L, and its callers read whichever register suits the next
instruction, so the C has it hand the byte back through two pointers, the pair's keeping its high byte:
    *p_midi_byte_copy = (*p_midi_byte_copy & 0xFF00u) | midi_byte_copy;
    *p_midi_byte = midi_byte;
with midi_byte_copy = midi_byte. Each function memory.STATE_BYTE_HANDBACKS names, with its pair's and its byte's
pointers, returns the byte instead. Each call of it is a statement read_midi_byte(screen, &pair, &byte); of locals: a
local that is mentioned only there goes; the pair's local, which callers read only as its low byte ((uint8_t)pair; it is
given whole values elsewhere), becomes a byte; and the call is
    byte = read_midi_byte(screen);        (and pair = byte; where the pair's local is read too)
    pair = read_midi_byte(screen);        (where only the pair's local is read)
A local that serves only to take one call's byte to the next line (pair = read_midi_byte(screen); then
first_data_byte = pair;) goes too: first_data_byte = read_midi_byte(screen);. A function or a call not so stops the
decompile. Only the C without the original's time (memory.STATE_OWN) takes it.

memory.STATE_POINTER_HANDBACKS names routines that hand values back through pointers the C can do without: a pointer
that is given back a parameter the function never changes (or only steps forward and back: p++; ... p--; with p[n]
read in between, which becomes p[n + 1]), the caller passing the same local for both (struct voice **p_voice:
*p_voice = voice;); a pair's pointer whose high byte comes back as it went in, the caller reading nothing else of it:
    uint16_t voices_left = (uint16_t)*p_voices_left;  count_left = (uint8_t)(voices_left >> 8);  ...
    voices_left = ((uint32_t)count_left << 8) | low;  *p_voices_left = voices_left;
The first goes; the second becomes the parameter uint8_t count_left, and a local that only gave the low byte goes with
it (where what it was given calls nothing); and one pointer given back a parameter that changes, in a function that
returns nothing, which becomes its return value. Each call has to hand the same local and its own address (x =
f(...); for the returned one), or a pair given (uint32_t)n << 8 on the line before and read back n = (uint8_t)(pair >>
8); on the line after: the call hands n.
"""
import re

from decompiler import memory
from decompiler.emit import comment_lines
from z80 import screens


def callee(function, text, pair, byte):
    """The text of 'function' returning the byte instead of handing it back through 'pair' and 'byte'."""
    stop = f"STATE_BYTE_HANDBACKS: {function}"
    match = screens.FUNCTION.match(text)
    params = match["params"].split(", ")
    if match["returns"].strip() != "void" or f"uint16_t *{pair}" not in params or f"uint8_t *{byte}" not in params:
        raise SystemExit(f"{stop} does not hand back its byte through uint16_t *{pair} and uint8_t *{byte}")
    declarations, lines = screens.split_body(match["body"])
    ends = (re.match(rf"^\t\*{pair} = \(\*{pair} & 0xFF00u\) \| (\w+);$", lines[-2] if len(lines) > 1 else ""),
            re.match(rf"^\t\*{byte} = (\w+);$", lines[-1]))
    copy = ends[0] and ends[0][1]
    held = ends[1] and ends[1][1]
    sets = [line for line in lines if re.match(rf"^\t*{copy} (?:[-+*/|&^]|<<|>>)?= ", line)] if copy else []
    if not all(ends) or sets != [f"\t{copy} = {held};"] or copy not in screens.local_names(declarations) or any(
            re.search(rf"\b(?:{pair}|{byte})\b", line) for line in lines[:-2]):
        raise SystemExit(f"{stop} does not end by handing back one byte in both")
    lines = [line for line in lines[:-2] if line != f"\t{copy} = {held};"] + [f"\treturn {held};"]
    declarations = screens.drop_local(declarations, copy)
    params = ", ".join(param for param in params if param not in (f"uint16_t *{pair}", f"uint8_t *{byte}")) or "void"
    head = text[:match.start("returns")] + "uint8_t " + match["name"] + f"({params})\n{{\n"
    return head + (declarations + "\n\n" if declarations else "") + "\n".join(lines) + "\n}\n"


def retyped(declarations, name):
    """'declarations' with the 16-bit local 'name' declared a byte."""
    found = re.search(rf"\b{name} = (\w+)", declarations)
    return screens.drop_local(declarations, name).rstrip("\n") + f"\n\tuint8_t {name} = {found[1]};"


def caller(function, text, called):
    """'text' with every call of 'called' (a function of STATE_BYTE_HANDBACKS) returning its byte."""
    stop = f"STATE_BYTE_HANDBACKS: {function}'s call of {called}"
    match = screens.FUNCTION.match(text)
    declarations, lines = screens.split_body(match["body"])
    call = re.compile(rf"^(\t*){called}\((.*?), &(\w+), &(\w+)\);$")
    calls = {number: call.match(line) for number, line in enumerate(lines) if re.search(rf"\b{called}\(", line)}
    if not all(calls.values()):
        raise SystemExit(f"{stop} is not a statement handing it two locals")
    names = screens.local_names(declarations)
    code = "\n".join(lines)
    out = list(lines)
    pairs, bytes_ = {found[3] for found in calls.values()}, {found[4] for found in calls.values()}
    for name in pairs | bytes_:
        kind = "uint16_t" if name in pairs else "uint8_t"
        if name not in names or (name in pairs) == (name in bytes_) or not re.search(
                rf"^\t{kind} (?:[^;*]*, )?{name} = ", declarations, re.M):
            raise SystemExit(f"{stop} hands it {name}, which is no local of one kind")
    alone = {name for name in pairs | bytes_ if len(re.findall(rf"\b{name}\b", code)) ==
             len(re.findall(rf"&{name}\b", code))}
    for name in pairs - alone:
        rest = re.sub(rf"\(uint8_t\){name}\b|&{name}\b|^\t*{name} = ", "", code, flags=re.M)
        if not re.search(rf"\buint16_t\b[^;]*\b{name} = ", declarations) or re.search(rf"\b{name}\b", rest):
            raise SystemExit(f"{stop}: {name} is read as more than its low byte")
        declarations = retyped(declarations, name)
        out = [re.sub(rf"\(uint8_t\){name}\b", name, line) for line in out]
    for number, found in calls.items():
        indent, arguments, pair, byte = found[1], found[2], found[3], found[4]
        value = f"{called}({arguments})"
        if byte not in alone:
            out[number] = f"{indent}{byte} = {value};" + (f"\n{indent}{pair} = {byte};" if pair not in alone else "")
        elif pair not in alone:
            out[number] = f"{indent}{pair} = {value};"
        else:
            out[number] = f"{indent}{value};"
    for name in alone:
        declarations = screens.drop_local(declarations, name)
    out = "\n".join(out).split("\n")
    # (a local that only takes a call's byte to the next line)
    for name in pairs - alone:
        taken = [number for number, line in enumerate(out) if re.match(rf"^\t*{name} = {called}\(", line)]
        mentions = [number for number, line in enumerate(out) if re.search(rf"\b{name}\b", line)]
        nexts = [re.match(rf"^(\t*)(\w+) = {name};$", out[number + 1]) for number in taken]
        if all(nexts) and len(mentions) == 2 * len(taken) and all(
                found[1] == screens.indent(out[number]) * "\t" for number, found in zip(taken, nexts)):
            for number, found in zip(taken, nexts):
                out[number] = out[number].replace(f"{name} = ", f"{found[2]} = ", 1)
                out[number + 1] = None
            out = [line for line in out if line is not None]
            declarations = screens.drop_local(declarations, name)
    return text[:match.start("body")] + (declarations + "\n\n" if declarations else "") + "\n".join(out) + "\n}\n"


def apply(texts, names):
    """Writes in 'texts' ({entry: C}) memory.STATE_BYTE_HANDBACKS' functions as returning their byte."""
    entries = {screens.MERGED.get(name, (name,))[0]: entry for entry, name in names.items()}
    for function, (pair, byte) in sorted(memory.STATE_BYTE_HANDBACKS.items()):
        if entries.get(function) not in texts:
            raise SystemExit(f"STATE_BYTE_HANDBACKS: {function} is no function of the C")
        texts[entries[function]] = callee(function, texts[entries[function]], pair, byte)
        for entry, text in texts.items():
            name = screens.FUNCTION.match(text)["name"]
            if name != function and re.search(rf"\b{function}\(", text.split("*/", 1)[-1] if text.startswith("/*")
                                              else text):
                texts[entry] = caller(name, text, function)


def stepped_back(function, lines, name):
    """'lines' without the steps of 'name' forward and back (name++; ... name--; in one block, name read in between only
    as name[n], which becomes name[n + 1])."""
    out = list(lines)
    for number, line in enumerate(lines):
        forward = re.fullmatch(rf"(\t*){name}\+\+;", line)
        back = forward and next((at for at in range(number + 1, len(lines)) if lines[at] == f"{forward[1]}{name}--;"), None)
        if back is None:
            continue
        between = lines[number + 1:back]
        if any(not other.startswith(forward[1]) or other.startswith(forward[1] + "}") or re.search(
                rf"\b{name}\b(?!\[\d+u?\])|\b(?:do|while|for)\b|^\w+:", other) for other in between):
            raise SystemExit(f"STATE_POINTER_HANDBACKS: {function} steps {name} forward and back around more than reads "
                             f"of it")
        out[number] = out[back] = None
        for at in range(number + 1, back):
            out[at] = re.sub(rf"\b{name}\[(\d+)u?\]", lambda found: f"{name}[{int(found[1]) + 1}]", lines[at])
    return [line for line in out if line is not None]


def unchanged_callee(function, text, pointers, comment):
    """The text of 'function' without the 'pointers' that hand back what they were given; and, for each pointer, the
    parameter its call hands instead (None where it goes, ('pair', the high byte's name) for a pair)."""
    stop = f"STATE_POINTER_HANDBACKS: {function}"
    match = screens.FUNCTION.match(text)
    params = match["params"].split(", ")
    declarations, lines = screens.split_body(match["body"])
    kinds = {}
    for pointer in pointers:
        param = next((param for param in params if re.fullmatch(rf"(?:const )?(?:struct )?\w+ \*+{pointer}", param)), None)
        if param is None:
            raise SystemExit(f"{stop} has no pointer {pointer}")
        writes = [number for number, line in enumerate(lines) if re.search(rf"\b{pointer}\b", line)]
        given = re.fullmatch(rf"\t\*{pointer} = (\w+);", lines[writes[-1]]) if writes else None
        if not given or len(writes) != 1:
            raise SystemExit(f"{stop}'s {pointer} is not given back once at the end")
        value = given[1]
        held = re.fullmatch(rf"\tuint16_t {value} = \(uint16_t\)\*{pointer};", next(
            (line for line in declarations.split("\n") if re.search(rf"\*{pointer}\b", line)), ""))
        typed = next((other for other in params if re.fullmatch(rf"(?:const )?(?:struct )?\w+ \*?{value}", other)), None)
        if not held and typed:
            # (a parameter given back: the same, or the one changed that the function returns)
            lines = stepped_back(function, lines[:writes[-1]] + lines[writes[-1] + 1:], value)
            if not any(re.match(rf"\t*{value} (?:[-+*/|&^]|<<|>>)?= |.*(?:\+\+|--){value}\b|.*\b{value}(?:\+\+|--)"
                                rf"|.*&{value}\b", line) for line in lines):
                kinds[pointer] = ("same", value)
            elif match["returns"].strip() == "void" and "returned" not in [kind for kind, _ in kinds.values()]:
                lines.append(f"\treturn {value};")
                kinds[pointer] = ("returned", value)
            else:
                raise SystemExit(f"{stop} hands back more than one parameter it changes")
        elif held and param == f"uint16_t *{pointer}":
            reads = [line for line in lines if re.search(rf"\b{value}\b", line) and line != f"\t*{pointer} = {value};"]
            high = re.fullmatch(rf"\t(\w+) = \(uint8_t\)\({value} >> 8\);", reads[0]) if reads else None
            name = high and high[1]
            sets = [re.fullmatch(rf"(\t*){value} = \(\(uint32_t\){name} << 8\) \| (\w+);", line) for line in reads[1:]]
            if (not high or not all(sets) or len([line for line in lines if re.match(rf"\t*{name} (?:[-+*/|&^]|<<|>>)?= ",
                                                                                   line)]) != 1):
                raise SystemExit(f"{stop}'s {pointer} does not come back with its high byte as it went in")
            lows = {found[2] for found in sets}
            lines = [line for line in lines if line not in reads]
            lines = [line for line in lines if not re.fullmatch(rf"\t\*{pointer} = {value};", line)]
            declarations = screens.drop_local(screens.drop_local(declarations, value), name)
            for low in lows:
                mentions = [line for line in lines if re.search(rf"\b{low}\b", line)]
                if all(re.fullmatch(rf"\t*{low} = [^;=]*;", line) and not re.search(r"\w\(|\+\+|--", line.split(" = ", 1)[1])
                       for line in mentions):
                    lines = [line for line in lines if line not in mentions]
                    declarations = screens.drop_local(declarations, low)
            params[params.index(param)] = f"uint8_t {name}"
            kinds[pointer] = ("pair", name)
            continue
        else:
            raise SystemExit(f"{stop}'s {pointer} gives back neither a parameter nor a pair's high byte")
        params.remove(param)
    returns = None
    for pointer, (kind, value) in kinds.items():
        if kind == "returned":
            returns = next(other for other in params if re.fullmatch(rf"(?:const )?(?:struct )?\w+ \*?{value}", other))
            returns = returns[:-len(value)]
    head = ("\n".join(comment_lines(comment)) + "\n" if comment else match["comment"] or "") + (
        returns or match["returns"]) + match["name"] + f"({', '.join(params) or 'void'})\n{{\n"
    return head + (declarations + "\n\n" if declarations else "") + "\n".join(lines) + "\n}\n", kinds, match["params"]


def unchanged_caller(function, text, called, params, kinds):
    """'text' with every call of 'called' handing what memory.STATE_POINTER_HANDBACKS leaves of its parameters."""
    stop = f"STATE_POINTER_HANDBACKS: {function}'s call of {called}"
    match = screens.FUNCTION.match(text)
    declarations, lines = screens.split_body(match["body"])
    names = screens.local_names(declarations) + [re.split(r"[ *]", param)[-1] for param in match["params"].split(", ")]
    params = params.split(", ")
    out = list(lines)
    gone = set()
    for number, line in enumerate(lines):
        found = re.fullmatch(rf"(\t*){called}\((.*)\);", line) if re.search(rf"\b{called}\(", line) else None
        if not re.search(rf"\b{called}\(", line):
            continue
        arguments = found[2].split(", ") if found else []
        taking = ""
        if len(arguments) != len(params):
            raise SystemExit(f"{stop} is not a statement handing it its {len(params)} parameters")
        for pointer, (kind, value) in kinds.items():
            at = next(at for at, param in enumerate(params) if re.search(rf"\*{pointer}$", param))
            local = arguments[at][1:] if arguments[at].startswith("&") else None
            if kind in ("same", "returned"):
                given = arguments[next(at for at, param in enumerate(params) if re.search(rf"[ *]{value}$", param))]
                if local != given or local not in names:
                    raise SystemExit(f"{stop} does not hand it {given} and its own address")
                arguments[at] = None
                taking = f"{local} = " if kind == "returned" else ""
                continue
            before = re.fullmatch(rf"{found[1]}{local} = \(uint32_t\)(\w+) << 8;", out[number - 1] or "")
            after = re.fullmatch(rf"{found[1]}(\w+) = \(uint8_t\)\({local} >> 8\);", lines[number + 1])
            if not before or not after or before[1] != after[1] or local not in screens.local_names(declarations):
                raise SystemExit(f"{stop} does not hand it a pair given a byte just before and read back just after")
            arguments[at] = before[1]
            out[number - 1] = out[number + 1] = None
            gone.add(local)
        out[number] = (f"{found[1]}{taking}{called}("
                       f"{', '.join(argument for argument in arguments if argument is not None)});")
    out = [line for line in out if line is not None]
    for name in gone:
        if re.search(rf"\b{name}\b", "\n".join(out)):
            raise SystemExit(f"{stop}: {name} is used past the call")
        declarations = screens.drop_local(declarations, name)
    return text[:match.start("body")] + (declarations + "\n\n" if declarations else "") + "\n".join(out) + "\n}\n"


UNCHANGED = {}    # function of memory.STATE_POINTER_HANDBACKS -> its prototype after the pass


def unchanged(texts, names):
    """Writes in 'texts' memory.STATE_POINTER_HANDBACKS' functions without the pointers that give back what they
    were given."""
    UNCHANGED.clear()
    entries = {screens.MERGED.get(name, (name,))[0]: entry for entry, name in names.items()}
    for function, (pointers, comment) in sorted(memory.STATE_POINTER_HANDBACKS.items()):
        if entries.get(function) not in texts:
            raise SystemExit(f"STATE_POINTER_HANDBACKS: {function} is no function of the C")
        texts[entries[function]], kinds, params = unchanged_callee(function, texts[entries[function]], pointers, comment)
        written = screens.FUNCTION.match(texts[entries[function]])
        UNCHANGED[function] = written["returns"] + function + "(" + written["params"] + ");"
        for entry, text in texts.items():
            name = screens.FUNCTION.match(text)["name"]
            if name != function and re.search(rf"\b{function}\(", text.split("*/", 1)[-1] if text.startswith("/*")
                                              else text):
                texts[entry] = unchanged_caller(name, text, function, params, kinds)


def prototypes(lines):
    """sound.h's prototypes with memory.STATE_BYTE_HANDBACKS' functions returning their byte."""
    out = []
    for line in lines:
        for function, (pair, byte) in memory.STATE_BYTE_HANDBACKS.items():
            found = re.match(rf"^void {function}\((.*)\);$", line)
            if found:
                params = [param for param in found[1].split(", ") if param not in (f"uint16_t *{pair}",
                                                                                    f"uint8_t *{byte}")]
                line = f"uint8_t {function}({', '.join(params) or 'void'});"
        for function, prototype in UNCHANGED.items():
            if re.match(rf"^\w[\w ]* \*?{function}\(.*\);$", line):
                line = prototype
        out.append(line)
    return out
