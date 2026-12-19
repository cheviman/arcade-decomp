"""
Name:        copies.py
Description: the sound program's C without the copies the Z80 keeps of a register across code that needs the register
             for something else (PUSH and POP, EX DE,HL), where the C's local needs no copy (memory.STATE_KEPT_COPIES)
Version:     0.1.0
Created:     13-12-2026
Modified:    13-12-2026
Author:      Sebastian Toyos

license:BSD-3-Clause

The Z80's registers are shared with every routine it calls and with every other value it computes, so the program
pushes what it needs again and pops it back:
    saved_parts_left = parts_left;
    ...
    parts_left = saved_parts_left - 1u;
A C local is no one else's: the copy and its giving back say nothing. Each copy memory.STATE_KEPT_COPIES names is checked:
it is a local set only from locals or parameters of its own type (or from that local put in a pair's high byte,
(uint32_t)channel << 8, and read back only as (uint8_t)(kept_channel >> 8)); nothing takes its address or the local's;
every other mention of it is a read after one of its sets and before the next, in the set's block or one inside it
(with no loop around where it is set more than once); and from each set to its last read the local changes only by
being given the copy back. Then the C reads the local in its place: the copy and the givings back go (the last read
may give it back one more or one less, in the copy's own block: parts_left = saved_parts_left - 1u; is parts_left--;).
A copy that is not so stops the decompile. Only the C without the original's time (memory.STATE_OWN) takes it.

memory.STATE_KEPT_COPY_CASES (step 9, r9b: (function, copy) pairs of STATE_KEPT_COPIES'): a switch's case bodies (from a
case label to its break) are paths of their own, so the local may change in one after its last read there while later
bodies read the copy (playlist_command's saved_playlist: case 0 moves the playlist on, cases 1, 2, 14 and 15 give the
copy back, which on their own paths is the local as it is). A body that falls into the next is one path with it. A pair
whose copy needs no such path, or that names no copy of STATE_KEPT_COPIES, stops the decompile.
"""
import re

from decompiler import memory
from z80 import screens


def typed(base, item):
    """The C type of one variable of a declaration or one parameter: 'struct voice ' and '*voice' -> 'struct voice *'."""
    stars = re.match(r"[\s*]*(?:const\s*\*\s*)*", item)[0].replace(" ", "")
    return base.strip() + (" " + stars if stars else "")


def types_of(params, declarations):
    """{name: C type} of a function's parameters and local declarations."""
    found = {}
    for param in params.split(", "):
        name = re.search(r"(\w+)$", param)
        if name and param != "void":
            base = param[:name.start()]
            found[name[1]] = typed(base.rstrip(" *"), base[len(base.rstrip(" *")):])
    for line in declarations.split("\n"):
        match = screens.LOCAL.match(line)
        for item in match[2].split(", ") if match else ():
            name = screens.local_name(item)
            if name:
                found[name] = typed(match[1], item)
    return found


def case_paths(lines):
    """{line number: path} of the lines inside a switch's case bodies: a body runs from its case labels to its break
    at the labels' depth plus one; one that ends otherwise falls into the next, and is one path with it."""
    paths, path, depth = {}, None, None
    for number, line in enumerate(lines):
        label = re.match(r"^(\t*)(?:case .+|default):$", line)
        if label is not None:
            if path is None or depth != len(label[1]):
                path = (number,)
            depth = len(label[1])
            continue
        if path is None:
            continue
        if line.strip() and screens.indent(line) <= depth:
            path = None    # (the switch's end)
            continue
        paths[number] = path
        if line == "\t" * (depth + 1) + "break;":
            path = None
    return paths


def fold(function, types, declarations, lines, copy):
    """'declarations' and 'lines' with 'copy' read as the local it keeps; stops where it is no such copy."""
    stop = f"STATE_KEPT_COPIES: {function}'s {copy}"
    by_case = (function, copy) in memory.STATE_KEPT_COPY_CASES
    paths = case_paths(lines) if by_case else {}
    took_path = False
    sets = [at for at, line in enumerate(lines) if re.match(rf"^\t*{copy} (?:[-+*/|&^]|<<|>>)?= ", line)]
    found = [re.match(rf"^(\t*){copy} = (?:(\w+)|\(uint32_t\)(\w+) << 8);$", lines[at]) for at in sets]
    if copy not in screens.local_names(declarations) or not sets or not all(found):
        raise SystemExit(f"{stop} is not set only from a local")
    mentions = [number for number, line in enumerate(lines) if number not in sets and re.search(rf"\b{copy}\b", line)]
    if not mentions or min(mentions) < sets[0]:
        raise SystemExit(f"{stop} is read before it is set, or never")
    # (set more than once: no loop between the first set and the last read, which could bring a read back after a
    # later set)
    if len(sets) > 1 and any(re.match(r"^\t*(?:do|while \(.*\)|for \(.*\)|\} while \(.*\);)$", line)
                             for line in lines[sets[0]:max(mentions) + 1]):
        raise SystemExit(f"{stop} is set more than once around a loop")
    dropped = set()
    renamed = {}
    for index, at in enumerate(sets):
        upto = sets[index + 1] if index + 1 < len(sets) else len(lines)
        reads = [number for number in mentions if at < number < upto]
        if not reads:
            raise SystemExit(f"{stop} is never read after one of its sets")
        depth, local, high = len(found[index][1]), found[index][2] or found[index][3], bool(found[index][3])
        if local not in types or not high and types[local] != types[copy]:
            raise SystemExit(f"{stop} is not set from a local of its type")
        if re.search(rf"&{copy}\b|&{local}\b|\b{copy}(?:\+\+|--)|(?:\+\+|--){copy}\b", "\n".join(lines)):
            raise SystemExit(f"{stop} or {local} has its address taken or is stepped")
        read = rf"\(uint8_t\)\({copy} >> 8\)" if high else rf"\b{copy}\b"
        last = max(reads)
        for number in reads:
            if re.search(rf"\b{copy}\b", re.sub(read, "", lines[number])):
                raise SystemExit(f"{stop} is read before it is set, or not as {local}")
        for number in range(at + 1, last + 1):
            if lines[number].strip() and screens.indent(lines[number]) < depth:
                raise SystemExit(f"{stop} is read outside the block it is set in")
        back = re.compile(rf"^\t*{local} = {read};$")
        # (the last read may give it back one more or one less, where it is in the copy's own block)
        stepped = re.match(rf"^(\t*){local} = {read} ([-+]) 1u?;$", lines[last])
        if stepped and len(stepped[1]) == depth:
            renamed[last] = f"{stepped[1]}{local}{stepped[2] * 2};"
        for number in range(at + 1, last + 1):
            line = lines[number]
            if number in renamed:
                continue
            if back.match(line):
                dropped.add(number)
                continue
            if re.search(rf"^\t*{local} (?:[-+*/|&^]|<<|>>)?= |\b{local}(?:\+\+|--)|(?:\+\+|--){local}\b", line):
                # (STATE_KEPT_COPY_CASES: a change in a case body after its last read there, the later reads in
                # other bodies)
                if by_case and number in paths and not any(paths.get(later) in (paths[number], None)
                                                           for later in reads if later > number):
                    took_path = True
                    renamed[number] = re.sub(read, local, line)
                    continue
                raise SystemExit(f"{stop}: {local} changes while it is kept: {line.strip()}")
            renamed[number] = re.sub(read, local, line)
    if by_case and not took_path:
        raise SystemExit(f"STATE_KEPT_COPY_CASES: {function}'s {copy} needs no case of a switch as a path of its own")
    out = [renamed.get(number, line) for number, line in enumerate(lines) if number not in sets and number not in dropped]
    return screens.drop_local(declarations, copy), out


def apply(texts, names):
    """Writes in 'texts' ({entry: C}) memory.STATE_KEPT_COPIES' copies as the locals they keep."""
    entries = {screens.MERGED.get(name, (name,))[0]: entry for entry, name in names.items()}
    for function, copy in sorted(memory.STATE_KEPT_COPY_CASES):
        if copy not in memory.STATE_KEPT_COPIES.get(function, ()):
            raise SystemExit(f"STATE_KEPT_COPY_CASES: {function}'s {copy} is no copy of STATE_KEPT_COPIES")
    for function, copies in sorted(memory.STATE_KEPT_COPIES.items()):
        if entries.get(function) not in texts:
            raise SystemExit(f"STATE_KEPT_COPIES: {function} is no function of the C")
        text = texts[entries[function]]
        match = screens.FUNCTION.match(text)
        declarations, lines = screens.split_body(match["body"])
        types = types_of(match["params"], declarations)
        for copy in copies:
            declarations, lines = fold(function, types, declarations, lines, copy)
        texts[entries[function]] = (text[:match.start("body")] + (declarations + "\n\n" if declarations else "")
                                    + "\n".join(lines) + "\n}\n")
