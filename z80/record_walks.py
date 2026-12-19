"""
Name:        record_walks.py
Description: the sound program's walks of a pointer over the records that follow a record (an instrument's key splits
             after its flags) written as a pointer to those records (memory.STATE_RECORD_WALKS)
Version:     0.1.0
Created:     14-12-2026
Modified:    14-12-2026
Author:      Sebastian Toyos

license:BSD-3-Clause

The Z80 walks a record of its data byte by byte with one register: the instrument's flags, then its key splits of 4
bytes, the pointer moved on by one byte before each test and by three after it:
    for (;;)
    {
        instrument++;
        if (sound->note_number <= SOUND_ROM8(address_of(instrument)))
            break;
        instrument += 3;
    }
    instrument++;
    sound->sample_or_patch = SOUND_ROM8(address_of(instrument));
With the records that follow a record typed (memory.STATE_RECORD_ARRAYS: instrument->splits), the pointer comes to the
loop's head as the instrument or three bytes into a split, so the C knows neither. Each walk memory.STATE_RECORD_WALKS
names ({function: (pointer, walker)}) is read as a pointer of its own to those records:
    split = instrument->splits;
    while (sound->note_number > split->top)
        split++;
    sound->sample_or_patch = split->sample;
It is checked: the pointer is a local pointer to a record that records follow, not moved before its one for (;;)
loop; the loop holds only its steps, one test that breaks out and the original's time (z80_block); its steps add up to
one of the records a turn, and the first test reads the first record; after the loop, in the same block (not in one
inside it), the pointer only moves and is read inside the record it is on, and nothing reads it after. Each byte read is a u8 field of the
records. Whatever is not so stops the decompile. Both C's take it (the original's time and the own state's): it runs
before own_state.finish, on each screen's copy.
"""
import re

from decompiler import memory
from decompiler import pointers
from z80 import screens

READ = r"SOUND_ROM8\(address_of\({p}\)(?: \+ (\d+)u?)?\)"
STEP = r"^(\t*){p}(?:\+\+| \+= (\d+)u?);$"
TIME = re.compile(r"^\t*z80_block\(\d+, \d+\);$")
INVERSE = {"<=": ">", "<": ">=", ">=": "<", ">": "<=", "==": "!=", "!=": "=="}


def apply(texts, names, known):
    """Rewrites in 'texts' ({entry: C}) the walks memory.STATE_RECORD_WALKS names; stops at one that is no such walk."""
    if not memory.STATE_RECORD_WALKS:
        return
    if not pointers.RECORD_ARRAYS:
        raise SystemExit("STATE_RECORD_WALKS: no records follow a record (SOUND_RECORD_ARRAYS)")
    entries = {name: entry for entry, name in names.items()}
    for function, (pointer, walker) in sorted(memory.STATE_RECORD_WALKS.items()):
        if entries.get(function) not in texts:
            raise SystemExit(f"STATE_RECORD_WALKS: {function} is no function of the C")
        texts[entries[function]] = walk(function, texts[entries[function]], pointer, walker, known)


def walk(function, text, pointer, walker, known):
    """'text' with the function's walk of 'pointer' read through 'walker'."""
    stop = f"STATE_RECORD_WALKS: {function}'s {pointer}"
    lines = text.split("\n")
    declared = [at for at, line in enumerate(lines) if re.match(rf"^\tconst struct (\w+) \*{pointer} = NULL;$", line)]
    record = re.match(r"^\tconst struct (\w+) ", lines[declared[0]])[1] if len(declared) == 1 else None
    if record is None or (record, pointers.STRUCTS.get(record)) not in pointers.RECORD_ARRAYS:
        raise SystemExit(f"{stop} is no local pointer to a record that records follow")
    member, kind = pointers.RECORD_ARRAYS[(record, pointers.STRUCTS[record])]
    size, width = pointers.STRUCTS[record], pointers.STRUCTS[kind]
    fields = {offset: name for (struct, offset), (name, kind_of) in known.fields.items()
              if struct == kind and kind_of == "u8"}
    if re.search(rf"\b{walker}\b", re.sub(r"/\*.*?\*/", "", text, flags=re.S)):
        raise SystemExit(f"STATE_RECORD_WALKS: {function} has a {walker} already")
    loops = [at for at, line in enumerate(lines) if line.strip() == "for (;;)"
             and any(re.match(STEP.format(p=pointer), body) for body in block(lines, at + 1)[1])]
    if len(loops) != 1:
        raise SystemExit(f"{stop} has no one walk (a for (;;) loop that moves it)")
    start = loops[0]
    if any(re.match(STEP.format(p=pointer), line) for line in lines[:start]):
        raise SystemExit(f"{stop} moves before its walk")
    end, body = block(lines, start + 1)
    indent = re.match(r"^\t*", lines[start])[0]

    def field(at, read):
        place = at + int(read or 0)
        if place not in fields:
            raise SystemExit(f"{stop} reads byte {place:X} of {kind}, which is no u8 field of it")
        return f"{walker}->{fields[place]}"

    def reads(line, at):
        return re.sub(READ.format(p=pointer), lambda found: field(at, found[1]), line)

    # (the loop: its steps around its one test, which breaks out)
    offset, before, after, test, kept = 0, 0, 0, None, []
    turn = iter(range(len(body)))
    for at in turn:
        line = body[at]
        step = re.match(STEP.format(p=pointer), line)
        if step:
            moved = int(step[2] or 1)
            if test is None:
                before += moved
            else:
                after += moved
                if not any(isinstance(item, tuple) for item in kept):
                    kept.append(("step",))
            continue
        if TIME.match(line):
            kept.append(line)
            continue
        condition = re.match(r"^\t*if \((.*)\)$", line)
        if condition and test is None and at + 1 < len(body) and body[at + 1].strip() == "break;":
            next(turn)
            test = condition[1]
            kept.append(("test",))
            continue
        raise SystemExit(f"{stop}'s walk does more than step and test: {line.strip()}")
    if test is None or before + after != width:
        raise SystemExit(f"{stop}'s walk moves {before + after} bytes a turn, not one {kind} ({width})")
    if not size <= before < size + width:
        raise SystemExit(f"{stop}'s walk's first test does not read its first {kind}")
    offset = before - size
    test = reads(test, offset)
    if re.search(rf"\b{pointer}\b", test):
        raise SystemExit(f"{stop}'s walk's test reads it otherwise than as a byte: {test}")
    inner = indent + "\t"
    loop = []
    for item in kept:
        if item == ("test",):
            loop += [f"{inner}if ({test})", f"{inner}\tbreak;"]
        elif item == ("step",):
            loop.append(f"{inner}{walker}++;")
        else:
            loop.append(item)
    if ("step",) not in kept:
        loop.append(f"{inner}{walker}++;")
    plain = [line for line in loop if not TIME.match(line)]
    compared = re.fullmatch(r"([\w>.\[\]-]+(?:->\w+)?) (<=|<|>=|>|==|!=) ([\w>.\[\]-]+)", test)
    if len(plain) == 3 and plain[2] == f"{inner}{walker}++;" and compared and len(loop) == 3:
        written = [f"{indent}while ({compared[1]} {INVERSE[compared[2]]} {compared[3]})", f"{inner}{walker}++;"]
    else:
        written = [f"{indent}for (;;)", f"{indent}{{"] + loop + [f"{indent}}}"]
    written = [f"{indent}{walker} = {pointer}->{member};"] + written
    # (after the loop, in its block: the pointer moves and is read inside the record it is on)
    rest, at = [], end + 1
    while at < len(lines) and lines[at].strip() and len(re.match(r"^\t*", lines[at])[0]) >= len(indent):
        line = lines[at]
        if len(re.match(r"^\t*", line)[0]) > len(indent) and re.search(rf"\b{pointer}\b", line):
            raise SystemExit(f"{stop} is moved or read in a block inside the one of its walk: {line.strip()}")
        step = re.match(STEP.format(p=pointer), line)
        if step:
            offset += int(step[2] or 1)
            if offset >= width:
                raise SystemExit(f"{stop} moves past the {kind} it is on after its walk")
        else:
            line = reads(line, offset)
            if re.search(rf"\b{pointer}\b", line):
                raise SystemExit(f"{stop} is read otherwise than as a byte after its walk: {line.strip()}")
            rest.append(line)
        at += 1
    if any(re.search(rf"\b{pointer}\b", line) and not re.match(rf"^\t*{pointer} = ", line) for line in lines[at:]):
        raise SystemExit(f"{stop} is read after its walk")
    lines[start:at] = written + rest
    lines.insert(declared[0] + 1, f"\tconst struct {kind} *{walker} = NULL;")
    return "\n".join(lines)


def block(lines, at):
    """(the line of the brace that closes the block opening at lines[at], the lines inside it)."""
    if lines[at].strip() != "{":
        raise SystemExit("STATE_RECORD_WALKS: a for (;;) with no block")
    depth = 0
    for end in range(at, len(lines)):
        depth += lines[end].count("{") - lines[end].count("}")
        if depth == 0:
            return end, lines[at + 1:end]
    raise SystemExit("STATE_RECORD_WALKS: a block that does not close")
