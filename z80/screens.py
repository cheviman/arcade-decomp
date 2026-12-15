"""
Name:        screens.py
Description: the sound program's C with one function for every screen where the original has a copy of it for each
             (memory.STATE_SCREEN_TWINS), and the state's variables of each screen as a record of an array
             (memory.STATE_SCREEN_MEMBERS)
Version:     0.1.0
Created:     13-12-2026
Modified:    13-12-2026
Author:      Sebastian Toyos

license:BSD-3-Clause

OutRunners' sound program plays two screens' music and engines, and has every routine of a screen twice: the one of
screen 1 reads screen 1's variables (screen_1_midi_read, sound_screens[0]), the one of screen 2 the same code with
screen 2's, a few constants apart (the parts of screen 2 start at part 13, its voices have flags bit 3, its notes play on
the left). The C without the original's time (memory.STATE_OWN) writes each such pair as one function that takes the
screen as a number: its code is the two copies' where they are the same, and where they differ a value of the screen's
number, or the code of one screen under "if (screen == n)". Nothing is guessed: two copies that differ in some way the
rules here do not take stop the decompile, with the lines; what they cannot take, the game's profile writes
(memory.STATE_SCREEN_LINES), each line pair found once.

The rules, on the two copies' lines after the same tidying (single statements of an if, an else, a loop braced; a pointer
that only ever holds one record of an array, &sound_screens[0], written as that record where the C reads through it):
- two numbers in the same place: a value of screen (0 and 1: screen; 0 and 13: 0xDu * screen; 0x40 and 0x80:
  0x40u << screen; 0x40 and 0x48: 0x40u | (screen << 3); else a + d * screen);
- a call of one twin in one copy and of the other twin in the other: the call of the function both make, with screen;
- a bit tested for 0 in one copy and for 1 in the other ((E >> k) & 1u): tested against screen;
- lines that only one copy has: under if (screen == n), as that copy has them;
- a local that holds only the screen's number (screen = 0u in one copy, 1u in the other) is screen.
"""
import re

from decompiler import memory
from decompiler.emit import comment_lines

PARAMETER = "screen"
RENAMED = set()    # the state's members written as a record of memory.STATE_SCREEN_MEMBERS' array
MERGED = {}    # name of screen 1's function -> (the name of the one function, whether it takes the screen)
CONTROL = re.compile(r"^(\t*)(if \(.*\)|else if \(.*\)|else|for \(.*\)|while \(.*\))$")
NUMBER = re.compile(r"(?:0x[0-9A-Fa-f]+|\d+)u?\Z")
NUMBER_IN_LINE = re.compile(r"\b(?:0x[0-9A-Fa-f]+|\d+)u?\b")
TOKEN = re.compile(r"0x[0-9A-Fa-f]+u?|\d+u?|[A-Za-z_]\w*|->|<<|>>|[<>=!&|+\-*/]=|&&|\|\||\+\+|--|\s+|.")


def number(value):
    """A number as the C writes it: 4u, 0x20u."""
    return f"{value}u" if value < 10 else f"0x{value:X}u"


def indent(line):
    return len(line) - len(line.lstrip("\t"))


def braced(lines):
    """'lines' with the single statement of each if, else and loop in braces (the block is the lines indented under it)."""
    out, at = [], 0
    while at < len(lines):
        line = lines[at]
        out.append(line)
        at += 1
        control = CONTROL.match(line)
        if control and at < len(lines) and lines[at] != control[1] + "{":
            end = at
            while end < len(lines) and indent(lines[end]) > len(control[1]):
                end += 1
            out += [control[1] + "{"] + braced(lines[at:end]) + [control[1] + "}"]
            at = end
    return out


def unbraced(lines):
    """'lines' with the braces of a block of one plain statement under an if, an else or a loop taken out, as the C
    writes it."""
    out, at = [], 0
    while at < len(lines):
        line = lines[at]
        control = CONTROL.match(line)
        if control and lines[at + 1:at + 2] == [control[1] + "{"] and lines[at + 3:at + 4] == [control[1] + "}"] \
                and indent(lines[at + 2]) == len(control[1]) + 1 and lines[at + 2].endswith(";") \
                and not CONTROL.match(lines[at + 2]):
            out += [line, lines[at + 2]]
            at += 4
            continue
        out.append(line)
        at += 1
    return out


def held_records(lines, declarations):
    """'lines' with each pointer that only ever holds one record of an array (P = &array[2];) read through as that
    record (array[2].field for P->field)."""
    code = "\n".join(lines)
    for name in sorted(set(re.findall(r"\*(\w+) = NULL", declarations))):
        held = set(re.findall(rf"^\t*{name} = &(\w+\[\w+\]);$", code, re.M))
        if len(held) != 1 or re.search(rf"&{name}\b|\b{name} *(?:[-+]=|\+\+|--)|(?:\+\+|--){name}\b"
                                       rf"|^\t*{name} = (?!&\w+\[\w+\];$)", code, re.M):
            continue
        code = re.sub(rf"\b{name}->", f"{held.pop()}.", code)
    return code.split("\n")


def tidy(lines, declarations):
    """The tidying both copies get before they are compared (the module's comment)."""
    lines = held_records(braced(lines), declarations)
    return [line for line in lines if not re.fullmatch(r"\t*(.+) = \1;", line)]


def value(values):
    """The C of the value of the screen that is values[n] for screen n."""
    if len(set(values)) == 1:
        return number(values[0])
    first, steps = values[0], [b - a for a, b in zip(values, values[1:])]
    if len(set(steps)) != 1:
        return None
    step = steps[0]
    if values == list(range(len(values))):
        return PARAMETER
    if first == 0:
        return f"{number(step)} * {PARAMETER}" if step > 0 else None
    if len(values) == 2 and values[1] > first and values[1] % first == 0 and (values[1] // first) & (values[1] // first - 1) == 0:
        shift = (values[1] // first).bit_length() - 1
        return f"{number(first)} << {PARAMETER}" if shift == 1 else f"{number(first)} << {shift}u * {PARAMETER}"
    if step > 0 and step & (step - 1) == 0 and first & step == 0 and len(values) == 2:
        shift = step.bit_length() - 1
        return f"{number(first)} | ({PARAMETER} << {shift})"
    return f"{number(first)} {'+' if step > 0 else '-'} {number(abs(step))} * {PARAMETER}"


def tokens(line):
    return TOKEN.findall(line)


def numbers_merged(lines):
    """The line of every screen when they differ only in numbers in the same places: those as values of screen;
    None otherwise."""
    split = [tokens(line) for line in lines]
    if len({len(each) for each in split}) != 1:
        return None
    out = []
    for at, column in enumerate(zip(*split)):
        if len(set(column)) == 1:
            out.append(column[0])
            continue
        if not all(NUMBER.match(each) for each in column):
            return None
        text = value([int(each.rstrip("u"), 0) for each in column])
        if text is None:
            return None
        # (a value of more than one term is put in parentheses unless it stands alone: an argument, an index, the
        # value assigned)
        before = next((each for each in reversed(split[0][:at]) if not each.isspace()), "")
        after = next((each for each in split[0][at + 1:] if not each.isspace()), "")
        alone = before in ("(", "[", ",", "=", "return") and after in (")", "]", ",", ";")
        out.append(text if alone or " " not in text else f"({text})")
    return "".join(out)


BIT_TEST = re.compile(r"\(\(([\w\[\]\.>\-]+ >> \d+)\) & 1u\) == 0u")


def bits_merged(lines):
    """Two lines that test the same bit, for 0 in one and for 1 in the other (and differ in numbers besides): the bit
    tested against screen; None otherwise."""
    if len(lines) != 2:
        return None
    for zero, one, test in ((0, 1, "=="), (1, 0, "!=")):
        for found in BIT_TEST.finditer(lines[zero]):
            start, end = found.span()
            as_one = lines[zero][:start] + f"({found[1]}) & 1u" + lines[zero][end:]
            merged = numbers_merged([as_one, lines[one]] if zero == 0 else [lines[one], as_one])
            if merged is None:
                continue
            # (the bit's test is written where the copy that tests it for 0 has it: the same place in the merged line)
            left = merged.find(f"({found[1]}) & 1u")
            if left < 0:
                continue
            return merged[:left] + f"(({found[1]}) & 1u) {test} {PARAMETER}" + merged[left + len(f"({found[1]}) & 1u"):]
    return None


def line_merged(base, lines, written):
    """The one line for the screens' 'lines' (by the rules, or as the profile writes it); None when none takes them."""
    if len(set(lines)) == 1:
        return lines[0]
    for pair in written.get(base, ()):
        if [line.strip() for line in lines] == [pair[0].strip(), pair[1].strip()]:
            USED.add((base, pair[0]))
            return lines[0][:indent(lines[0])] + pair[2].strip()
    return numbers_merged(lines) or bits_merged(lines)


USED = set()


def guarded(lines, screen):
    """'lines', which only screen 'screen' has, under its if."""
    depth = indent(lines[0])
    return ["\t" * depth + f"if ({PARAMETER} == {number(screen)})", "\t" * depth + "{"] \
        + ["\t" + line for line in lines] + ["\t" * depth + "}"]


def bodies_merged(base, copies, written):
    """The one body of the screens' 'copies' (lists of lines); raises SystemExit with the first lines no rule takes."""
    import difflib
    one, two = copies
    out = []
    # (lines are matched with their numbers and their bit tests' sense masked: those differences the rules take)
    masked = [[re.sub(NUMBER_IN_LINE, "#", BIT_TEST.sub(r"(\1) & 1u", line)) for line in copy] for copy in copies]
    for kind, a1, a2, b1, b2 in difflib.SequenceMatcher(None, *masked, autojunk=False).get_opcodes():
        if kind in ("equal", "replace") and a2 - a1 == b2 - b1:
            for left, right in zip(one[a1:a2], two[b1:b2]):
                merged = line_merged(base, [left, right], written)
                if merged is None:
                    raise SystemExit(f"STATE_SCREEN_TWINS: {base}'s copies differ in a way no rule takes:\n"
                                     f"  screen 1: {left.strip()}\n  screen 2: {right.strip()}")
                out.append(merged)
        elif kind in ("insert", "delete") and balanced(one[a1:a2] or two[b1:b2]):
            out += guarded(one[a1:a2], 0) if kind == "delete" else guarded(two[b1:b2], 1)
        else:
            raise SystemExit(f"STATE_SCREEN_TWINS: {base}'s copies differ in a way no rule takes:\n"
                             + "".join(f"  screen 1: {line.strip()}\n" for line in one[a1:a2])
                             + "".join(f"  screen 2: {line.strip()}\n" for line in two[b1:b2]))
    return out


def balanced(lines):
    """Whole statements: as many braces opened as closed, none closed before it opens, no else at their start."""
    depth = 0
    for line in lines:
        depth += line.count("{") - line.count("}")
        if depth < 0:
            return False
    return depth == 0 and not lines[0].strip().startswith("else") and all(indent(line) >= indent(lines[0]) for line in lines)


LOCAL = re.compile(r"^(\t(?:const )?(?:struct )?\w+ )(.*);$")


def local_name(item):
    """The name of one variable of a declaration ('*const *entry = NULL': entry)."""
    found = re.match(r"[\s*]*(?:const\s*\*\s*)*(\w+) = ", item)
    return found[1] if found else None


def local_names(declarations):
    return [local_name(item) for line in declarations.split("\n") if LOCAL.match(line)
            for item in LOCAL.match(line)[2].split(", ") if local_name(item)]


def drop_local(declarations, name):
    """'declarations' without the variable 'name' (and a line of none without its line)."""
    out = []
    for line in declarations.split("\n"):
        found = LOCAL.match(line)
        if found:
            items = [item for item in found[2].split(", ") if local_name(item) != name]
            if not items:
                continue
            line = found[1] + ", ".join(items) + ";"
        out.append(line)
    return "\n".join(out)


def screen_locals(declarations, body):
    """'declarations' and 'body' without the locals that hold only the screen's number (screen = screen;): screen in
    their place."""
    code = "\n".join(body)
    for name in local_names(declarations):
        writes = re.findall(rf"^\t*{name} (?:[-+*/|&^]|<<|>>)?= .*;$|\b{name}(?:\+\+|--)|(?:\+\+|--){name}\b|&{name}\b",
                            code, re.M)
        if not writes or any(write.strip() != f"{name} = {PARAMETER};" for write in writes):
            if name == PARAMETER:
                raise SystemExit(f"STATE_SCREEN_TWINS: a local named {PARAMETER} holds more than the screen's number")
            continue
        code = re.sub(rf"^\t*{name} = {PARAMETER};\n", "", code, flags=re.M)
        code = re.sub(rf"\b{name}\b", PARAMETER, code)
        declarations = drop_local(declarations, name)
    return declarations, code.split("\n")


def unused_locals(declarations, body):
    """'declarations' and 'body' without the locals the body only sets (to a record's address or a number)."""
    code = "\n".join(body)
    for name in local_names(declarations):
        setting = rf"^\t*{name} = (?:&\w+\[\w+\]|\w+);\n"
        if re.search(rf"\b{name}\b", re.sub(setting, "", code + "\n", flags=re.M)):
            continue
        code = re.sub(setting, "", code + "\n", flags=re.M).rstrip("\n")
        declarations = drop_local(declarations, name)
    return declarations, code.split("\n")


FUNCTION = re.compile(r"\A(?P<comment>/\*.*?\*/\n)?(?P<returns>[^\n(]*?)\b(?P<name>\w+)\((?P<params>[^\n]*)\)\n\{\n"
                      r"(?P<body>.*)\}\n?\Z", re.S)


def split_body(body):
    """The local declarations at a body's start (the lines up to its first empty line) and the rest's lines."""
    head, _, rest = body.partition("\n\n")
    if rest and all(LOCAL.match(line) and " = " in line for line in head.split("\n")):
        return head, rest.rstrip("\n").split("\n")
    return "", body.rstrip("\n").split("\n")


def rename_members(texts):
    """'texts' with the state's members of each screen (memory.STATE_SCREEN_MEMBERS) as their record of its array, in
    the comments too."""
    prefixes, _, array = memory.STATE_SCREEN_MEMBERS
    for text in texts.values():
        for prefix in prefixes:
            RENAMED.update(prefix + name for name in re.findall(rf"\b{memory.STATE}->{prefix}(\w+)", text))
    for entry, text in texts.items():
        for screen, prefix in enumerate(prefixes):
            text = re.sub(rf"\b{memory.STATE}->{prefix}(\w+)", rf"{memory.STATE}->{array}[{screen}].\1", text)
            text = re.sub(rf"(?<![\w>.]){prefix}(\w+)", lambda found: f"{array}[{screen}].{found[1]}"
                          if f"{prefix}{found[1]}" in RENAMED else found[0], text)
        if text != texts[entry]:
            # (a comment the names made longer, wrapped again)
            text = re.sub(r"\A/\*(.*?)\*/", lambda found: "\n".join(comment_lines(" ".join(found[1].split()))), text,
                          flags=re.S)
        texts[entry] = text


def calls(text, screen_names, inside, takes):
    """'text' with each twin's call as the call of the one function, with 'inside' (the screen's C) first where that
    one takes the screen ('takes')."""
    suffixes = memory.STATE_SCREEN_TWINS
    for name, base in screen_names[0].items():    # (a comment's "name_screen_1 and _screen_2": the one function)
        text = re.sub(rf"\b{name}" + "".join(f",? and {re.escape(suffix)}" for suffix in suffixes[1:]) + r"\b", base, text)
    for screen, names in enumerate(screen_names):
        for name, base in names.items():
            argument = (inside if inside is not None else number(screen)) if base in takes else None
            text = re.sub(rf"\b{name}\((\)?)", lambda found: f"{base}(" + (
                f"{argument}{')' if found[1] else ', '}" if argument else found[1]), text)
            text = re.sub(rf"\b{name}\b", base, text)    # (in comments)
    return text


def merge(texts, names):
    """Writes in 'texts' ({entry: C}) the twins of each screen as one function, under screen 1's entry, and the state's
    members of each screen as their record; hands back the entries of the other screens' copies, which go."""
    RENAMED.clear()
    MERGED.clear()
    USED.clear()
    if memory.STATE_SCREEN_MEMBERS:
        rename_members(texts)
        if not RENAMED:
            raise SystemExit("STATE_SCREEN_MEMBERS: the C reaches no member of the state named for a screen")
    suffixes = memory.STATE_SCREEN_TWINS
    if not suffixes:
        return set()
    entries = {name: entry for entry, name in names.items()}
    screen_names = [{} for _ in suffixes]
    for name in sorted(entries):
        if not name.endswith(suffixes[0]) or entries[name] not in texts:
            continue
        base = name[:-len(suffixes[0])]
        if not all(base + suffix in entries and entries[base + suffix] in texts for suffix in suffixes):
            continue
        if base in entries:
            raise SystemExit(f"STATE_SCREEN_TWINS: {base} is a function of the C already")
        for screen, suffix in enumerate(suffixes):
            screen_names[screen][base + suffix] = base
    if not screen_names[0]:
        raise SystemExit("STATE_SCREEN_TWINS: no function of the C has a copy for each screen")
    gone = set()
    written = {}
    for name, base in sorted(screen_names[0].items()):
        copies = [FUNCTION.match(texts[entries[base + suffix]]) for suffix in suffixes]
        if not all(copies):
            raise SystemExit(f"STATE_SCREEN_TWINS: {base}'s copies are not functions the C writes")
        if len({copy["params"] for copy in copies}) != 1 or len({copy["returns"] for copy in copies}) != 1:
            raise SystemExit(f"STATE_SCREEN_TWINS: {base}'s copies take or hand back different things")
        if re.search(rf"\b{PARAMETER}\b", copies[0]["params"]):
            raise SystemExit(f"STATE_SCREEN_TWINS: {base} has a parameter named {PARAMETER}")
        declared, bodies = zip(*(split_body(copy["body"]) for copy in copies))
        if len(set(declared)) != 1:
            raise SystemExit(f"STATE_SCREEN_TWINS: {base}'s copies have different locals")
        # (screen 2's calls of its twins as screen 1's: the same function in both)
        bodies = [bodies[0]] + [[re.sub(rf"\b({'|'.join(map(re.escape, screen_names[screen]))})\b",
                                        lambda found: found[1][:-len(suffixes[screen])] + suffixes[0], line)
                                 for line in body] for screen, body in enumerate(bodies) if screen]
        tidied = [tidy(body, declared[0]) for body in bodies]
        body = bodies_merged(base, tidied, memory.STATE_SCREEN_LINES)
        declarations, body = screen_locals(declared[0], body)
        declarations, body = unused_locals(declarations, body)
        body = unbraced(body)
        if base not in memory.STATE_SCREEN_COMMENTS:
            raise SystemExit(f"STATE_SCREEN_COMMENTS: no comment for {base}")
        written[base] = (name, copies[0], declarations, body)
        for suffix in suffixes[1:]:
            del texts[entries[base + suffix]]
            gone.add(entries[base + suffix])
    # (a function takes the screen where its code reads it, or it calls one that takes it; the others, a copy for each
    # screen the same, take nothing more)
    twin_call = re.compile(rf"\b(\w+){re.escape(suffixes[0])}\(")
    takes = {base for base, (_, _, _, body) in written.items()
             if re.search(rf"\b{PARAMETER}\b", twin_call.sub("", "\n".join(body)))}
    while True:
        more = {base for base, (_, _, _, body) in written.items()
                if set(twin_call.findall("\n".join(body))) & takes} - takes
        if not more:
            break
        takes |= more
    for base, (name, copy, declarations, body) in written.items():
        params = copy["params"]
        if base in takes:
            params = f"uint8_t {PARAMETER}" + ("" if params == "void" else ", " + params)
        text = ("\n".join(comment_lines(memory.STATE_SCREEN_COMMENTS[base])) + "\n"
                + f"{copy['returns']}{base}({params})\n"
                + "{\n" + (declarations + "\n\n" if declarations else "") + "\n".join(body) + "\n}\n")
        texts[entries[name]] = calls(text, [screen_names[0]], PARAMETER, takes)
        MERGED[name] = (base, base in takes)
    for entry in texts:
        if names[entry] not in MERGED:
            texts[entry] = calls(texts[entry], screen_names, None, takes)
    for base, pair in sorted(set(USED) ^ {(base, pair[0]) for base, pairs in memory.STATE_SCREEN_LINES.items()
                                           for pair in pairs}):
        raise SystemExit(f"STATE_SCREEN_LINES: {base}'s copies have no line {pair.strip()}")
    for base in sorted(set(memory.STATE_SCREEN_COMMENTS) - {base for base, _ in MERGED.values()}):
        raise SystemExit(f"STATE_SCREEN_COMMENTS: {base} is no function written for every screen")
    return gone


def prototypes(lines):
    """sound.h's prototypes with each merged function's (screen first where it takes it) and none of the other screens'
    copies."""
    out = []
    for line in lines:
        for name, (base, takes) in MERGED.items():
            if takes:
                line = re.sub(rf"\b{name}\(void\);", f"{base}(uint8_t {PARAMETER});", line)
                line = re.sub(rf"\b{name}\(", f"{base}(uint8_t {PARAMETER}, ", line)
            else:
                line = re.sub(rf"\b{name}\(", f"{base}(", line)
        out.append(line)
    return out


def used():
    """The C of the state's members renamed, for own_state.declarations, which keeps the members the C uses."""
    return "".join(f" {memory.STATE}->{name}" for name in sorted(RENAMED))


def declarations(text):
    """sound.h's structures 'text' with the members of each screen as one array of a record of them."""
    if not memory.STATE_SCREEN_MEMBERS:
        return text
    prefixes, record, array = memory.STATE_SCREEN_MEMBERS
    lines = text.split("\n")
    start = lines.index(f"struct {memory.STATE}")
    end = lines.index("};", start)
    members = [[], []] if len(prefixes) == 2 else [[] for _ in prefixes]
    first = None
    kept = []
    for at in range(start, end):
        found = re.match(r"\t((?:const )?(?:struct )?\w+(?: \*)?) ?(\w+)((?:\[\w+\])*);$", lines[at])
        screen = next((n for n, prefix in enumerate(prefixes) if found and found[2].startswith(prefix)), None)
        if screen is None:
            kept.append(lines[at])
            continue
        members[screen].append((found[1], found[2][len(prefixes[screen]):], found[3]))
        if first is None:
            first = len(kept)
            kept.append(f"\tstruct {record} {array}[{len(prefixes)}];")
    if any(each != members[0] for each in members):
        raise SystemExit(f"STATE_SCREEN_MEMBERS: the screens' members are not the same: {members}")
    out = lines[:start] + [f"struct {record}", "{"] + [f"\t{kind} {name}{count};" for kind, name, count in members[0]] \
        + ["};", ""] + kept + lines[end:]
    return "\n".join(out)
