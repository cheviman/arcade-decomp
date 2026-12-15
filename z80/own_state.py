"""
Name:        own_state.py
Description: the sound program's C with a state of its own (memory.STATE_OWN): plain structures in place of the RAM the
             original shares with the game, its links as pointers inside them, and the game's requests apart
Version:     0.1.0
Created:     12-12-2026
Modified:    12-12-2026
Author:      Sebastian Toyos

license:BSD-3-Clause

The C with the original's time (--timed) keeps the original's layout, byte for byte, which is what is compared with the
reference; the game's own (SOUND_PROGRAM_TIME False) needs none of it. With memory.STATE_OWN its state has the variables
the C uses and no others, no padding and no packing, each link a pointer where the original holds an address, and the
records of memory.STATE_REQUESTS, through which the game asks for its sounds, are the runtime's (sound/requests.h).
"""
import re

from decompiler import memory
from decompiler import pointers


def number(value):
    """A number as the C writes it: 4u, 0x20u."""
    return f"{value}u" if value < 10 else f"0x{value:X}u"


def record_fill(layouts, struct, place, length):
    """The line that clears the record at 'place' (C) in place of a fill of 'length' bytes from its start; a field of
    it past them raises SystemExit."""
    past = [layouts.names[struct][offset] for offset, bits in layouts.fields[struct].items()
            if offset + bits // 8 > length and not layouts.names[struct][offset].startswith("unk_")]
    if past:
        raise SystemExit(f"SOUND_OWN_STATE: a fill of {length:X} bytes of a {struct} leaves {', '.join(past)}")
    return [f"{place} = (struct {struct}){{0}};"]


def records_fill(struct, array, first, count):
    """The lines that clear 'count' records of the array 'array' (C) from the one 'first' (its index's C)."""
    start = int(first.rstrip("u"), 0)
    return [f"for (size_t n = {number(start) if start else 0}; n < {number(start + count)}; n++)",
            f"\t{array}[n] = (struct {struct}){{0}};"]


def state_fill(end):
    """The lines that clear the state from its start to the address 'end', and the game's requests with it."""
    lines = [f"*{memory.STATE} = (struct {memory.STATE}){{0}};"]
    for struct, (name, array) in sorted(memory.STATE_REQUESTS.items()):
        first, count = pointers.ARRAYS[struct]
        if first + count * pointers.STRUCTS[struct] > end:
            raise SystemExit(f"SOUND_OWN_STATE: the fill to {end:04X} leaves some of {array}")
        lines += [f"for (size_t n = 0; n < {number(count)}; n++)", f"\t{array}[n] = (struct {name}){{0}};"]
    return lines


def requests(text):
    """'text' with the records the game asks through by the runtime's names: sound_screens[0].command."""
    for struct, (name, array) in memory.STATE_REQUESTS.items():
        text = re.sub(rf"\b{memory.STATE}->{struct}s\b", array, text)
        text = re.sub(rf"\bstruct {struct}\b", f"struct {name}", text)
    return text


def plain_steps(texts, names):
    """Writes the calls of memory.STATE_BANK_WRAPS's functions, which move a pointer into the data on by one and count
    the page it is in, as that step alone (position++): no page is left to count. Takes them out of 'texts' and hands
    back their entries."""
    gone = set()
    for entry, name in sorted(names.items()):
        if name not in memory.STATE_BANK_WRAPS or entry not in texts:
            continue
        del texts[entry]
        gone.add(entry)
        for other, text in texts.items():
            texts[other] = re.sub(rf"\b(\w+) = {name}\(\1, \w+\);", r"\1++;", text)
            if re.search(rf"\b{name}\(", texts[other]):
                raise SystemExit(f"SOUND_OWN_STATE: {names[other]} calls {name} and keeps its result elsewhere")
    return gone


def tables(loaded, counts):
    """tables.c's lines: the tables of the program's data by their names, and how many links each of those of links
    holds ('counts'), which the runtime makes pointers of."""
    lines = [f"const void *{name}_data;" for _, name in loaded]
    lines += ["", "/* the tables the program reads from its data: their names, their pointers, and how many links those of",
              "   links hold (0: values) */", "const sound_table sound_tables[] =", "{"]
    lines += [f"\t{{ \"{name}\", &{name}_data, {counts.get(name, 0)} }}," for _, name in loaded]
    return lines + ["};", "", f"const size_t sound_table_count = {len(loaded)};"]


def finish(texts, names, lines):
    """Writes in 'texts' ({entry: C}) the requests' names and 'lines' ({function: [(text, its place's)]}): what a C
    that keeps its own state says otherwise (game_profile.SOUND_OWN_LINES), each found once in its function."""
    entries = {name: entry for entry, name in names.items()}
    for entry in texts:
        texts[entry] = requests(texts[entry])
    for function, pairs in lines.items():
        if entries.get(function) not in texts:
            raise SystemExit(f"SOUND_OWN_LINES: {function} is no function of the C")
        text = texts[entries[function]]
        for old, new in pairs:
            if text.count(old) != 1:
                raise SystemExit(f"SOUND_OWN_LINES: {function} has {text.count(old)} of: {old.strip()}")
            text = text.replace(old, new)
        texts[entries[function]] = text
    for entry, text in texts.items():
        code = re.sub(r"/\*.*?\*/", "", text, flags=re.S)
        left = re.search(rf"\b({memory.STATE}_host|fill_block|address_of|pointer_to|{memory.STATE}_ram_at)\b", code)
        if left:
            raise SystemExit(f"SOUND_OWN_STATE: {names[entry]} still has {left[1]}")


def members(lines, used, links, kept_pads):
    """The C members of 'lines' (a structure's, as the original lays it out) its own structure has: those 'used' says
    the C reaches, with the links' types, in the order they are in; the bytes between them only with 'kept_pads'."""
    found, names = [], set()
    for line in lines:
        member = re.match(r"\t+((?:const )?(?:struct )?\w+) (\w+)((?:\[\w*\])*);", line)    # ([]: a flexible member)
        if not member:
            continue    # (a union's or a struct's braces: the names that share its bytes stand on their own)
        kind, name, count = member.groups()
        if name in names or name.startswith("pad_") and not kept_pads or not name.startswith("pad_") and not used(name):
            continue
        names.add(name)
        found.append(f"\t{links[name]}{name};" if name in links else f"\t{kind} {name}{count};")
    return found


def declarations(text, code, fields, links, copied):
    """sound.h's structures 'text' (pointers' and the state's declarations) as the C's own: 'fields' {struct: {member:
    pointer type}}, 'links' the state's, 'copied' the structures the program's data is copied into whole, which keep
    the bytes it has no name for. Two names the C uses over the same bytes would be two variables: the one way in is
    the one by the array, so a name that is in one raises SystemExit."""
    words = set(re.findall(r"\w+", code))
    state = set(re.findall(rf"\b{memory.STATE}->(\w+)", code))
    out = []
    for struct, body in re.findall(r"^struct (\w+)\n\{\n(.*?)^\};", text, re.M | re.S):
        if struct in memory.STATE_REQUESTS or not (struct == memory.STATE or re.search(rf"\bstruct {struct}\b", code)
                                                   or re.search(rf"\bstruct {struct}\b", text)):
            continue
        lines = body.split("\n")
        if struct == memory.STATE:
            for first, line in enumerate(lines):
                if line == "\tunion":
                    end = lines.index("\t};", first)
                    array = re.match(r"\t\tstruct \w+ (\w+)\[", lines[first + 2])
                    held = {found for each in lines[first + 3:end] for found in re.findall(r"(\w+)(?:\[\w+\])*;", each)}
                    both = sorted(held & state)
                    if array and array[1] in state and both and not set(both) <= set(memory.STATE_OWN_NAMES):
                        raise SystemExit(f"SOUND_OWN_STATE: {', '.join(both)} in the bytes of {array[1]}")
            at = len(out)
            out += memory.NOTES.get("own_state", []) + [f"struct {struct}", "{"]
            out += [line for line in members(lines, state.__contains__, links, False)
                    if not any(re.search(rf"\b{request}s\b", line) for request in memory.STATE_REQUESTS)]
        else:
            out += [f"struct {struct}", "{"]
            out += members(lines, words.__contains__, fields.get(struct, {}), struct in copied)
        out += ["};", ""]
    tables = re.findall(r"^extern const void \*\w+;\n#define [^\n]*", text, re.M)
    if tables:
        out = out[:at] + ["/* the program's data's tables of records, by name: name[i].field */", *tables, ""] + out[at:]
    return "\n".join(out + [f"extern struct {memory.STATE} *{memory.STATE};"])
