# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        rewrites.py
Description: lines of the sound program's C that a game's profile says in another form
Version:     0.1.0
Created:     22-12-2026
Modified:    22-12-2026
Author:      Sebastian Toyos

Where the C follows the board's addresses and no rule of the core has a form for it (a walk that goes on from a place
the original's bugs make, a queue reached through its page), the profile gives the lines and what says the same without
the address (game_profile.SOUND_REWRITES, off by default):
    {function: [(old, new) or (old, new, times), ...]}    lines, compared without their indent; new takes the first
                                                          one's; old has to be there just 'times' times (1)
    {"*": [(pattern, replacement), ...]}                  a regular expression over every function and sound.h
    {"sound.h": [...]}                                    as a function's, over sound.h
SOUND_REWRITE_DROPS, {function: (names,)}: locals the new lines no longer use. Anything that does not match stops the
decompile: a change of the C's form is seen, never passed over.
"""
import re
import textwrap

from z80 import screens


def lines_replaced(where, text, changes):
    for old, new, *times in changes:
        wanted = [line.strip() for line in old.strip("\n").split("\n")]
        lines = text.split("\n")
        found = [at for at in range(len(lines) - len(wanted) + 1)
                 if [line.strip() for line in lines[at:at + len(wanted)]] == wanted]
        if len(found) != (times[0] if times else 1):
            raise SystemExit(f"SOUND_REWRITES: {where} has {len(found)} of: {wanted[0]}")
        for at in reversed(found):
            indent = lines[at][:len(lines[at]) - len(lines[at].lstrip("\t"))]
            body = textwrap.dedent(new.strip("\n")).split("\n") if new.strip() else []
            lines[at:at + len(wanted)] = [indent + line if line else line for line in body]
        text = "\n".join(lines)
    return text


def apply(texts, names, rewrites, drops):
    """Writes 'rewrites' and 'drops' in 'texts' ({entry: C}); sound.h's and the "*" ones are header()'s too."""
    entries = {name: entry for entry, name in names.items() if entry in texts}
    for function, changes in rewrites.items():
        if function in ("*", "sound.h"):
            continue
        if function not in entries:
            raise SystemExit(f"SOUND_REWRITES: {function} is no function of the C")
        texts[entries[function]] = lines_replaced(function, texts[entries[function]], changes)
    for pattern, replacement in rewrites.get("*", ()):
        found = 0
        for entry in texts:
            texts[entry], count = re.subn(pattern, replacement, texts[entry], flags=re.M)
            found += count
        if not found:
            raise SystemExit(f"SOUND_REWRITES: nothing matches {pattern}")
    for function, dropped in drops.items():
        entry = entries[function]
        match = screens.FUNCTION.match(texts[entry])
        declarations, body = screens.split_body(match["body"])
        for name in dropped:
            declarations = screens.drop_local(declarations, name)
            if any(re.search(rf"\b{name}\b", line) for line in body):
                raise SystemExit(f"SOUND_REWRITE_DROPS: {function} still uses {name}")
        texts[entry] = (texts[entry][:match.start("body")] + (declarations + "\n\n" if declarations else "")
                        + "\n".join(body) + "\n}\n")


def header(text, rewrites):
    """sound.h's text with its own rewrites and the "*" ones (its prototypes)."""
    text = lines_replaced("sound.h", text, rewrites.get("sound.h", ()))
    for pattern, replacement in rewrites.get("*", ()):
        text = re.sub(pattern, replacement, text, flags=re.M)
    return text
