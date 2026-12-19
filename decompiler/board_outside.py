"""
Name:        board_outside.py
Description: the places of the board's memories that are the runtime's own variables in the C (memory.BOARD_OUTSIDE)
Version:     0.1.0
Created:     12-12-2026
Modified:    12-12-2026
Author:      Sebastian Toyos

license:BSD-3-Clause

The game asks the sound program for its sounds by writing in the RAM they share. With memory.BOARD_OUTSIDE the C writes
the sound module's own variables there (sound_screens[screen].command, sound/requests.h), and the memory's structure has
bytes with no name in their place.
"""
import re

from decompiler import memory


def code(texts):
    """Writes the variables' names in 'texts' ({entry: C}); a place no function uses raises SystemExit."""
    for place, (name, _) in memory.BOARD_OUTSIDE.items():
        found = 0
        for entry, text in texts.items():
            if name is None:
                # (nothing of the C reads it: what it is given goes)
                texts[entry], count = re.subn(rf"^\t+{re.escape(place)} = \w+;\n", "", text, flags=re.M)
                if place in texts[entry]:
                    raise SystemExit(f"BOARD_OUTSIDE: {place} is more than written")
                found += count
                continue
            texts[entry], count = re.subn(rf"(?<!\w){re.escape(place)}(?!\w)", lambda _, name=name: name, text)
            found += count
        if not found:
            raise SystemExit(f"BOARD_OUTSIDE: no function uses {place}")


def header(text):
    """The game's header 'text' without those members: their bytes, unnamed, in the memory's structure, the structure
    only they had gone, and the includes of the headers that have the variables."""
    if not memory.BOARD_OUTSIDE:
        return text
    for place in memory.BOARD_OUTSIDE:
        macro = re.match(r"(\w+)\(", place)
        if macro:
            # (a place by its address: the macro that reads it)
            text = re.sub(rf"^#define {macro[1]}\(.*\n", "", text, flags=re.M)
            continue
        member = place.partition("->")[2]
        array = re.search(rf"^\tstruct (\w+) {member}\[(\d+)\];$", text, re.M)
        if array is None:
            text, count = re.subn(rf"^(\t\w+) {member};$", rf"\1 pad_{member};", text, flags=re.M)
            if count != 1:
                raise SystemExit(f"BOARD_OUTSIDE: {member} is no member of one of the board's memories")
            continue
        struct = array[1]
        size = re.search(rf"^_Static_assert\(sizeof\(struct {struct}\) == (0x[0-9A-F]+),.*\n", text, re.M)
        text = text.replace(array[0], f"\tuint8_t pad_{member}[0x{int(size[1], 16) * int(array[2]):X}];")
        text = text.replace(size[0], "").replace(f", {member}) ==", f", pad_{member}) ==")
        text = re.sub(rf"^struct {struct}\n\{{\n.*?^\}};\n\n", "", text, count=1, flags=re.M | re.S)
        text = re.sub(rf"^#define \w+\(address\) \(\(struct {struct} \*\).*\n", "", text, flags=re.M)
        if re.search(rf"\bstruct {struct}\b", text):
            raise SystemExit(f"BOARD_OUTSIDE: struct {struct} is used by more than {member}")
    includes = sorted({file for _, file in memory.BOARD_OUTSIDE.values() if file})
    first = re.search(r'^#include [^\n]*\n', text, re.M)
    if first is None:
        start = text.index("_RAM_H\n\n") + len("_RAM_H\n\n")
        return text[:start] + "".join(f'#include "{file}"\n' for file in includes) + "\n" + text[start:]
    return text[:first.start()] + "".join(f'#include "{file}"\n' for file in includes) + text[first.start():]
