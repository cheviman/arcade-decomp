# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        variants.py
Description: what another revision of the sound program has more, put in the C of the one that is decompiled
Version:     0.1.0
Created:     01-01-2027
Modified:    01-01-2027
Author:      Sebastian Toyos

The last step over the sound program's C (decompile_sound.py), as decompiler/variants.py is over the game's. The profile's
SOUND_VARIANTS names a file of tools/plain_rules/ that has:

  EDITS     {function: [(what its C has, what it has with the variants)]}: each is there once, or it stops
  FOLDER    the folder of the C files that only the other revision has, in the C's own style
  HANDLERS  {name: (what it is, [functions])}: tables of them
  TABLES    {name: its structure}: the data that only the other revision's assets have (support.h's later_sound_tables). They
            are NULL where those are not loaded
"""
import re
from pathlib import Path

from decompiler.variants import FIRST_KEY, edited, file_of

FUNCTIONS = "/* the functions a number stands for */"


def tidy(texts, header, files, said, report=print):
    """({entry: text}, sound.h, the files) with them"""
    name_of = {re.search(r"^(?:static )?[a-z][^\n;(]*?\b(\w+)\(", text, re.M)[1]: key for key, text in texts.items()
               if re.search(r"^(?:static )?[a-z][^\n;(]*?\b(\w+)\(", text, re.M)}
    texts, files, wrong, added = dict(texts), list(files), [], 0
    for name, edits in said["EDITS"].items():
        if name not in name_of:
            raise SystemExit(f"variants: the sound program has no {name}")
        texts[name_of[name]] = edited(name, texts[name_of[name]], edits, wrong)
    if wrong:
        raise SystemExit("variants: " + "\n          ".join(wrong))
    prototypes = []
    for path in sorted(Path(said["FOLDER"]).glob("*.c")):
        description, functions = file_of(path)
        keys = []
        for name, _, text in functions:
            if name in name_of:
                raise SystemExit(f"variants: {path.name}: the sound program has a {name}")
            name_of[name], key = FIRST_KEY + added, FIRST_KEY + added
            texts[key] = text
            keys.append(key)
            added += 1
        files.append((path.stem, description, keys))
        prototypes += ["", f"/* {path.stem}.c: {description} */", *(head + ";" for _, head, _ in functions if not head.startswith("static "))]
    data = ["/* the data that only the other revision of the program has: NULL where its assets are not loaded */"]
    for name, structure in said["TABLES"].items():
        data += [f"extern const void *{name}_data;", f"#define {name} ((const struct {structure} *){name}_data)"]
    rows = [f"extern const channel_handler {name}[{len(some)}];  /* {what} */" for name, (what, some) in said["HANDLERS"].items()]
    before, after = header.split(FUNCTIONS)
    header = before + "\n".join(data) + "\n\n" + FUNCTIONS + "\n\n" + "\n".join(rows) + after
    end = header.rindex("\n#endif")
    report(f"variants:   {len(said['EDITS'])} functions of the sound's ask for what is the other revision's, {added} are its own")
    return texts, header[:end] + "\n".join(prototypes) + "\n" + header[end:], files


def tables(text, said):
    """tables.c with theirs"""
    lines = []
    for name, (_, some) in said["HANDLERS"].items():
        lines += ["", f"const channel_handler {name}[{len(some)}] =", "{", "\t" + ", ".join(some) + ",", "};"]
    lines += [""] + [f"const void *{name}_data;" for name in said["TABLES"]]
    lines += ["", "/* the other revision's own, by their names in its assets */", "const sound_table later_sound_tables[] =", "{"]
    lines += [f'\t{{ "{name}", &{name}_data, 1, sizeof(struct {structure}), "1" }},' for name, structure in said["TABLES"].items()]
    lines += ["};", "", "const size_t later_sound_table_count = sizeof(later_sound_tables) / sizeof(later_sound_tables[0]);", ""]
    return text.rstrip("\n") + "\n" + "\n".join(lines)
