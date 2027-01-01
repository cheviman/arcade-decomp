# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        variants.py
Description: what other versions of the game do differently, put in the C of the one that is decompiled, each thing by a rule of
             its own
Version:     0.1.0
Created:     31-12-2026
Modified:    31-12-2026
Author:      Sebastian Toyos

A game has versions whose programs are nearly the same. The C is the one program's; what another does otherwise is either a
line or two in a function of it, which ask the rule ("if (game_rules.later_fixes)"), or functions of its own, which a rule
calls. Nothing that two versions do alike is there twice. With every rule off the C does what it did without this pass.

The game's file of rules (tools/plain_rules/variants.py) has:

  EDITS   {function: [(what its C has, what it has with the variants)]}: each is there once, or the pass stops. One that changes the
          function's head changes its prototype
  FOLDER  the folder of the C files that are only the versions': each goes to src/ by the same path, its functions' prototypes
          to game.h. They are written in the C's own style, from the version's own decompiled C (tools/decompile.py --set SET)
  APART   the folders of it that are another program's (the sound's: z80/variants.py)
  TABLES  {rule: (the version, [names])}: the tables of data that the rule takes from that version's (game_rule_tables of table.c);
          "one+other" for those of two rules that are on together
  NEW_TABLES  {name: (its type, what it is)}: those of them that the program has not
  NEW_RECORDS {name: ([(a field's type, its name, what it is)], what one is)}: the records that only those are of

A file of FOLDER that has the path of one of the program's adds its functions to it, after the others.
"""
import re
from pathlib import Path

FUNCTION = re.compile(r"(?:^/\*(?:(?!\*/).)*\*/\n)?^((?:static )?[a-z][\w ]*?\**\b(\w+)\([^;{]*\))\n\{\n.*?^\}\n", re.M | re.S)
FIRST_KEY = 1 << 28         # (the keys of the functions that are of no place of the program)


def file_of(path):
    """(its description, [(function's name, its head, its text)]) of a C file of the versions'"""
    text = path.read_text(encoding="utf-8").replace("\r\n", "\n")
    said = re.search(r"Description:\s*(.*?)\n \*\s+(?:Version|Created):", text, re.S)
    if not said:
        raise SystemExit(f"variants: {path.name}: no description")
    functions = [(one[2], one[1], one[0]) for one in FUNCTION.finditer(text)]
    left = FUNCTION.sub("", text)
    left = re.sub(r"/\*.*?\*/|^#include .*$", "", left, flags=re.S | re.M).strip()
    if left:
        raise SystemExit(f"variants: {path.name}: what is in no function: {left[:120]!r}")
    return re.sub(r"\s*\n \*\s*", " ", said[1]).strip(), functions


def edited(name, text, edits, wrong):
    """The function with its edits; 'wrong' takes those that are not there once"""
    for old, new in edits:
        many = text.count(old)
        if many != 1:
            wrong.append(f"{name}: {many} times, not 1: {old!r}")
        text = text.replace(old, new)
    return text


def tidy(texts, prototypes, parts, opened, said, report=print):
    """The program's C and prototypes ({entry: text}), changed; see plainer.py"""
    name_of = {re.search(r"^(?:static )?[a-z][^\n;(]*?\b(\w+)\(", text, re.M)[1]: key for key, text in texts.items()}
    edits = said.get("EDITS", {})
    missing = sorted(set(edits) - set(name_of))
    if missing:
        raise SystemExit("variants: no such functions: " + ", ".join(missing))
    done, prototypes, wrong = dict(texts), list(prototypes), []
    for name, some in edits.items():
        old = done[name_of[name]]
        new = done[name_of[name]] = edited(name, old, some, wrong)
        heads = [FUNCTION.search(text if text.endswith("\n") else text + "\n")[1] for text in (old, new)]
        if heads[0] != heads[1] and not heads[0].startswith("static "):     # (one that is told something more)
            prototypes[prototypes.index(heads[0] + ";")] = heads[1] + ";"
    if wrong:
        raise SystemExit("variants: " + "\n          ".join(wrong))
    files, added = [list(one) for one in parts.files], 0
    folder = Path(said["FOLDER"]) if said.get("FOLDER") else None
    apart = said.get("APART", ())
    for path in sorted(one for one in folder.rglob("*.c") if one.relative_to(folder).parts[0] not in apart) if folder else ():
        where, (description, functions) = path.relative_to(folder).with_suffix("").as_posix(), file_of(path)
        keys = []
        for name, _, text in functions:
            if name in name_of:
                raise SystemExit(f"variants: {path.name}: the program has a {name}")
            key = FIRST_KEY + added
            name_of[name], done[key] = key, text
            keys.append(key)
            added += 1
        lines = [head + ";" for _, head, _ in functions if not head.startswith("static ")]
        own = next((one for one in files if one[0] == where), None)
        if own:
            own[2] = [*own[2], *keys]
            at = next(at for at, line in enumerate(prototypes) if line.startswith(f"/* {where}.c: "))
            at = next((n for n in range(at, len(prototypes)) if not prototypes[n].strip()), len(prototypes))
            prototypes[at:at] = lines
        else:
            files.append([where, description, keys])
            prototypes += ["", f"/* {where}.c: {description} */", *lines]
    parts.files = [tuple(one) for one in files]
    parts.variants = said.get("TABLES", {}), said.get("NEW_TABLES", {}), said.get("NEW_RECORDS", {})
    report(f"variants:   {len(edits)} functions ask a rule, {added} are the other versions' own")
    return done, prototypes


def record(name, fields, what):
    """A record of the data, as ram.h has them: its bytes are turned round whole where the computer's are"""
    lines = [f"\t{kind} {field};  /* {said} */" for kind, field, said in fields]
    size = sum(int(re.search(r"\d+", kind)[0]) // 8 for kind, _, _ in fields)
    return ["#pragma pack(push, 1)", f"/* {what} */", f"struct {name}", "{", "#if GAME_BIG_ENDIAN", *lines, "#else", *reversed(lines), "#endif", "};", "#pragma pack(pop)",
            f'_Static_assert(sizeof(struct {name}) == 0x{size:X}, "struct {name} has the size of the program ROM\'s records");', ""]


def header(text, variants, used):
    """ram.h with the tables that only the versions have"""
    _, new, records = variants
    missing = sorted(set(new) - used)
    if missing:
        raise SystemExit("variants: tables that nothing reads: " + ", ".join(missing))
    shapes = [line for name, (fields, what) in records.items() for line in record(name, fields, what)]
    lines = [f"/* {what} */\nextern const void *{name}_data;\n#define {name} ((const {kind} *){name}_data)" for name, (kind, what) in new.items()]
    end = text.rindex("\n#endif\n")
    return text[:end] + "\n" + "\n".join(["/* ---- tables that only other versions of the game have ---- */", *shapes, *lines, ""]) + text[end:] if lines else text


def registry(variants, names):
    """table.c's list of the tables that a rule takes from a version's data. 'names': the tables the C reads"""
    tables, *_ = variants
    rows = [f'\t{{ "{name}", offsetof(struct game_rules, {rule.split("+")[0]}), offsetof(struct game_rules, {rule.split("+")[-1]}), {version} }},'
            for rule, (version, some) in tables.items() for name in some]
    missing = sorted({name for _, some in tables.values() for name in some} - set(names))
    if missing:
        raise SystemExit("variants: no such tables: " + ", ".join(missing))
    return ["", "/* the tables that a rule takes from another version's data (game/rules.h) */", "const game_rule_table game_rule_tables[] =", "{", *rows, "};",
            "", f"const size_t game_rule_table_count = {len(rows)};"]
