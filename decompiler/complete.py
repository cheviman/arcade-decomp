# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        complete.py
Description: the last step: the program's C as the C of a game of its own, without what it had only because it was an arcade's
Version:     0.1.0
Created:     01-01-2027
Modified:    01-01-2027
Author:      Sebastian Toyos

It works on the files that the steps before have written (src/, or src/sound/), by functions and by text. Each file of
tools/plain_rules/complete/ is one part of it, NAME.py, and has any of:

  PROGRAM   "sound": the part is the sound program's; without it, the game's
  FOLDER    a folder of C files in the C's own style (complete/NAME/). A function that the program has takes its place where it is, with its
            comment, and its prototype changes with it; one that it has not goes to the file of the same path, which is made if there is none
  EDITS     {function: [(what its C has, what it has then)]}: each is there once, or it stops. Comments count as its C
  GONE      [functions]: out, with their prototypes
  GONE_FILES  [files and folders of the program], out with the prototypes of what they have
  HEADERS   {file: [(what it has, what it has then)]}: of the files that are no functions (ram.h, game.h, table.c, sound.h, tables.c)
  LINES     {file: [patterns]}: whole lines out, each pattern of one at least
  FIELDS    {structure of ram.h: [its fields that go out]}, by its name ("struct game") or by the name that an object's view has ("bystander"). The
            padding of a view closes over them, for its other fields to stay where they are; a view with nothing left goes out
  EVERYWHERE  [(pattern, what it is then)]: in all the files, what the steps above have left of them; each is there at least once
  change    a function of its own over the program (the class here: 'text' has its files), for what no list of texts says; last

The parts go in the order of their names, each over what the ones before left: no part may count on another.
"""
import re
import runpy
import shutil
from pathlib import Path

from decompiler.variants import FUNCTION, file_of


MEMBER = re.compile(r"^\t+((?:const )?(?:struct |enum )?\w+) \**(\w+)(?:\[(\w+)\])?;")


def members(lines):
    """[(type, name, how many, [its lines])] of a structure's"""
    found, start, at = [], 0, 0
    while at < len(lines):
        one = MEMBER.match(lines[at])
        while lines[at].rfind("/*") > lines[at].rfind("*/") or (not one and "*/" not in lines[at]):
            at += 1
            if "*/" in lines[at]:
                break
        at += 1
        if one:
            found.append((one[1], one[2], one[3], lines[start:at]))
            start = at
    return found


def without(text, name, gone, wrong):
    """ram.h with the fields out of one of its structures"""
    view = " " not in name
    if view:
        end = re.search(rf"\n(\t+)\}} {name};\n", text)
        start = text.rfind(f"\n{end[1]}struct\n{end[1]}{{\n", 0, end.start()) if end else -1
    else:
        start = text.find(f"\n{name}\n{{\n")
        end = re.compile(r"\n\};\n").search(text, start)
    if start < 0 or not end:
        wrong.append(f"ram.h: no {name}")
        return text
    first = text.index("{\n", start) + 2
    fields = members(text[first:end.start()].split("\n"))
    wrong += [f"ram.h: no {name}.{field}" for field in gone if field not in [one[1] for one in fields]]
    left = []
    for kind, field, many, lines in fields:
        pad = {"int8_t": "uint8_t", "bool": "uint8_t", "int16_t": "uint16_t"}.get(kind, kind if kind.startswith("uint") else "void *")
        if view and (field in gone or field.startswith("pad_")):
            if left and left[-1][0] == pad:
                left[-1][1] += int(many or 1)
            else:
                left.append([pad, int(many or 1)])
        elif field not in gone:
            left.append([None, lines])
    while view and left and left[-1][0]:
        left.pop()
    if not left:
        start = text.rindex("\n" + end[1] + "/*", 0, start)
        return text[:start] + text[end.end() - 1:]
    lines, pads = [], 0
    for pad, what in left:
        pads += pad is not None
        lines += what if pad is None else [f"{end[1]}\t{pad}{'' if pad.endswith('*') else ' '}pad_{pads}[{what}];"]
    return text[:first] + "\n".join(lines) + text[end.start():]


class Program:
    def __init__(self, folder):
        self.folder, self.wrong = Path(folder), []
        self.text = {path.relative_to(self.folder).as_posix(): path.read_text(encoding="utf-8").replace("\r\n", "\n")
                     for path in sorted(self.folder.rglob("*")) if path.suffix in (".c", ".h")}
        self.header = "game.h" if "game.h" in self.text else "sound.h"

    def where(self):
        """{function: its file}"""
        return {one[2]: name for name, text in self.text.items() if name.endswith(".c") for one in FUNCTION.finditer(text)}

    def function(self, file, name):
        return next(one for one in FUNCTION.finditer(self.text[file]) if one[2] == name)

    def put(self, file, old, new):
        self.text[file] = self.text[file][:old.start()] + new + self.text[file][old.end():]

    def once(self, file, old, new, what):
        many = self.text[file].count(old) if file in self.text else 0
        if many != 1:
            self.wrong.append(f"{what}: {many} times, not 1: {old!r}")
        else:
            self.text[file] = self.text[file].replace(old, new)

    def prototype(self, old, new):
        """The function's line of the header; 'new' None: out"""
        if old.startswith("static "):
            return
        line = f"\n{old};\n"
        if line not in self.text[self.header]:
            self.wrong.append(f"{self.header}: no line {old};")
        self.text[self.header] = self.text[self.header].replace(line, f"\n{new};\n" if new else "\n", 1)

    def remove(self, file, name):
        one = self.function(file, name)
        self.prototype(one[1], None)
        start, end = one.start(), one.end()
        self.text[file] = self.text[file][:start].rstrip("\n") + "\n\n" + self.text[file][end:].lstrip("\n")
        self.text[file] = self.text[file].rstrip("\n") + "\n"

    def own(self, folder, head):
        """The files of a part's folder"""
        for path in sorted(Path(folder).rglob("*.c")):
            file, where = path.relative_to(folder).as_posix(), self.where()
            description, functions = file_of(path)
            added = []
            for name, first, text in functions:
                if name in where:
                    old = self.function(where[name], name)
                    if old[1] != first:
                        self.prototype(old[1], first)
                    self.put(where[name], self.function(where[name], name), text)
                else:
                    added.append((first, text))
            if not added:
                continue
            lines = [first + ";" for first, _ in added if not first.startswith("static ")]
            if file in self.text:
                self.text[file] = self.text[file].rstrip("\n") + "\n\n" + "\n".join(text for _, text in added)
                title = re.search(rf"^/\* {re.escape(file)}: .*$", self.text[self.header], re.M)
                end = self.text[self.header].index("\n\n", title.end()) if title else self.text[self.header].rindex("\n\n#endif")
            else:
                self.text[file] = head(path.name, description) + "\n".join(text for _, text in added)
                lines, end = ["", f"/* {file}: {description} */", *lines], self.text[self.header].rindex("\n\n#endif")
            self.text[self.header] = self.text[self.header][:end] + "".join("\n" + line for line in lines) + self.text[self.header][end:]


def put(made, folder, keep=()):
    """The C's files of 'made' in the place of those of 'folder', but what is in its folders 'keep' (another program's)"""
    made, folder = Path(made), Path(folder)
    files = {path.relative_to(made).as_posix(): path for path in made.rglob("*") if path.suffix in (".c", ".h")}
    for path in sorted(folder.rglob("*")):
        name = path.relative_to(folder)
        if path.suffix in (".c", ".h") and name.parts[0] not in keep and name.as_posix() not in files:
            path.unlink()
    for path in sorted((path for path in folder.rglob("*") if path.is_dir()), reverse=True):
        if not any(path.iterdir()):
            path.rmdir()
    for name, path in files.items():
        (folder / name).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(path, folder / name)


def finish(folder, rules, program="game", report=print):
    """The files of 'folder', changed by the parts in 'rules' that are of the program"""
    parts = [(path.stem, runpy.run_path(str(path))) for path in sorted(Path(rules).glob("*.py"))]
    parts = [(name, said) for name, said in parts if said.get("PROGRAM", "game") == program]
    if not parts:
        return
    c = Program(folder)
    sample = next(text for name, text in c.text.items() if name.endswith(".c"))

    def head(name, description):
        top = sample[:sample.index('#include "')]
        top = re.sub(r"(Name:\s+)\S+", rf"\g<1>{name}", top, count=1)
        top = re.sub(r"(Description:\s+).*?(?=\n \*\s+Version:)", lambda one: one[1] + description, top, count=1, flags=re.S)
        return top + re.search(r'#include "[^"]*"\n', sample)[0] + "\n"

    for part, said in parts:
        before = len(c.wrong)
        for gone in said.get("GONE_FILES", ()):
            files = [name for name in c.text if name == gone or name.startswith(gone.rstrip("/") + "/")]
            if not files:
                c.wrong.append(f"no file {gone}")
            for file in files:
                for one in FUNCTION.finditer(c.text[file]) if file.endswith(".c") else ():
                    if f"\n{one[1]};\n" in c.text[c.header]:
                        c.prototype(one[1], None)
                c.text[c.header] = re.sub(rf"/\* {re.escape(file)}: (?:(?!\*/).)*\*/\n+", "", c.text[c.header], flags=re.S)
                del c.text[file]
        for name in said.get("GONE", ()):
            where = c.where()
            if name not in where:
                c.wrong.append(f"no function {name}")
                continue
            c.remove(where[name], name)
        if said.get("FOLDER"):
            c.own(said["FOLDER"], head)
        for name, edits in said.get("EDITS", {}).items():
            where = c.where()
            if name not in where:
                c.wrong.append(f"no function {name}")
                continue
            for old, new in edits:
                one = c.function(where[name], name)
                if one[0].count(old) != 1:
                    c.wrong.append(f"{name}: {one[0].count(old)} times, not 1: {old!r}")
                    continue
                text = one[0].replace(old, new)
                first = FUNCTION.search(text)[1]
                if first != one[1]:
                    c.prototype(one[1], first)
                c.put(where[name], one, text)
        for file, edits in said.get("HEADERS", {}).items():
            for old, new in edits:
                c.once(file, old, new, file)
        for file, patterns in said.get("LINES", {}).items():
            for pattern in patterns:
                c.text[file], many = re.subn(rf"(?m)^{pattern}\n", "", c.text[file])
                if not many:
                    c.wrong.append(f"{file}: no line {pattern}")
        for name, fields in said.get("FIELDS", {}).items():
            c.text["ram.h"] = without(c.text["ram.h"], name, fields, c.wrong)
        for pattern, new in said.get("EVERYWHERE", ()):
            many = 0
            for file in c.text:
                c.text[file], times = re.subn(pattern, new, c.text[file])
                many += times
            if not many:
                c.wrong.append(f"nowhere: {pattern}")
        if said.get("change"):
            said["change"](c)
        c.wrong[before:] = [f"{part}: {one}" for one in c.wrong[before:]]
    if "table.c" in c.text:
        # (how many each of its lists has, as they are now)
        c.text["table.c"] = re.sub(r"(\[\] =\n?\s*\{\n)((?:\t.*\n)*)(\};\n\nconst size_t \w+ = )\d+;",
                                   lambda one: one[1] + one[2] + one[3] + str(one[2].count("\n\t{ ") + one[2].startswith("\t{ ")) + ";", c.text["table.c"])
    if c.wrong:
        raise SystemExit("complete: " + "\n          ".join(c.wrong))
    for path in sorted(c.folder.rglob("*")):
        if path.suffix in (".c", ".h") and path.relative_to(c.folder).as_posix() not in c.text:
            path.unlink()
    for path in sorted((path for path in c.folder.rglob("*") if path.is_dir()), reverse=True):
        if not any(path.iterdir()):
            shutil.rmtree(path)
    for name, text in c.text.items():
        path = c.folder / name
        path.parent.mkdir(parents=True, exist_ok=True)
        if not path.exists() or path.read_text(encoding="utf-8") != text:
            path.write_text(text, encoding="utf-8", newline="\n")
    report(f"complete:   {len(parts)} parts: {', '.join(name for name, _ in parts)}")
