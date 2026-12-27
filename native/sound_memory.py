"""
Name:        sound_memory.py
Description: the sound program's C without the original's addresses: its variables, its records and its tables as C's own
Version:     0.1.0
Created:     25-12-2026
Modified:    26-12-2026
Author:      Sebastian Toyos

The last thing sound.py does to its texts, if the game's profile has SOUND_NATIVE_MEMORY: a file that says what the program
keeps and what it reads, a line each (or a line and the ones under it with a tab, as they go in C):
    variable DECLARATION                a variable of the program's
    table DECLARATION                   what the loader fills from the game's assets
    struct NAME                         a structure the original has as bytes; its members under it
    field STRUCT FIELD DECLARATION...   a member that is something else in C; "-", none
    header                              lines for the header, after the variables
    local FUNCTION NAME TYPE            a variable of a function's, where what is done with it does not tell
    name FUNCTION OLD NEW               a better name for a variable of a function's
    said PATTERN -> TEXT                what is said another way
A "# comment" at a line's end goes to the C. A variable that holds a place of the data is a pointer to its bytes: the ones
SOUND_DATA8 and SOUND_DATA16 read by, and what goes to one or comes from one, through the calls too. SOUND_NATIVE_HAND has
the functions a person wrote (hand.py), over the text that comes out of this.
"""
import re
from types import SimpleNamespace

from .hand import Hand

READS = r"(?:SOUND_DATA8|SOUND_DATA16|START_REGISTER_BYTE)"
FUNCTION = re.compile(r"(?ms)^(/\*(?:(?!\*/).)*?\*/\n)?((?:static )?[a-z][\w ]*?[ *](\w+)\(([^\n]*)\))\n(\{\n.*?^\}\n)")
POINTER = "const uint8_t *"


def comment(text):
    return f"    /* {text} */" if text else ""


class Memory:
    def __init__(self, text, hand):
        self.variables, self.tables, self.structs, self.fields, self.lines = [], [], {}, {}, []
        self.locals, self.names, self.says, self.hand = {}, {}, [], Hand(hand)
        under = None
        for line in text.split("\n"):
            if line.startswith("\t"):
                under.append(line)
                continue
            if not line.strip() or line.startswith("#"):
                continue
            what, _, rest = line.partition(" ")
            if what == "said":
                pattern, _, new = rest.partition(" -> ")
                self.says.append((re.compile(pattern), new))
                continue
            rest, _, note = (one.strip() for one in rest.partition("  # "))
            if what in ("variable", "table"):
                (self.variables if what == "variable" else self.tables).append((rest, note))
            elif what == "struct":
                self.structs[rest] = note, []
                under = self.structs[rest][1]
            elif what == "field":
                record, field, new = rest.split(" ", 2)
                self.fields[record, field] = new.replace("\\n", "\n\t"), note      # (a union, in lines of its own)
            elif what == "header":
                under = self.lines
            elif what == "local":
                function, name, kind = rest.split(" ", 2)
                self.locals[function, name] = kind
            elif what == "name":
                function, old, new = rest.split(" ")
                self.names.setdefault(function, []).append((old, new))
            else:
                raise SystemExit(f"the sound's memory: {line}?")

    # ---- the functions ----

    def texts(self, texts):
        """The files' texts, and the functions' prototypes: {name: it}"""
        for pattern, new in self.says:
            found = 0
            for index, text in enumerate(texts):
                texts[index], count = pattern.subn(new, text)
                found += count
            if not found:
                raise SystemExit(f"the sound's memory: nothing is said as {pattern.pattern}")
        functions = {match[3]: match for text in texts for match in FUNCTION.finditer(text)}
        kinds = self.kinds(functions)
        self.prototypes = {}

        def function(match):
            name = match[3]
            if name in self.hand.without:
                return ""
            head, body = self.declared(match[2], name, kinds), self.declared(match[5], name, kinds)
            body = self.reads(body)
            for old, new in self.names.get(name, ()):
                body = re.sub(rf"\b{old}\b", new, body)
            made = SimpleNamespace(name=name, comment=(match[1] or "").rstrip("\n"))
            text = self.hand.text(made, f"{match[1] or ''}{head}\n{body}".rstrip("\n")) + "\n"
            whole = next(one for one in FUNCTION.finditer(text) if one[3] == name)      # (there may be others by hand before it)
            self.prototypes[name] = whole[2] + ";"
            return text
        texts = [re.sub(r"\n{3,}", "\n\n", FUNCTION.sub(function, text)).rstrip("\n") + "\n" for text in texts]
        for name in self.hand.without:
            if any(re.search(rf"\b{name}\(", text) for text in texts):
                raise SystemExit(f"the sound's memory: {name} is left out, and called")
        return texts

    def kinds(self, functions):
        """{(function, variable): its type}, of those that are a place of the data; a function's own is (its name, None)"""
        kinds, parameters, wide = dict(self.locals), {}, {}
        for name, match in functions.items():
            parameters[name] = [re.search(r"(\w+)$", one.strip())[1] for one in match[4].split(",")] if match[4] != "void" else []
            wide[name] = set(re.findall(r"uint32_t (\w+)(?=,|$)", match[4]))
            for line in re.findall(r"^\tuint32_t ([^\n=]*);$", match[5], re.M):
                wide[name].update(line.split(", "))
        while True:
            before = len(kinds)

            def add(function, name):
                if name in wide[function]:
                    kinds.setdefault((function, name), POINTER)

            for name, match in functions.items():
                body = match[5]
                for one in re.findall(rf"\b{READS}\((\w+)", body):
                    add(name, one)
                for to, first in re.findall(r"^\t+(\w+) = (\w+)(?=[;+ ])", body, re.M):
                    for one, other in ((to, first), (first, to)):
                        if kinds.get((name, one)) == POINTER:
                            add(name, other)
                for first in re.findall(r"^\t+return (\w+)", body, re.M):
                    if kinds.get((name, first)) == POINTER:
                        kinds.setdefault((name, None), POINTER)
                for called, given in re.findall(r"\b(\w+)\(([^()]*)\)", body):
                    for parameter, value in zip(parameters.get(called, ()), given.split(", ")):
                        if kinds.get((called, parameter)) == POINTER:
                            add(name, value.split(" ")[0])
            if len(kinds) == before:
                return kinds

    def declared(self, text, name, kinds):
        """A function's first line, or its variables, with their types"""
        if text.startswith("{"):
            head, _, rest = text.partition("\n\n")
            lines, made = [], []
            for line in head.split("\n"):
                found = re.match(r"\t(\w+) ([^=;]*);$", line)
                names = found[2].split(", ") if found else []
                other = [one for one in names if (name, one) in kinds]
                for one in other:
                    made.append((kinds[name, one], one))
                if not other:
                    lines.append(line)
                elif len(other) < len(names):
                    lines.append(f"\t{found[1]} {', '.join(one for one in names if one not in other)};")
            by_kind = {}
            for kind, one in made:
                by_kind.setdefault(kind, []).append(one)
            for kind, names in by_kind.items():
                star = "*" if kind.endswith("*") else ""
                lines.append(f"\t{kind.rstrip('*').strip()} {', '.join(star + one for one in names)};")
            return "\n".join(lines) + "\n\n" + rest
        text = re.sub(r"uint32_t (\w+)(?=[,)])", lambda m: f"{kinds[name, m[1]]}{m[1]}" if (name, m[1]) in kinds else m[0], text)
        return re.sub(r"^uint32_t ", POINTER, text) if (name, None) in kinds else text

    @staticmethod
    def reads(text):
        """The bytes of the data by their pointer"""
        def inside(at):
            depth = 0
            for index in range(at, len(text)):
                depth += {"(": 1, ")": -1}.get(text[index], 0)
                if not depth:
                    return index
        while True:
            found = [match for match in re.finditer(r"\b(?:SOUND_DATA8|START_REGISTER_BYTE)\(", text)]
            if not found:
                return text
            start = found[-1]
            end = inside(start.end() - 1)
            base, _, index = text[start.end():end].partition(" + ")
            text = text[:start.start()] + (f"{base}[{index}]" if index else f"*{base}") + text[end + 1:]

    # ---- the header and the data ----

    def header(self, text):
        """sound.h: its ports, what is said here, and the functions"""
        first = text.index("/* the sound program's variables")
        functions = re.search(r"^/\* \w+\.c: ", text, re.M).start()
        records = re.findall(r"^struct (\w+)\n\{\n(.*?)\n\};", text, re.M | re.S)
        out = [text[:first], "/* the program's structures */\n"]
        for name, members in records:
            if name in self.structs:            # (said whole)
                continue
            lines = []
            for line in members.split("\n"):
                field = re.match(r"\t[\w ]+?\*?(\w+)(?:\[\w+\])?;", line)[1]
                new, note = self.fields.get((name, field), (line.strip(), ""))
                lines += [] if new == "-" else [f"\t{new}{comment(note)}"]
            out.append(f"struct {name}\n{{\n" + "\n".join(lines) + "\n};\n\n")
        for name, (note, members) in self.structs.items():
            out.append(f"{'/* ' + note + ' */' + chr(10) if note else ''}struct {name}\n{{\n" + "\n".join(members) + "\n};\n\n")
        out.append("/* its variables */\n" + "".join(f"extern {one}{comment(note)}\n" for one, note in self.variables))
        out.append("\n/* its tables, which the game loads from its assets */\n"
                   + "".join(f"extern {self.table(one)}{comment(note)}\n" for one, note in self.tables))
        out.append("\n" + "\n".join(line[1:] for line in self.lines) + "\n\n" if self.lines else "\n")

        def prototype(match):
            return self.prototypes[match[1]] + "\n" if match[1] in self.prototypes else ""
        out.append(re.sub(r"^[a-z][\w ]*?[ *](\w+)\([^\n]*\);\n", prototype, text[functions:], flags=re.M))
        return "".join(out)

    @staticmethod
    def table(declaration):
        """A table's declaration for who only reads it: a pointer's own const goes after its *"""
        return re.sub(r"\*(\w+)", r"*SOUND_DATA \1", declaration) if "*" in declaration else f"SOUND_DATA {declaration}"

    def data(self, text):
        """data.c, with the first lines of tables.c"""
        text = text[:text.index('#include "sound.h"')]
        text = re.sub(r"(Name: +)tables\.c", r"\1data.c", text)
        text = re.sub(r"(Description: +)[^\n]*", r"\1the program's variables and its tables, which the game loads from its assets", text)
        made = ["/* (the loader writes the tables, and nothing else) */\n#define SOUND_DATA\n#include \"sound.h\"\n\n"]
        made += [f"{one}\n" for one, _ in self.variables] + ["\n"] + [f"{one}\n" for one, _ in self.tables]
        return text + "".join(made)
