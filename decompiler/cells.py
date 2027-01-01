# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        cells.py
Description: the screen as the game says it: a cell by its layer, its column and its row, a colour by its palette, a sprite
             by what it shows, all of it by the calls of the drawing layer
Version:     0.1.0
Created:     30-12-2026
Modified:    30-12-2026
Author:      Sebastian Toyos

The passes before leave the screen as calls, but where in it is still a place of the board's memory: "tiles += 3 *
LAYER_COLUMNS", "set_palette_colour(PALETTE_AT(96), colour)", "sprite->flags = 0". This one goes last, over the C as it will
be read, and turns each function that does it to the layer's calls (runtime/include/game/screen.h):

  - heads      a function that took a cell's number takes its column and its row, and one that took a colour's place, its
               palette ('said', HEADS); its calls give them so: TEXT_AT(16, 12) is 16, 12; any other number, what the
               layer reads of it, cell_column(number), cell_row(number). (CELLS, PALETTES)
  - functions  what one does with them, in the game's file, stretch by stretch: the C that is there and the C that takes its
               place ('said', FUNCTIONS). A rule matches words, not spaces, and stops the pass if it is not there, once or
               as many times as it says.
  - what is left   nothing of LEFT may be in the program's C any more, but where KEPT says why. The names of the header
               that nobody uses then (GONE) go.

How the cells of a run are counted, and where it goes past a map's edge, is said in each rule: nothing here guesses it.
"""
import re
from textwrap import dedent

COMMENT = re.compile(r"/\*.*?\*/", re.S)
HEAD = re.compile(r"^[a-z][^;\n{}]*?\b(\w+)\(([^;{}]*)\)\n\{", re.M)


class CellsError(SystemExit):
    def __init__(self, what):
        super().__init__(f"CELLS: {what}")


def words(text):
    """The pattern of a stretch of C, whatever its spaces and its lines"""
    parts = [re.escape(word) for word in text.split()]
    before = r"(?<!\w)" if re.match(r"\w", text.strip()) else ""
    after = r"(?!\w)" if re.search(r"\w$", text.strip()) else ""
    return re.compile(before + r"\s+".join(parts) + after)


def put_in(text, found, new):
    """'new' where a stretch of C was, its lines indented as the first one of that was"""
    start, end = found.span()
    line = text.rfind("\n", 0, start) + 1
    indent = re.match(r"\t*", text[line:])[0]
    lines = dedent(new).strip("\n").split("\n") if new.strip() else []
    if not lines:
        if text[line:start].strip() or text[end:end + 1] != "\n":
            raise CellsError(f"only a part of a line is taken away: {found[0]!r}")
        return text[:line] + text[end + 1:]
    return text[:start] + "\n".join([lines[0], *(indent + one if one else one for one in lines[1:])]) + text[end:]


def arguments(text, start):
    """(the arguments of a call, where it ends), 'start' after its parenthesis"""
    depth, last, found = 0, start, []
    for at in range(start, len(text)):
        letter = text[at]
        if letter in "([{":
            depth += 1
        elif letter in ")]}":
            if depth == 0:
                return [*found, text[last:at].strip()], at
            depth -= 1
        elif letter == "," and depth == 0:
            found.append(text[last:at].strip())
            last = at + 1
    raise CellsError(f"a call with no end: {text[start:start + 60]!r}")


def reaches(text, pattern):
    """What a function says of the screen but by the layer: the names of 'pattern', and the fields of a sprite's record (but the
    object that lent it, which is the game's own)"""
    code = COMMENT.sub("", text)
    sprites = set(re.findall(r"\bstruct sprite_entry \*+(\w+)", code)) - {HEAD.search(text)[1]}
    fields = {found[0] for one in sprites for found in re.finditer(rf"\b{one}(?:\[[^\]]*\])?(?:->|\.)(?!borrowed_object\b)\w+", code)}
    fields |= {found[0] for found in re.finditer(r"(?:SPRITE_ENTRY(?:_NUMBER)?\(|AFTER\((?=[^;]*?sprite))(?:[^()]|\([^()]*\))*\)->(?:code|zoom_[xy](?:_word)?|priority_and_colour|depth)\b", code)}
    return sorted(set(re.findall(pattern, code)) | fields)


class Program:
    def __init__(self, texts, prototypes, parts, said):
        self.texts, self.prototypes, self.parts, self.said = dict(texts), list(prototypes), parts, said
        self.keys = {}
        for key, text in self.texts.items():
            head = HEAD.search(text)
            if head:
                self.keys[head[1]] = key
        self.changed, self.calls, self.stretches = set(), 0, 0

    def run(self, report):
        lost = {name for table in ("FUNCTIONS", "HEADS", "CELLS", "PALETTES", "KEPT") for name in self.said.get(table, {})} - set(self.keys)
        if lost:
            raise CellsError(f"no function named {', '.join(sorted(lost))}")
        problems = [problem for name, rules in self.said.get("FUNCTIONS", {}).items() for problem in self.function(name, rules)]
        problems += [problem for name, (old, new) in self.said.get("HEADS", {}).items() for problem in self.head(name, old, new)]
        for table, turned in (("CELLS", self.cell), ("PALETTES", self.palette)):
            for name, index in self.said.get(table, {}).items():
                self.give(name, index, turned)
        problems += self.left()
        if problems:
            raise CellsError("\n  ".join(["", *problems]))
        gone = self.without_names()
        self.parts.numbers = [*self.parts.numbers, *self.said.get("NUMBERS", ())]
        report(f"cells:      {len(self.changed)} functions say the screen by columns, rows, palettes and sprites: {self.stretches} "
               f"stretches by the game's rules, {self.calls} calls; {gone} names of places gone from the header")
        return self.texts, self.prototypes

    # ---- a function's own rules ----

    def function(self, name, rules):
        """Applies a function's rules; gives what is wrong. A rule for "its comment" whose text is not there has nothing to do: the
        names file says it already as it is to stay"""
        text = self.texts[self.keys[name]]
        for old, new, why, *times in rules:
            pattern, wanted = words(old), times[0] if times else 1
            many = len(pattern.findall(text))
            if not many and why == "its comment":
                continue
            if many != wanted:
                yield f"{name}: {many} times, not {wanted}, what its rule says: {' '.join(old.split())[:160]}"
                continue
            at = 0
            for _ in range(many):
                found = pattern.search(text, at)
                before = len(text) - found.end()
                text = put_in(text, found, new)
                at = len(text) - before
            self.stretches += many
        self.set(name, text)
        names = re.findall(r"^\t+(?!return\b|goto\b)(?:const )?(?:struct )?\w+ \**(\w+)(?: = [^;]*)?;$", text, re.M)
        code = COMMENT.sub("", text)
        for one in names:
            if len(re.findall(rf"\b{one}\b", code)) < 2:
                yield f"{name}: nothing uses {one}"

    def set(self, name, text):
        if self.texts[self.keys[name]] != text:
            self.texts[self.keys[name]] = text
            self.changed.add(name)

    def head(self, name, old, new):
        """Another head for a function: its definition's and its prototype's"""
        was, now = f"{old}", f"{new}"
        text = self.texts[self.keys[name]]
        if text.count(was + "\n{") != 1:
            yield f"{name}: does not start as {was}"
            return
        self.set(name, text.replace(was + "\n{", now + "\n{"))
        lines = [number for number, line in enumerate(self.prototypes) if was + ";" in line.split("\n")]
        if len(lines) != (0 if was.startswith("static ") else 1):
            yield f"{name}: {len(lines)} prototypes as {was}"
        for number in lines:
            self.prototypes[number] = self.prototypes[number].replace(was + ";", now + ";")

    # ---- the calls ----

    def give(self, name, index, turned):
        """The calls of a function whose argument 'index' was a number of the screen's; the ones a rule wrote have it so"""
        params = HEAD.search(self.texts[self.keys[name]])[2]
        many = len(arguments(params + ")", 0)[0])
        for one, key in self.keys.items():
            text, at = self.texts[key], 0
            if name + "(" not in text:
                continue
            start = HEAD.search(text).end() if one == name else 0
            for found in [*re.finditer(rf"(?<!\w){name}\(", text)][::-1]:
                if found.start() < start or text[:found.start()].count("/*") != text[:found.start()].count("*/") \
                        or HEAD.search(text).start() <= found.start() < HEAD.search(text).end():
                    continue
                given, end = arguments(text, found.end())
                new = turned(given[index])
                if len(given) + len(new) - 1 == many and new != [given[index]]:
                    text = text[:found.end()] + ", ".join([*given[:index], *new, *given[index + 1:]]) + text[end:]
                    self.calls += 1
                elif len(given) != many:
                    raise CellsError(f"{one}: {name} takes {many}: {text[found.start():end + 1]}")
            self.set(one, text)

    @staticmethod
    def cell(value):
        """A cell's number as its column and its row"""
        found = re.match(r"(?:TEXT|LAYER_[AB])_AT\(", value)
        if found:
            given, end = arguments(value, found.end())
            if end == len(value) - 1:
                return given
        if "++" in value or "--" in value or re.search(r"(?<![=!<>])=(?!=)", value):
            raise CellsError(f"a cell that does something: {value}")
        return [f"cell_column({value})", f"cell_row({value})"]

    @staticmethod
    def palette(value):
        found = re.fullmatch(r"PALETTE_AT\((\w+)\)", value)
        return [found[1]] if found else [value] if re.search(r"\bpalette\b|colour_palette\(|^\d+$", value) else [f"colour_palette({value})"]

    # ---- what is left ----

    def left(self):
        pattern, kept = self.said.get("LEFT"), self.said.get("KEPT", {})
        if pattern is None:
            return
        for name, key in self.keys.items():
            found = reaches(self.texts[key], pattern)
            if found and name not in kept:
                yield f"{name}: left as the board has it: {', '.join(found)}"
            elif not found and name in kept:
                yield f"{name}: nothing is left there of what KEPT says"

    def without_names(self):
        """Takes the names of places that nobody uses out of the header"""
        code, gone = "\n".join(COMMENT.sub("", text) for text in self.texts.values()), 0
        while True:
            lines = "\n".join(self.parts.numbers)
            idle = [name for name in self.said.get("GONE", ()) if re.search(rf"#define {name}\b", lines)
                    and not re.search(rf"\b{name}\b", code)
                    and len(re.findall(rf"\b{name}\b", COMMENT.sub("", lines))) == 1]
            if not idle:
                return gone
            for name in idle:
                self.parts.numbers = [one for one in (re.sub(rf"(?:^|\n)(?:/\*[^\n]*\*/\n)?#define {name}\b[^\n]*", "", line)
                                                      for line in self.parts.numbers) if one.strip()]
                gone += 1


def tidy(texts, prototypes, parts, opened, said, report=print):
    """The program's C and prototypes ({entry: text}), changed; see plainer.py"""
    return Program(texts, prototypes, parts, said).run(report)
