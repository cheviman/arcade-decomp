"""
Name:        data_comments.py
Description: the comments of the headers' data: each structure, member, variable and table with what it holds
Version:     0.1.0
Created:     28-12-2026
Modified:    28-12-2026
Author:      Sebastian Toyos

license:BSD-3-Clause

symbols.txt says what each datum the headers declare holds, in a line of its own ("describe PATH TEXT"), and the
decompile writes it beside the declaration (above a structure and a table), last of all, over the header as it stands: nothing but comments and the
blank lines around them changes. The path is the C's:

    describe struct.race TEXT              the structure
    describe race.stage_count TEXT         its member
    describe object.aurora TEXT            a family's view inside a structure
    describe object.aurora.countdown TEXT  its member
    describe race.pad_ TEXT                what the bytes without a name of the whole structure are, once, in the
                                           structure's own comment (unused_ for the slots of a host part)
    describe course_records TEXT           a table or a variable

A host part (struct STRUCT_host, union object_host) and the state's host copy (memory.HOST's) hold the same members
as the structure they go with: a member of theirs without a line of its own takes that member's. A path no header
declares stops the decompile. noise_report.py counts what has no comment (uncommented_data) with the same scan, where
the game's profile says so (DATA_COMMENTS).
"""
import re
from typing import NamedTuple

WIDTH = 120             # the columns a comment's lines take at most
TAB = 4
FURTHEST = 60           # the column the comments of a structure's members start at, at most: a longer declaration's
                        # goes above it
PLACEHOLDER = re.compile(r"(pad|unused)_")
PATH = re.compile(r"[A-Za-z_]\w*(?:\.\w+)*")
OPENS = re.compile(r"(?:extern )?(struct|union)(?: (\w+))?$")


class Datum(NamedTuple):
    kind: str       # struct (one of the header's own), family (a named view inside one), member, pad, variable
    path: str       # as the describe lines name it
    line: int       # the line it is declared at, from 0 (a structure's: the one that says struct)
    group: int      # what its comment lines up with: the line of the brace around it, or the first of a run of variables


def bare(line):
    """The line without its comments (one that goes on in the next line too)."""
    return re.sub(r"/\*.*?(?:\*/|$)", "", line).strip()


def declared_name(code):
    """The name a declaration that ends in ';' gives (uint8_t bytes[0x10]; struct {...} upload;)."""
    found = re.search(r"(\w+)(?:\[[^]]*\])*;$", code)
    return found.group(1) if found else None


class Block:
    """A structure or union being read: its members, whose paths need the name that closes it."""

    def __init__(self, line, record, name):
        self.line, self.record, self.name = line, record, name
        self.found = []


def scan(text):
    """[Datum] of a header: every structure, member, variable and table it declares, in the order of the lines."""
    lines = text.split("\n")
    data, stack, comment, macro = [], [], False, False
    for number, line in enumerate(lines):
        if comment:
            comment = "*/" not in line
            continue
        code = bare(line)
        comment = "/*" in re.sub(r"/\*.*?\*/", "", line)      # (it goes on in the next line)
        if macro or code.startswith("#"):
            if code.startswith("#define ") and data and data[-1].line == number - 1 and data[-1].kind == "variable" \
                    and data[-1].path == code.split()[1].split("(")[0] + "_data":
                data[-1] = data[-1]._replace(path=code.split()[1])    # (a loaded table: its pointer, then its name)
            macro = line.endswith("\\")
            continue
        if code == "{" or code.endswith("{"):
            opened = code[:-1].strip()
            at = number
            if not opened:
                at = number - 1
                opened = bare(lines[at])
            record = OPENS.match(opened)
            stack.append(Block(at, record is not None, record.group(2) if record else None))
            continue
        if code.startswith("}"):
            block = stack.pop()
            if not block.record:
                continue
            outer = stack[-1] if stack else None
            name = declared_name(code) if code != "};" else None
            if outer is None:
                if block.name is None:
                    continue
                data.append(Datum("struct", "struct." + block.name, block.line, block.line))
                data += [datum._replace(path=f"{block.name}.{datum.path}") for datum in block.found]
            elif name is None:      # (without a name: its members are the outer one's)
                outer.found += block.found
            else:
                outer.found.append(Datum("family", name, block.line, block.line))
                outer.found += [datum._replace(path=f"{name}.{datum.path}") for datum in block.found]
            continue
        if not code.endswith(";"):
            continue
        name = declared_name(code)
        if stack:
            if stack[-1].record and name:
                stack[-1].found.append(Datum("pad" if PLACEHOLDER.match(name) else "member", name, number,
                                             stack[-1].line))
        elif code.startswith("extern ") and name and not re.search(r"\w\(", code):
            run = data and data[-1].kind == "variable" and data[-1].line == number - 1
            data.append(Datum("variable", name, number, data[-1].group if run else number))
    return sorted(data, key=lambda datum: datum.line)


def comment_above(lines, number):
    """The first line of the comment that ends right above line 'number', or None."""
    at = number - 1
    if at < 0 or not lines[at].rstrip().endswith("*/"):
        return None
    while at >= 0:
        if lines[at].lstrip().startswith("/*"):
            return at
        if "/*" in lines[at]:
            return None     # (beside a declaration: that one's)
        at -= 1
    return None


def owner(path):
    """The structure a member's path starts in."""
    return path.split(".")[0]


def uncommented(text):
    """[Datum] of a header without a comment: beside the declaration or right above it; a structure's bytes without
    a name (pad_, unused_), in the structure's own."""
    lines = text.split("\n")
    left, explained = [], {}
    for datum in scan(text):
        above = comment_above(lines, datum.line)
        if datum.kind == "struct":
            explained[datum.path[len("struct."):]] = "" if above is None else "\n".join(lines[above:datum.line])
        if datum.kind == "pad":
            said = PLACEHOLDER.match(datum.path.rsplit(".", 1)[1]).group() + ":"
            if said not in explained.get(owner(datum.path), ""):
                left.append(datum)
        elif above is None and (datum.kind in ("struct", "family") or "/*" not in lines[datum.line]):
            left.append(datum)
    return left


def mirrored(path, mirrors):
    """The path of the member a host part's member goes with (mirrors: {structure: the one it copies})."""
    first, dot, rest = path.partition(".")
    if first in mirrors:
        return mirrors[first] + dot + rest
    return first[:-len("_host")] + dot + rest if first.endswith("_host") else None


def width_of(line):
    """The columns a line takes."""
    return len(line.expandtabs(TAB))


def block(text, indent):
    """'text' as a comment above a declaration, in lines of WIDTH columns, the ones after the first indented to it."""
    lines, line = [], indent + "/*"
    for word in text.split():
        if width_of(line) + 1 + len(word) > WIDTH - 3 and line.strip() not in ("/*", ""):
            lines.append(line)
            line = indent + "  "
        line += " " + word
    return lines + [line + " */"]


def beside(line, text, column):
    """The declaration 'line' with 'text' as a comment that starts at 'column', going on in lines under it."""
    indent = re.match(r"\s*", line).group()
    under = indent + " " * (column - width_of(indent) + 3)
    lines, now = [], line + " " * (column - width_of(line)) + "/*"
    for word in text.split():
        if width_of(now) + 1 + len(word) > WIDTH - 3 and not now.endswith("/*"):
            lines.append(now)
            now = under + word
        else:
            now += " " + word
    return lines + [now + " */"]


def apply(headers, descriptions, mirrors, source):
    """The headers' texts, a list, with the comment of each datum 'descriptions' ({path: text}) says; a path no header
    declares is refused."""
    used, written = set(), []
    for text in headers:
        lines = text.split("\n")
        data = scan(text)
        pads = {}
        for datum in data:
            if datum.kind == "pad":
                name = PLACEHOLDER.match(datum.path.rsplit(".", 1)[1]).group()
                pads.setdefault(owner(datum.path), set()).add(name)
        said = {}
        for datum in data:
            for path in (datum.path, mirrored(datum.path, mirrors)):
                if path in descriptions and datum.kind != "pad":
                    said[datum.line] = descriptions[path]
                    used.add(path)
                    break
        # (the column of each group: past its longest declaration that leaves room for a comment)
        columns = {}
        for datum in data:
            if datum.kind in ("member", "variable") and datum.line in said:
                width = width_of(lines[datum.line])
                if width + 2 <= FURTHEST:
                    columns[datum.group] = max(columns.get(datum.group, 0), width + 2)
        for datum in reversed(data):
            line, indent = lines[datum.line], re.match(r"\s*", lines[datum.line]).group()
            comment = said.get(datum.line)
            above = comment_above(lines, datum.line)
            if datum.kind == "struct":
                name = datum.path[len("struct."):]
                for pad in sorted(pads.get(name, ())):
                    path = f"{name}.{pad}"
                    if path not in descriptions:
                        continue
                    used.add(path)
                    explained = f"{pad}: {descriptions[path]}"
                    if comment is None and above is not None:
                        # (the decompile's own comment of a host part: the explanation goes on in it)
                        own = " ".join(part.strip() for part in lines[above:datum.line])
                        own = own.removeprefix("/*").removesuffix("*/").strip()
                        lines[above:datum.line] = block(f"{own.rstrip('.')}. {explained}", "")
                        above, comment = None, None
                        break
                    comment = f"{comment}. {explained}" if comment else explained
            if comment is None:
                if datum.kind == "variable" and above is not None:
                    lines.insert(datum.line, "")    # (a comment over all that follow, not this one's)
                continue
            if datum.kind in ("member", "variable") and not line.startswith("extern const void *") \
                    and width_of(line) + 2 <= FURTHEST:
                lines[datum.line:datum.line + 1] = beside(line, comment, columns[datum.group])
                if above is not None and datum.kind == "variable":
                    lines.insert(datum.line, "")
                continue
            lines[datum.line:datum.line] = ([""] if above is not None else []) + block(comment, indent)
        written.append("\n".join(lines))
    unknown = sorted(set(descriptions) - used)
    if unknown:
        raise SystemExit(f"{source}: describe lines of what no header declares: " + ", ".join(unknown[:20])
                         + (f" and {len(unknown) - 20} more" if len(unknown) > 20 else ""))
    return written
