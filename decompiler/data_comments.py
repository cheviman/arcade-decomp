"""
Name:        data_comments.py
Description: the comments of the headers' data: each structure, member, variable and table with what it holds
Version:     0.3.0
Created:     28-12-2026
Modified:    01-01-2027
Author:      Sebastian Toyos

license:BSD-3-Clause

symbols.txt says what each datum the headers declare holds, in a line of its own ("describe PATH TEXT"), and the
decompile writes it beside the declaration (above a structure and a table), last of all, over the header as it stands: nothing but comments and the
blank lines around them changes. The path is the C's:

    describe struct.race TEXT              the structure
    describe race.stage_count TEXT         its member
    describe object.aurora TEXT            a family's view inside a structure
    describe object.aurora.countdown TEXT  its member
    describe race.pad_ TEXT                what its bytes without a name (pad_, pad_N) are, once, in the comment of the
                                           structure or of the family's view (object.aurora.pad_)
    describe course_records TEXT           a table or a variable

A structure may be named without its "struct." where nothing else has that name (noise_report.py's lists do). A table
the game loads by name is a pointer and a macro (extern const void *NAME_data; #define NAME ...): it is NAME. A datum
that has a comment beside it already keeps that one and takes no line: it is said. A comment above a variable stays;
only the variable that takes a comment of its own is set apart from it. With no line at all, the header is left as it
is.

The slots of a host part (unused_, UNUSED_SLOTS) are told once as pad_ is, and a comment over several variables is set
apart from the first of them (SET_APART), unless the decompile says no: then a member named unused_ takes a line of its
own, as any other, and the header is left as it is where nothing is described. A host part (struct STRUCT_host, union object_host) and
the state's host copy (memory.HOST's) hold the same members as the structure they go with: a member of theirs without
a line of its own takes that member's. A path no header declares stops the decompile. noise_report.py counts what has
no comment (uncommented_data): with the same scan where the game's profile says so (DATA_COMMENTS), or with its own.
"""
import re
from typing import NamedTuple

WIDTH = 120             # the columns a comment's lines take at most
TAB = 4
FURTHEST = 60           # the column the comments of a structure's members start at, at most: a longer declaration's
                        # goes above it
PADDING = re.compile(r"pad_[0-9A-F]*$")    # a member that is only bytes without a name
SLOTS = re.compile(r"(pad|unused)_")       # with UNUSED_SLOTS, one that is that or a host part's slot
UNUSED_SLOTS = True     # a member named unused_ is a slot nothing uses, told once in its structure's comment, as pad_
SET_APART = True        # a comment over several variables, none of them described, is set apart from the first
PATH = re.compile(r"[A-Za-z_]\w*(?:\.\w+)*")
OPENS = re.compile(r"(?:extern )?(struct|union)(?: (\w+))?$")


def padding(name):
    """What a member that is only bytes without a name is called ("pad_", "unused_"), or None for any other."""
    found = (SLOTS if UNUSED_SLOTS else PADDING).match(name)
    return None if found is None else found.group() if UNUSED_SLOTS else "pad_"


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
                stack[-1].found.append(Datum("pad" if padding(name) else "member", name, number,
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
            said = padding(datum.path.rsplit(".", 1)[1]) + ":"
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


def code_of(text):
    """A header without its comments, the spaces before them and its blank lines: what no comment may change."""
    return "\n".join(line.rstrip() for line in re.sub(r"/\*.*?\*/", "", text, flags=re.S).split("\n") if line.strip())


def as_declared(descriptions, headers, source):
    """'descriptions' with each structure named without "struct." under its path."""
    paths = {datum.path for text in headers for datum in scan(text)}
    named = {}
    for path, text in descriptions.items():
        if path not in paths and "struct." + path in paths:
            path = "struct." + path
        if path in named:
            raise SystemExit(f"{source}: {path} is described twice")
        named[path] = text
    return named


def apply(headers, descriptions, mirrors, source, report=print):
    """The headers' texts, a list, with the comment of each datum 'descriptions' ({path: text}) says; a path no header
    declares is refused."""
    descriptions = as_declared(descriptions, headers, source)
    used, written, kept = set(), [], []
    for text in headers:
        lines = text.split("\n")
        data = scan(text)
        # (who has such bytes, and what they are called: the structure or the view they are in, and the structure
        # itself for those of its views)
        pads = {}
        for datum in data:
            if datum.kind == "pad":
                inside, name = datum.path.rsplit(".", 1)
                for holder in (inside, owner(datum.path)):
                    pads.setdefault(holder, set()).add(padding(name))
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
            if comment is not None and datum.kind != "struct" and "/*" in line:
                kept.append(datum.path)
                continue
            name = datum.path.removeprefix("struct.")
            for pad in sorted(pads.get(name, ())) if datum.kind in ("struct", "family") else ():
                path = f"{name}.{pad}"
                if path not in descriptions:
                    continue
                used.add(path)
                explained = f"{pad}: {descriptions[path]}"
                if comment is None and above is not None:
                    # (a comment the header has there already: the explanation goes on in it)
                    own = " ".join(part.strip() for part in lines[above:datum.line])
                    own = own.removeprefix("/*").removesuffix("*/").strip()
                    lines[above:datum.line] = block(f"{own.rstrip('.')}. {explained}", indent)
                    above = None
                    break
                comment = f"{comment}. {explained}" if comment else explained
            if comment is None:
                if SET_APART and datum.kind == "variable" and above is not None:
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
        if code_of(written[-1]) != code_of(text):
            raise SystemExit(f"{source}: the comments changed more than comments")
    unknown = sorted(set(descriptions) - used)
    if unknown:
        raise SystemExit(f"{source}: describe lines of what no header declares: " + ", ".join(unknown[:20])
                         + (f" and {len(unknown) - 20} more" if len(unknown) > 20 else ""))
    if kept:
        report(f"comments:   {len(kept)} of the described data have a comment already, which stays: "
               + ", ".join(kept[:10]) + (" ..." if len(kept) > 10 else ""))
    return written
