"""
Name:        dead_arguments.py
Description: memory.DEAD_ARGUMENTS: parameters whose value their function never reads (it writes over it first, or
             only reads back what it has written) go, with the argument of every call
Version:     0.1.0
Created:     22-12-2026
Modified:    22-12-2026
Author:      Sebastian Toyos
"""
import re
from collections import Counter

SIMPLE = re.compile(r"\s*(?:&?[\w.]+(?:->[\w.]+)*|0x[0-9A-Fa-f]+u?|\d+u?)\s*")


def stop(reason):
    raise SystemExit(f"DEAD_ARGUMENTS: {reason}")


def arguments(text, start):
    """([argument], the place of the ')') of the list that opens right before 'start'."""
    found, depth, last = [], 0, start
    for place in range(start, len(text)):
        if text[place] == "(":
            depth += 1
        elif text[place] == ")":
            if not depth:
                return found + [text[last:place]], place
            depth -= 1
        elif text[place] == "," and not depth:
            found.append(text[last:place])
            last = place + 1
    stop("an argument list that does not end")


def without(chunk, name, position, counts):
    """A function's text with no argument at 'position' of its calls of 'name', and no local left with no use."""
    gone, place = [], 0
    pattern = re.compile(rf"(?<![\w.>]){name}\(")
    while True:
        match = pattern.search(chunk, place)
        if not match:
            break
        place = match.end()
        line = chunk[chunk.rfind("\n", 0, match.start()) + 1:match.start()]
        if line.lstrip().startswith(("/*", "*")) or "   " == line[:3]:
            continue
        found, end = arguments(chunk, place)
        if re.match(r"\w", line):    # (the definition or a prototype)
            continue
        argument = found[position]
        if not SIMPLE.fullmatch(argument):
            stop(f"a call of {name} hands {argument.strip()}, which may do something")
        gone.append(argument.strip().lstrip("&"))
        found = found[:position] + found[position + 1:]
        chunk = chunk[:place] + ", ".join(part.strip() for part in found) + chunk[end:]
        counts["arguments gone"] += 1
    for local in dict.fromkeys(gone):
        if not re.fullmatch(r"[A-Za-z_]\w*", local):
            continue
        uses = [match.start() for match in re.finditer(rf"(?<![\w.>]){local}\b", re.sub(r"(?s)/\*.*?\*/", "", chunk))]
        if len(uses) != 1:
            continue    # (still used; a parameter or a name of the file is left as it is)

        def cut(match):
            names = [part for part in match[2].split(", ") if not re.match(rf"\**{local}\b", part)]
            return f"{match[1]}{', '.join(names)};\n" if names else ""

        chunk, found = re.subn(rf"(?m)^(\t+(?:u?int\d+_t|struct \w+) )([^;()]*(?<![\w.>]){local}\b[^;()]*);\n", cut, chunk)
        counts["locals gone"] += found
    return chunk


def rewrite(out_dir, dead):
    """'dead' {function: the parameter's name}; returns the counts."""
    counts = Counter()
    paths = [path for path in sorted(out_dir.rglob("*.c")) if "sound" not in path.parts and path.name != "projection.c"]
    header = out_dir / "game.h"
    texts = {path: path.read_text(encoding="ascii") for path in [*paths, header]}
    for name, parameter in dead.items():
        position, kind = None, None
        for path in paths:
            match = re.search(rf"(?m)^[\w \*]*?\b{name}\(([^;{{]*)\)\n\{{\n", texts[path])
            if match:
                params = [part.strip() for part in match[1].split(",")]
                position = next(number for number, part in enumerate(params) if re.search(rf"\b{parameter}$", part))
                kind = params[position][:-len(parameter)]
                left = params[:position] + params[position + 1:]
                texts[path] = texts[path][:match.start(1)] + (", ".join(left) or "void") + texts[path][match.end(1):]
                body = match.start(1) + len(", ".join(left) or "void") + len(")\n{\n")
                # (the function's own use of the name is of a local now)
                texts[path] = texts[path][:body] + f"\t{kind}{parameter} = 0;\n" + texts[path][body:]
                break
        if position is None:
            stop(f"no definition of {name}")
        texts[header], found = re.subn(rf"(?m)^([\w \*]*?\b{name}\()([^;{{]*)(\);)$", lambda match: match[1] + (
            ", ".join(part.strip() for index, part in enumerate(match[2].split(",")) if index != position) or "void")
            + match[3], texts[header])
        if found != 1:
            stop(f"{found} prototypes of {name}")
        for path in paths:
            if re.search(rf"(?<![\w.>]){name}\b(?!\()", re.sub(r"(?s)/\*.*?\*/", "", texts[path])) and path.name != "table.c":
                stop(f"{path.name}: {name} is named without being called")
            texts[path] = "".join(without(part, name, position, counts)
                                  for part in re.split(r"(?m)(?<=^\}\n)", texts[path]))
        counts["parameters gone"] += 1
    for path, text in texts.items():
        if text != path.read_text(encoding="ascii"):
            path.write_text(text, encoding="ascii")
    return counts
