"""
Name:        c_idioms.py
Description: over the written C: the shift helpers as C's operators, "do ... while (--count)" from a constant as a
             for, and "0u - x" of a narrow value as "-x" (memory.C_IDIOMS; off by default)
Version:     0.1.0
Created:     22-12-2026
Modified:    22-12-2026
Author:      Sebastian Toyos

Shifts: shl32(v, n) and shr32(v, n) are (uint32_t)v << (n & 31) and >> (arith.h), written so; the "& 31" goes
where n's type keeps it in 0..31.

Loops: "v = K; ... do { body; v--; } while (v != 0);" with K a constant other than 0 that v holds, v not written
by the body and read nowhere but in such loops, and no continue: the body runs K times, with v from K down to 1.
It is "for (v = K; v != 0; v--)", and "for (i = 0; i < K; i++)" where the body does not read v.

The other counted loops: "do { a; v--; b } while (v != 0);" with b not naming v nor leaving the loop, no continue,
v written by nothing else in the body, and v known not to be 0 on entry, is "for (; v != 0; v--) { a; b }" ("v = K"
in the header where it stands alone before the loop). v is not 0 when it was set to a constant other than 0, to a
halved value plus 1, inside "if (v != 0)" or after "if (v == 0) return/break;", or from a source the profile names
(C_IDIOMS["nonzero"]: the counts of the ROM's own lists, which the original's dbra would run 65536 times at 0).

Tables: a local pointer that only walks a table in such a loop ("p = table;", "p++" once, "p->member" elsewhere) is
the table indexed: "for (i = 0; i < count; i++)" and "p[i].member", or "table[i].member" where the table is typed.

Returns: a 16-bit variable returned by a function of 8 bits says "(uint8_t)" (compilers report the loss).

Arguments that only go back: a function the profile names (C_IDIOMS["handed_back"]) does nothing with its
argument but return it where it has nothing to do. A call that drops the result passes "0u", not a variable
nothing sets ("ignored"), which goes with its declaration when that was its last use.

Negation: "d = 0u - x;" with x of 16 bits or fewer is "d = -x;": x is promoted to int, which holds -x, and d gets
the same bits.
"""
import re
from pathlib import Path

try:
    from decompiler import c_widths
except ImportError:    # (run as a script)
    import c_widths

SHIFTS = {"shl32": "<<", "shr32": ">>"}
NAMES = ("i", "j", "k")


def info_of(types, scope, text):
    """The c_widths.Info of an expression's text, or None."""
    try:
        parser = c_widths.Parser(types, c_widths.tokens_of(text))
        node = parser.expression()
        if parser.at != len(parser.tokens):
            return None
        return c_widths.Evaluation(types, scope, set()).visit(node)
    except (c_widths.Invalid, SyntaxError, IndexError, TypeError, ValueError, RecursionError):
        return None


def closing(text, at):
    """Where the parenthesis opened at 'at' closes."""
    depth = 0
    for end in range(at, len(text)):
        depth += {"(": 1, ")": -1}.get(text[end], 0)
        if not depth:
            return end
    return None


def split_arguments(text):
    found, depth, start = [], 0, 0
    for at, char in enumerate(text):
        depth += (char in "([") - (char in ")]")
        if char == "," and not depth:
            found.append(text[start:at].strip())
            start = at + 1
    found.append(text[start:].strip())
    return found


def atom(text):
    """'text', in parentheses unless it binds tighter than any operator."""
    if re.fullmatch(r"\w+(?:(?:->|\.)\w+|\[[^\[\]]*\])*", text):
        return text
    opened = text.find("(")
    if opened >= 0 and re.fullmatch(r"\w*", text[:opened]) and closing(text, opened) == len(text) - 1:
        return text
    return f"({text})"


def shifts(types, scope, line):
    """The line with its shift helpers as operators; the count of them."""
    done = 0
    while True:
        found = None
        for found in re.finditer(r"\b(shl32|shr32)\(", line):
            pass    # (the last one has none inside it)
        if found is None:
            return line, done
        end = closing(line, found.end() - 1)
        if end is None:
            return line, done
        value, count = split_arguments(line[found.end():end])
        count = re.sub(r"^\(int\)", "", count)
        while count.startswith("(") and closing(count, 0) == len(count) - 1:
            count = count[1:-1]
        value_info, count_info = info_of(types, scope, value), info_of(types, scope, count)
        left = atom(value)
        if not (value_info and value_info.old == c_widths.U32) and not re.fullmatch(r"(?:0x[0-9A-Fa-f]+|\d+)u", value):
            left = f"(uint32_t){left}"
        within = count_info and count_info.old_range and 0 <= count_info.old_range[0] and count_info.old_range[1] <= 31
        right = atom(count) if within else f"({atom(count)} & 31u)"
        text = f"{left} {SHIFTS[found.group(1)]} {right}"
        before, after = line[:found.start()].rstrip(), line[end + 1:].lstrip()
        alone = (not before or before.endswith(("(", ",", "return")) or re.search(r"(?<![=!<>])=$|[-+|&^]=$", before)) \
            and after.startswith((";", ")", ","))
        if before.endswith("(") and re.search(r"\((?:u?int\d+_t|int|unsigned)\)$", before):
            alone = False
        line = line[:found.start()] + (text if alone else f"({text})") + line[end + 1:]
        done += 1


def negations(types, scope, line):
    found = re.fullmatch(r"(\t+)([\w>.\[\]*-]+) = 0u - ([\w>.\[\]-]+);", line)
    if found:
        info = info_of(types, scope, found.group(3))
        if info and info.old and info.old[0] == "i" and info.old[1] <= 16:
            return f"{found.group(1)}{found.group(2)} = -{found.group(3)};", 1
    return line, 0


def loops(scope, body):
    """body's counted loops as for; the count of them."""
    ends = {}    # counter -> [(do, while, init, decrement, constant)]
    for at, line in enumerate(body):
        found = re.match(r"(\t+)\} while \((\w+) != 0u?\);$", line)
        if not found:
            continue
        indent, name = found.groups()
        kind = scope.get(name)
        start = next((j for j in range(at, -1, -1) if body[j] == f"{indent}do"), None)
        if start is None or not kind or kind[0] != "i":
            continue
        inside = body[start + 2:at]
        steps = [j for j in range(start + 2, at) if re.match(rf"{indent}\t{name}(?:--| -= 1u?);$", body[j])]
        if len(steps) != 1 or steps[0] != at - 1 or any(re.search(r"\bcontinue\b", one) for one in inside) \
                or any(assigns(name, one) for j, one in enumerate(inside, start + 2) if j != steps[0]):
            continue
        init = None
        for j in range(start - 1, -1, -1):
            made = re.match(rf"{indent}{name} = (0x[0-9A-Fa-f]+|\d+)u?;$", body[j])
            if made:
                init, value = j, int(made.group(1), 0)
                break
            if re.search(rf"(?<![\w.>]){name}\b", body[j]) or not body[j].startswith(indent) \
                    or re.match(rf"{indent}(?:if|for|while|do|switch|case|default|else|\}})", body[j]):
                break
        width, signed = kind[1], kind[2]
        if init is None or not 0 < value < 1 << (width - signed):
            continue
        ends.setdefault(name, []).append((start, at, init, steps[0], value))
    # a counter is read nowhere else
    good = {}
    for name, found in ends.items():
        mine = set()
        for start, end, init, step, _ in found:
            mine.update(range(start + 2, end + 1))
            mine.add(init)
        others = [line for j, line in enumerate(body) if j not in mine
                  and re.search(rf"(?<![\w.>]){name}\b", line) and not re.match(r"\t(?:u?int\d+_t) ", line)]
        if not others:
            good[name] = found
    if not good:
        return body, 0
    used = {word for line in body for word in re.findall(r"(?<![\w.>])[a-z]\w*", line)}
    changes, drop, renamed, count = {}, set(), {}, 0
    for name, found in good.items():
        reads = [any(re.search(rf"(?<![\w.>]){name}\b", body[j]) for j in range(start + 2, end) if j != step)
                 for start, end, _, step, _ in found]
        index = name
        if not any(reads):
            free = [other for other in NAMES if other not in used]
            if free:
                index = free[0]
                used.add(index)
                renamed[name] = index
        for (start, end, init, step, value), read in zip(found, reads):
            indent = body[start][:-2]
            text = str(value) if value < 10 else f"0x{value:X}"
            changes[start] = (f"{indent}for ({name} = {text}; {name} != 0; {name}--)" if read else
                              f"{indent}for ({index} = 0; {index} < {text}; {index}++)")
            drop.update((init, step))
            changes[end] = f"{indent}}}"
            count += 1
    new = [changes.get(j, line) for j, line in enumerate(body) if j not in drop]
    for name, index in renamed.items():
        for j, line in enumerate(new):
            declared = re.match(r"(\t(?:u?int\d+_t) )(.*);$", line)
            if declared and re.search(rf"\b{name} = ", declared.group(2)):
                new[j] = declared.group(1) + re.sub(rf"\b{name} = ", f"{index} = ", declared.group(2)) + ";"
    return new, count


CONSTANT = r"(?:0x[0-9A-Fa-f]+|\d+)u?"


def nonzero_entry(body, start, name, sources):
    """Where the counter is set, and its source, when it cannot be 0 where the loop at 'start' is entered."""
    indent = body[start][:-2]
    for at in range(start - 1, -1, -1):
        line = body[at]
        made = re.match(rf"(\t+){name} = (.*);$", line)
        if made and made.group(1) == indent:
            source = made.group(2)
            if re.fullmatch(CONSTANT, source):
                return (at, source) if int(source.rstrip("u"), 0) else None
            if re.fullmatch(r"\(\w+ >> \d+\) \+ 1u", source) or any(re.fullmatch(one, source) for one in sources):
                return at, source
            return guarded(body, at, start, name) and (at, source)
        if assigns(name, line):
            return None
        if line.startswith(indent) and re.match(rf"{indent}(?:if|for|while|do|switch|case|default|else|\}})", line):
            break
    return guarded(body, 0, start, name) and (None, None)


def guarded(body, first, start, name):
    """Whether a test between body[first] and the loop keeps a counter of 0 out of it."""
    indent = body[start][:-2]
    for at in range(start - 1, first, -1):
        line = body[at]
        if assigns(name, line):
            return False
        if line == f"{indent[:-1]}if ({name} != 0u)" and body[at + 1] == f"{indent[:-1]}{{":
            return True
        if line == f"{indent}if ({name} == 0u)" and re.match(rf"{indent}\t(?:return\b.*|break);$", body[at + 2]) \
                and body[at + 3] == f"{indent}}}":
            return True
    return False


def counted(scope, body, sources):
    """body's "do ... while (v != 0)" as for, tables indexed; the counts of both."""
    loops_done = tables = 0
    at = 0
    while at < len(body):
        found = re.match(r"(\t+)\} while \((\w+) != 0u?\);$", body[at])
        at += 1
        if not found:
            continue
        indent, name = found.groups()
        end = at - 1
        start = next((j for j in range(end, -1, -1) if body[j] == f"{indent}do"), None)
        kind = scope.get(name)
        if start is None or not kind or kind[0] != "i":
            continue
        inside = range(start + 2, end)
        steps = [j for j in inside if re.match(rf"{indent}\t{name}(?:--| -= 1u?);$", body[j])]
        if len(steps) != 1 or any(re.search(r"\bcontinue\b", body[j]) or (j != steps[0] and assigns(name, body[j]))
                                  for j in inside):
            continue
        step = steps[0]
        if any(re.search(rf"(?<![\w.>]){name}\b|\bbreak\b", body[j]) for j in range(step + 1, end)):
            continue
        entry = nonzero_entry(body, start, name, sources)
        if not entry:
            continue
        init, source = entry
        header = f"{indent}for (; {name} != 0; {name}--)"
        alone = init == start - 1 and re.fullmatch(CONSTANT, source)
        if alone:
            value = int(source.rstrip("u"), 0)
            header = f"{indent}for ({name} = {value if value < 10 else f'0x{value:X}'}; {name} != 0; {name}--)"
        indexed = index_table(body, start, end, step, name, init, source, sources, kind[1])
        if indexed:
            body = indexed
            tables += 1
        else:
            body[start] = header
            body[end] = f"{indent}}}"
            del body[step]
            if alone:
                del body[init]
        loops_done += 1
        at = start + 1
    return body, loops_done, tables


def index_table(body, start, end, step, name, init, source, sources, width):
    """The loop with its table indexed by i, when a pointer does nothing but walk it; None otherwise."""
    indent = body[start][:-2]
    # (the count is read on every turn: a constant, or a ROM constant the counter holds whole)
    if init is None or not (re.fullmatch(CONSTANT, source)
                            or width >= 16 and re.fullmatch(r"[a-z]\w*", source)
                            and any(re.fullmatch(one, source) for one in sources)):
        return None
    for cursor_step in range(start + 2, end):
        found = re.match(rf"{indent}\t(\w+)(?:\+\+| \+= 1u?| = \1 \+ 1u?| = &\1\[1\]);$", body[cursor_step])
        if not found or found.group(1) == name:
            continue
        cursor = found.group(1)
        word = rf"(?<![\w.>]){cursor}\b"
        declaration = next((j for j, line in enumerate(body)
                            if re.match(rf"\t(?:const )?struct \w+ \*{cursor}(?: = NULL)?;$", line)), None)
        sets = [j for j in range(start) if re.match(rf"{indent}{cursor} = [^;]+;$", body[j])]
        if declaration is None or not sets:
            continue
        made = sets[-1]
        mine = {declaration, made, cursor_step, *range(start + 2, end)}
        if any(re.search(word, line) for j, line in enumerate(body) if j not in mine) \
                or any(re.search(word + r"(?!->|\[0\])", body[j]) for j in range(start + 2, end) if j != cursor_step) \
                or any(assigns(cursor, body[j]) for j in range(made + 1, end) if j != cursor_step):
            continue
        # the counter is this loop's alone
        counter = {init, step, end, *range(start + 2, end)}
        if any(re.search(rf"(?<![\w.>]){name}\b", line) for j, line in enumerate(body)
               if j not in counter and not re.match(r"\t(?:u?int\d+_t) ", line)) \
                or any(re.search(rf"(?<![\w.>]){name}\b", body[j]) for j in range(start + 2, end) if j != step):
            continue
        words = {w for line in body for w in re.findall(r"(?<![\w.>])[a-z]\w*", line)}
        index = next((other for other in NAMES if other not in words), None)
        if index is None:
            continue
        table = body[made].split(" = ", 1)[1][:-1]
        limit = source
        if re.fullmatch(CONSTANT, limit):
            limit = limit.rstrip("u")
        typed = re.fullmatch(r"[a-z]\w*", table) and not table.endswith("_data")
        base = table if typed else cursor
        new = list(body)
        for j in range(start + 2, end):
            new[j] = re.sub(word + r"(?:->|\[0\]\.)", f"{base}[{index}].", new[j])
        new[start] = f"{indent}for ({index} = 0; {index} < {limit}; {index}++)"
        new[end] = f"{indent}}}"
        # the index takes the counter's place in the declarations
        declared = next((j for j, line in enumerate(new)
                         if re.match(rf"\tu?int\d+_t (?:.*, )?{name} = ", line)), None)
        if declared is None:
            continue
        new[declared] = re.sub(rf"(?<![\w.>]){name} = ", f"{index} = ", new[declared])
        drop = {init, step, cursor_step}
        if typed:
            drop.update((made, declaration))
        return [line for j, line in enumerate(new) if j not in drop]
    return None


def handed_back(body, names):
    """body's calls of 'names' that drop the result with 0 for a variable nothing sets; the count of them."""
    done, unset = 0, set()
    for at, line in enumerate(body):
        found = re.fullmatch(rf"(\t+)({'|'.join(names)})\((?:\(u?int\d+_t\))?(ignored(?:_\d+)?)\);", line)
        if found and not (at and body[at - 1].endswith("=")):
            body[at] = f"{found.group(1)}{found.group(2)}(0u);"
            unset.add(found.group(3))
            done += 1
    for name in unset:
        word = rf"(?<![\w.>]){name}\b"
        uses = [at for at, line in enumerate(body) if re.search(word, line)]
        if len(uses) != 1:
            continue
        line = body[uses[0]]
        declared = re.fullmatch(r"(\tu?int\d+_t )(.*);", line)
        if declared:
            left = [one for one in declared.group(2).split(", ") if not re.match(rf"{name} = ", one)]
            body[uses[0]] = f"{declared.group(1)}{', '.join(left)};" if left else None
    return [line for line in body if line is not None], done


def assigns(name, line):
    """Whether the line writes 'name' or takes its address."""
    return re.search(rf"(?<![\w.>]){name}\b\s*(?:(?:[-+*/%&|^]|<<|>>)?=(?!=)|\+\+|--)|(?:\+\+|--)\s*{name}\b|&{name}\b",
                     line)


def rewrite(out_dir, include_dirs, keep=(), nonzero=(), handed=()):
    """Rewrites the .c files under 'out_dir'; 'keep' are the files (their ends) left as they are."""
    types = c_widths.Types()
    out_dir = Path(out_dir)
    headers = [path for directory in include_dirs for path in sorted(Path(directory).rglob("*.h"))]
    headers += sorted(out_dir.glob("*.h"))
    for path in headers * 2:
        types.read_file(path.read_text(encoding="utf-8", errors="replace"))
    counts = {"shifts": 0, "loops": 0, "negations": 0, "counted": 0, "tables": 0, "returns": 0, "handed": 0}
    for path in sorted(out_dir.rglob("*.c")):
        if "sound" in path.parts or any(path.relative_to(out_dir).as_posix().endswith(end) for end in keep):
            continue
        text = path.read_bytes().decode("ascii")
        newline = "\r\n" if "\r\n" in text else "\n"
        lines = text.split(newline)
        before = list(lines)
        for name, head, first, end in reversed(list(c_widths.functions_of(lines))):
            if name not in types.functions:
                continue
            body = lines[first:end]
            scope = dict(types.functions[name][1])
            for line in body:
                try:
                    _, declarations = c_widths.parse_line(types, line, types.functions[name][0])
                except (SyntaxError, IndexError, TypeError, ValueError):
                    continue
                scope.update((n, kind) for n, kind, _ in declarations)
            result = types.functions[name][0]
            for number, line in enumerate(body):
                returned = re.fullmatch(r"(\t+)return (\w+);", line)
                if returned and result and result[:2] == ("i", 8) and (scope.get(returned.group(2)) or ())[:2] == ("i", 16):
                    line = body[number] = f"{returned.group(1)}return (uint8_t){returned.group(2)};"
                    counts["returns"] += 1
                line, done = shifts(types, scope, line)
                counts["shifts"] += done
                body[number], done = negations(types, scope, line)
                counts["negations"] += done
            body, done = loops(scope, body)
            counts["loops"] += done
            body, done, indexed = counted(scope, body, nonzero)
            counts["counted"] += done
            counts["tables"] += indexed
            if handed:
                body, done = handed_back(body, handed)
                counts["handed"] += done
            lines[first:end] = body
        if lines != before:
            path.write_bytes(newline.join(lines).encode("ascii"))
    return counts


if __name__ == "__main__":    # (py c_idioms.py DIR INCLUDE_DIR...: a copy rewritten in place)
    import sys
    print(rewrite(sys.argv[1], sys.argv[2:], ("system/coins.c", "board_memory_tests.c")))
