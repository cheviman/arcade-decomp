"""A walk of an array of records that starts at its first record (memory.STATE_RING_RECORDS, STATE_RING_OFFSETS).

Where the program starts a walk of an array of the state's records one record early and steps the pointer before it
reads it, the rule finds the record before the array (FunctionWriter.place_in: `&screen->projected_segments[-1]`), and
a pointer before an array is undefined in C. This rewrites such a walk in the function's printed lines: the pointer
starts at the array's first record (`[0]`) and the step goes to the end of each turn of the loop: the for's header
(`for (;; projected_segment++)`), a while that steps it (`while (view_record->scale == 0u) view_record++;`), or a for
that tests the do's condition at the end. Same behaviour, no pointer before the array.

A start of the record before one of a ring (ring_offset_place: `&screen->road_segments[i] - 1`, before the array where
i is 0) goes round the ring instead (`&screen->road_segments[(i - 1u) & 0x7Fu]`, the mask of the loop's step): the
loop's first use of the pointer is its step round the ring, which lands on the same record from either start, and the
loop is left as it is. A start that steps back by more than one (`] - 2`) refuses.

After the starts, a `V--;` that undoes a walk's pointer before a loop that steps it first is removed and the loop
rotated as the `[-1]` case does. A `V--;` whose loop does not match, or whose do has a `continue;`, is left as it is:
a step back can be a move inside the array.

What is checked (each stops the decompile): the line is exactly the assignment of the start to one variable; between
it and the loop only simple lines that do not mention the variable; the loop is a `for (;;)` or a `do` whose body
steps the variable first, with no label in it and no other mention of the variable before the step; and a do whose
body has more than the step refuses when any line of it is a `continue;`, since the step would then be skipped. A
ring's start refuses where the loop's first use of the pointer is not its step round the ring
(`V = &X[(V - X + 1) & M];`, of the same array). A start left anywhere else in the function is refused too: no record
before the array of these rules reaches the C."""
import re

START_RE = re.compile(r"^(?P<pad>\t+)(?P<name>[A-Za-z_]\w*) = (?P<start>&[\w.>-]+\[-1\]);$")
RING_RE = re.compile(r"&([\w>.-]+?)\[(.*)\] - 1")
RING_BACK_RE = re.compile(r"\] - \d+$")
LABEL_RE = re.compile(r"^[A-Za-z_]\w*:;?$")
KEYWORDS = ("if ", "if(", "for ", "for(", "while ", "while(", "do", "switch", "return", "goto ",
            "break;", "continue;", "{", "}", "case ", "default:")
BEFORE = "[-1]"
NEUTRAL = "+-<>&|^?=!~,"


def refuse(function, reason):
    raise SystemExit(f"STATE_RING_RECORDS: {function}: {reason}")


def is_label(line):
    """Whether the line is a C label (not `default:`)."""
    text = line.lstrip("\t")
    return LABEL_RE.match(text) is not None and text != "default:"


def is_simple(line, pad):
    """Whether the line is a statement at exactly the depth of 'pad': it ends with ';', is not a label, and its
    text after the pad does not start with a keyword, a brace or a case."""
    if not line.startswith(pad) or line[len(pad):len(pad) + 1] == "\t" or not line.endswith(";"):
        return False
    if is_label(line):
        return False
    return not any(line[len(pad):].startswith(word) for word in KEYWORDS)


def mentions(line, name):
    """Whether the line mentions the variable 'name', and not a member of the same name."""
    return re.search(rf"(?<![\w.>]){re.escape(name)}\b", line) is not None


def find_start(lines, starts):
    """The index of the first line that contains one of 'starts', and that start, or None."""
    for index, line in enumerate(lines):
        for start in starts:
            if start in line:
                return index, start
    return None


def loop_closing(lines, index, pad, kind, function, name):
    """The index of the closing line of the loop whose '{' is at 'index', or a refusal."""
    if index >= len(lines) or lines[index] != pad + "{":
        refuse(function, f"{name}: the loop's body does not open with a '{{'")
    depth = index + 1
    while depth < len(lines) and lines[depth].startswith(pad + "\t"):
        depth += 1
    if depth >= len(lines):
        refuse(function, f"{name}: the loop has no closing line")
    line = lines[depth]
    if kind == "for":
        if line != pad + "}":
            refuse(function, f"{name}: the loop's closing line is not a '}}'")
    elif not (line.startswith(pad + "} while (") and line.endswith(");")):
        refuse(function, f"{name}: the loop's closing line is not a '}} while (...);'")
    return depth


def find_loop(lines, index, pad, name, function):
    """The indices of the loop's line, of its '{' and of its closing line, or a refusal."""
    depth = index + 1
    while depth < len(lines) and is_simple(lines[depth], pad) and not mentions(lines[depth], name):
        depth += 1
    if depth >= len(lines):
        refuse(function, f"{name}: no loop steps it after the assignment")
    opening = lines[depth]
    if opening == pad + "for (;;)":
        kind = "for"
    elif opening == pad + "do":
        kind = "do"
    else:
        refuse(function, f"{name}: no loop steps it after the assignment")
    return depth, depth + 1, loop_closing(lines, depth + 1, pad, kind, function, name)


def body_step(body, pad, name, function):
    """The index in 'body' of the step line, which must be the body's first mention of 'name'; a label refuses."""
    for line in body:
        if is_label(line):
            refuse(function, f"{name}: a label in the loop's body")
    for index, line in enumerate(body):
        if not mentions(line, name):
            if not is_simple(line, pad + "\t"):
                refuse(function, f"{name}: the loop's body does not step it first")
            continue
        if line != pad + "\t" + name + "++;":
            refuse(function, f"{name}: the loop's body does not step it first")
            return index
        return index
    refuse(function, f"{name}: the loop's body never steps it")


def rewrite(lines, index, start, function, negated):
    """The lines with the walk that starts at line 'index' rewritten, or a refusal."""
    match = START_RE.match(lines[index])
    if match is None or match.group("start") != start:
        refuse(function, f"{start}: the line is not the assignment of it to one variable")
    name = match.group("name")
    pad = match.group("pad")
    lines = lines[:index] + [pad + name + " = " + start[:-len(BEFORE)] + "[0];"] + lines[index + 1:]
    opening, brace, closing = find_loop(lines, index, pad, name, function)
    body = lines[opening + 2:closing]
    step = body_step(body, pad, name, function)
    if lines[opening] == pad + "for (;;)":
        lines = lines[:opening] + [pad + f"for (;; {name}++)"] + lines[opening + 1:opening + 2 + step] \
                + lines[opening + 3 + step:]
        return lines
    condition = lines[closing][len(pad) + len("} while ("):-len(");")]
    if len(body) == 1:
        lines = lines[:opening] + [pad + f"while ({condition})", pad + "\t" + name + "++;"] + lines[closing + 1:]
        return lines
    for line in body:
        if re.search(r"\bcontinue\b", line):
            refuse(function, f"{start}: the do loop's body has a continue;")
    lines = (lines[:opening]
             + [pad + f"for (;; {name}++)", pad + "{"]
             + body[:step] + body[step + 1:]
             + [pad + "\t" + f"if ({negated(condition)})", pad + "\t\t" + "break;", pad + "}"]
             + lines[closing + 1:])
    return lines


def needs_parens(index):
    """Whether the index 'index' needs parentheses when it is subtracted by one: a character outside any (...) or
    [...] pair that is not neutral."""
    depth = 0
    for char in index.replace("->", ""):
        if char in "([":
            depth += 1
        elif char in ")]":
            depth -= 1
        elif depth == 0 and char in NEUTRAL:
            return True
    return False


def rewrite_ring(lines, index, start, function):
    """The lines with the ring start at line 'index' rewritten, or a refusal."""
    match = re.match(r"^(?P<pad>\t+)(?P<name>[A-Za-z_]\w*) = (?P<start>.+);$", lines[index])
    if match is None or match.group("start") != start:
        refuse(function, f"{start}: the line is not the assignment of it to one variable")
    name = match.group("name")
    pad = match.group("pad")
    ring = RING_RE.match(start)
    if ring is None:
        refuse(function, f"{start}: not a ring start")
    array, inner = ring.group(1), ring.group(2)
    index_text = f"({inner})" if needs_parens(inner) else inner
    depth = index + 1
    while depth < len(lines) and is_simple(lines[depth], pad) and not mentions(lines[depth], name):
        depth += 1
    if depth >= len(lines):
        refuse(function, f"{name}: no loop steps it after the assignment")
    opening = lines[depth]
    # (a for whose header steps another walk's pointer, as the [-1] case leaves it: for (;; projected_segment++))
    stepping = re.fullmatch(r"for \(;; (\w+)\+\+\)", opening[len(pad):]) if opening.startswith(pad) else None
    if opening not in (pad + "do", pad + "for (;;)") and (stepping is None or stepping.group(1) == name):
        refuse(function, f"{name}: no loop steps it after the assignment")
    kind = "do" if opening == pad + "do" else "for"
    brace = depth + 1
    if brace >= len(lines) or lines[brace] != pad + "{":
        refuse(function, f"{name}: the loop's body does not open with a '{{'")
    closing = loop_closing(lines, brace, pad, kind, function, name)
    body = lines[brace + 1:closing]
    for line in body:
        if is_label(line):
            refuse(function, f"{name}: a label in the loop's body")
    step_line = None
    for line in body:
        if mentions(line, name):
            step_line = line
            break
        if not is_simple(line, pad + "\t"):
            refuse(function, f"{name}: the loop's body does not step it round the ring first")
    if step_line is None:
        refuse(function, f"{name}: the loop's body never steps it")
    step_match = re.match(
        rf"^{pad}\t{re.escape(name)} = &{re.escape(array)}\[\({re.escape(name)} - {re.escape(array)} \+ 1\) & "
        rf"(?P<mask>0x[0-9A-Fa-f]+u|\d+u?)\];$", step_line)
    if step_match is None:
        refuse(function, f"{name}: the loop's body does not step it round the ring")
    mask = step_match.group("mask")
    number = int(mask.rstrip("u"), 16 if mask.lower().startswith("0x") else 10)
    if number & (number + 1):
        # (((I - 1) & M) + 1) & M is I & M only where M is a power of two less one
        refuse(function, f"{name}: the ring's mask {mask} is not a power of two less one")
    lines = lines[:index] + [pad + name + f" = &{array}[({index_text} - 1u) & {mask}];"] + lines[index + 1:]
    return lines


def undo_back(lines, name, negated):
    """The lines with every 'name--;' that undoes a walk's pointer before a loop that steps it first removed and the
    loop rotated; a line whose loop does not match is left as it is."""
    changed = True
    while changed:
        changed = False
        for index, line in enumerate(lines):
            stripped = line.lstrip("\t")
            if stripped != name + "--;":
                continue
            pad = line[:len(line) - len(stripped)]
            depth = index + 1
            while depth < len(lines) and is_simple(lines[depth], pad) and not mentions(lines[depth], name):
                depth += 1
            if depth >= len(lines):
                continue
            opening = lines[depth]
            if opening not in (pad + "do", pad + "for (;;)"):
                continue
            kind = "do" if opening == pad + "do" else "for"
            brace = depth + 1
            if brace >= len(lines) or lines[brace] != pad + "{":
                continue
            try:
                closing = loop_closing(lines, brace, pad, kind, "x", name)
            except SystemExit:
                continue
            body = lines[brace + 1:closing]
            try:
                step = body_step(body, pad, name, "x")
            except SystemExit:
                continue
            if kind == "for":
                lines = lines[:index] + lines[index + 1:depth] \
                        + [pad + f"for (;; {name}++)"] + lines[depth + 1:depth + 2 + step] \
                        + lines[depth + 3 + step:closing + 1] + lines[closing + 1:]
            else:
                condition = lines[closing][len(pad) + len("} while ("):-len(");")]
                if len(body) == 1:
                    lines = lines[:index] + lines[index + 1:depth] \
                            + [pad + f"while ({condition})", pad + "\t" + name + "++;"] + lines[closing + 1:]
                else:
                    has_continue = any(re.search(r"\bcontinue\b", bline) for bline in body)
                    if has_continue:
                        continue
                    lines = lines[:index] + lines[index + 1:depth] \
                            + [pad + f"for (;; {name}++)", pad + "{"] \
                            + body[:step] + body[step + 1:] \
                            + [pad + "\t" + f"if ({negated(condition)})", pad + "\t\t" + "break;", pad + "}"] \
                            + lines[closing + 1:]
            changed = True
            break
    return lines


def rotated(body, starts, function, negated=None):
    """The function's lines with every walk of a ring record that starts at the record before the array rewritten to
    start at the array's first record and to step the pointer at the end of each turn."""
    if negated is None:
        negated = lambda text: f"!({text})"
    lines = list(body)
    walked = []
    while True:
        found = find_start(lines, starts)
        if found is None:
            break
        index, start = found
        if RING_BACK_RE.search(start) and not start.endswith("] - 1"):
            refuse(function, f"{start}: the start steps back by more than one")
        if start.endswith("] - 1"):
            match = re.match(r"^(?P<pad>\t+)(?P<name>[A-Za-z_]\w*) = (?P<start>.+);$", lines[index])
            if match is None or match.group("start") != start:
                refuse(function, f"{start}: the line is not the assignment of it to one variable")
            lines = rewrite_ring(lines, index, start, function)    # (its steps back are not an array walk's)
        else:
            match = START_RE.match(lines[index])
            if match is None or match.group("start") != start:
                refuse(function, f"{start}: the line is not the assignment of it to one variable")
            walked.append(match.group("name"))
            lines = rewrite(lines, index, start, function, negated)
    for name in walked:
        lines = undo_back(lines, name, negated)
    return lines
