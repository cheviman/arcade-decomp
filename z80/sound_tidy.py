# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        sound_tidy.py
Description: general rules that take the processor's ways out of a Z80 sound program's C: kept copies, count-down
             loops, carries and shifts, bytes packed in words and casts
Version:     0.1.0
Created:     22-12-2026
Modified:    22-12-2026
Author:      Sebastian Toyos

Over the C's text once the profile's own lines are in (game_profile.SOUND_TIDY, off by default). No rule adds, takes or
moves a timing call; each keeps what the C computes. In this order:
    copies   a local every one of whose values is another local's, read where that one has not changed, is that one
    loops    for (;;) that counts a local down from a number to 0 and nothing else reads it is a counted for
    bits     shifts, masks and the carry between them are followed bit by bit and written as what they come to; a byte
             added to a word's high byte is that addition; a byte kept in a word's high half is a byte
    casts    a cast that changes nothing goes; a word that only ever holds a byte is a byte
"""
import functools
import re

from z80 import screens

TIMING = re.compile(r"\s*(?:z80_block|z80_cycles|interrupts_on|interrupts_on_after_block|interrupts_off|retune_past_voices|"
                    r"vibrato_past_voices)\(")
WIDTHS = {"uint8_t": 8, "uint16_t": 16, "uint32_t": 32, "int8_t": -8, "int16_t": -16, "int32_t": -32, "bool": 1}


def code(line):
    return re.sub(r"/\*.*?\*/", "", line).strip()


def indent(line):
    return len(line) - len(line.lstrip("\t"))


def mentions(name, text):
    return re.search(rf"(?<![\w.])(?<!->){name}\b", text) is not None


class Function:
    def __init__(self, text):
        found = screens.FUNCTION.match(text)
        self.head = (found["comment"] or "") + found["returns"]
        self.name, self.params = found["name"], found["params"]
        self.declarations, self.body = screens.split_body(found["body"])

    def text(self):
        return (f"{self.head}{self.name}({self.params})\n{{\n"
                + (self.declarations + "\n\n" if self.declarations else "") + "\n".join(self.body) + "\n}\n")

    def locals(self):
        return screens.local_names(self.declarations)

    def types(self):
        """{local or parameter: its C type}."""
        out = {}
        for param in self.params.split(", ") if self.params != "void" else ():
            found = re.search(r"(\w+)$", param)
            out[found[1]] = param[:found.start()].strip()
        for line in self.declarations.split("\n"):
            found = screens.LOCAL.match(line)
            for item in found[2].split(", ") if found else ():
                name = screens.local_name(item)
                if name:
                    stars = re.match(r"[\s*]*(?:const\s*\*\s*)*", item)[0].replace(" ", "")
                    out[name] = found[1].strip() + (" " + stars if stars else "")
        return out

    def drop(self, name):
        self.declarations = screens.drop_local(self.declarations, name)


# the body as a tree, and what is read after each line

def parse(body):
    """[node]: ("line", at), ("if", at, then, other), ("loop", at, body, tail), ("switch", at, body)."""
    def block(at):
        """The statement at body[at] (after a control line: a braced block or one statement): (nodes, past it)."""
        if code(body[at]) == "{":
            nodes, at = sequence(at + 1)
            return nodes, at + 1
        node, at = statement(at)
        return [node], at

    def statement(at):
        line = code(body[at])
        if re.match(r"if \(", line):
            then, past = block(at + 1)
            other = None
            if past < len(body) and code(body[past]) == "else":
                other, past = block(past + 1)
            elif past < len(body) and code(body[past]).startswith("else if"):
                raise SystemExit(f"sound_tidy: an else if it does not read: {body[past]}")
            return ("if", at, then, other), past
        if re.match(r"(?:for|while) \(", line):
            inner, past = block(at + 1)
            return ("loop", at, inner, None), past
        if line == "do":
            inner, past = block(at + 1)
            if code(body[past - 1]).startswith("} while ("):
                return ("loop", at, inner, past - 1), past
            raise SystemExit(f"sound_tidy: a do without its while: {body[past - 1]}")
        if line.startswith("switch ("):
            inner, past = block(at + 1)
            return ("switch", at, inner), past
        return ("line", at), at + 1

    def sequence(at):
        nodes = []
        while at < len(body) and not (code(body[at]) == "}" or code(body[at]).startswith("} while")):
            if not code(body[at]):
                at += 1
                continue
            if code(body[at]) == "{":
                inner, past = block(at)
                nodes += inner
                at = past
                continue
            node, at = statement(at)
            nodes.append(node)
        return nodes, at

    return sequence(0)[0]


def target(line):
    """(variable, operator, value) of a line that puts something in a plain variable."""
    found = re.match(r"(\w+) (=|\+=|-=|&=|\|=|\^=|<<=|>>=) (.*);$", line)
    if found:
        return found[1], found[2], found[3]
    found = re.match(r"(\w+)(\+\+|--);$", line)
    return (found[1], found[2], "") if found else None


@functools.lru_cache(maxsize=None)
def words(text):
    """The plain names in 'text' (no member of a structure)."""
    return frozenset(re.findall(r"(?<![\w.])(?<!->)[A-Za-z_]\w*", text))


def uses_and_kill(line, names):
    put = target(line)
    text, kill = line, None
    if put and put[0] in names:
        if put[1] == "=":
            text, kill = put[2], put[0]
    return names & words(text), kill


def live_after(function):
    """{line number: the locals something may read once that line has run}."""
    body, names = function.body, set(function.locals()) | set(function.types())
    after = {}

    def through(nodes, live, leave, again):
        for index in range(len(nodes) - 1, -1, -1):
            live = one(nodes[index], live, leave, again)
        return live

    def reads(at):
        return uses_and_kill(code(body[at]), names)[0]

    def one(node, live, leave, again):
        kind, at = node[0], node[1]
        if kind == "line":
            line = code(body[at])
            if line.startswith("return"):
                after[at] = set()
                return reads(at)
            if line == "break;":
                after[at] = set(leave)
                return set(leave)
            if line == "continue;":
                after[at] = set(again)
                return set(again)
            after[at] = set(live)
            used, kill = uses_and_kill(line, names)
            return (live - {kill}) | used
        if kind == "if":
            then = through(node[2], live, leave, again)
            other = through(node[3], live, leave, again) if node[3] is not None else live
            after[at] = then | other
            return then | other | reads(at)
        if kind == "loop":
            tail = node[3]
            head = reads(at) if tail is None else reads(tail)
            entry = head
            while True:
                end = entry | (reads(tail) | live if tail is not None else set())
                found = through(node[2], end, live, end) | head
                if tail is None and code(body[at]) != "for (;;)":
                    found |= live
                if found <= entry:
                    break
                entry |= found
            after[at] = set(entry)
            return entry | (reads(at) if tail is None else set())
        # a switch: from each label to its end
        entry, run = set(), set(live)
        for child in node[2][::-1]:
            run = one(child, run, live, again)
            if child[0] == "line" and re.match(r"(?:case .*|default):$", code(body[child[1]])):
                entry |= run
        if not any(code(body[child[1]]) == "default:" for child in node[2]):
            entry |= live
        after[at] = set(entry)
        return entry | reads(at)

    through(parse(body), set(), set(), set())
    return after


def region(body, at):
    level = indent(body[at])
    end = at + 1
    while end < len(body) and (not body[end] or indent(body[end]) >= level):
        end += 1
    return end


def writes(line, name):
    return bool(re.match(rf"{name} *(?:(?:[-+&|^]|<<|>>)?=(?!=)|\+\+|--)", line) or re.search(rf"&{name}\b", line))


# copies

def copies(function, kept=()):
    """(kept: locals whose name says more than the one they are a copy of, game_profile.SOUND_KEPT_COPIES)"""
    changed = True
    while changed:
        changed = False
        types = function.types()
        for name in function.locals():
            if name in kept:
                continue
            body = function.body
            defs, reads = {}, []
            fine = True
            for number, line in enumerate(body):
                text = code(line)
                if not mentions(name, text):
                    continue
                put = target(text)
                if put and put[0] == name:
                    if put[1] == "=" and put[2] in types and put[2] != name and same_value(types[put[2]], types[name]):
                        defs[number] = put[2]
                    else:
                        fine = False
                else:
                    reads.append(number)
                    if re.search(rf"&{name}\b", text):
                        fine = False
            if not fine or not defs:
                continue
            given = {}
            for read in reads:
                before = [number for number in defs if number < read < region(body, number)]
                if not before or any(before[-1] < number < read for number in defs):
                    break
                start = before[-1]
                source = defs[start]
                span = list(range(start + 1, read))
                between = list(span)
                # (a loop between them runs its whole body again: nothing in it may change the source)
                for number in between:
                    if re.match(r"(?:for|while) \(|do$", code(body[number])) and region_of_loop(body, number) > read:
                        span += range(read, region_of_loop(body, number))
                if any(writes(code(body[number]), source) for number in span):
                    break
                given[read] = source
            else:
                for read, source in given.items():
                    body[read] = re.sub(rf"(?<![\w.])(?<!->){name}\b", source, body[read])
                for number in sorted(defs, reverse=True):
                    del body[number]
                function.drop(name)
                changed = True
                break
    out = []
    for line in function.body:
        line = re.sub(r"^(\t*)([\w\->.\[\]]+) = \2;$", "", line)
        line = re.sub(r"^(\t*)([\w\->.\[\]]+) = \2 \+ 1u?;$", r"\1\2++;", line)
        line = re.sub(r"^(\t*)([\w\->.\[\]]+) = \2 - 1u?;$", r"\1\2--;", line)
        if line:
            out.append(line)
    function.body = out


def region_of_loop(body, at):
    """The line past the loop whose head is body[at]."""
    level, end = indent(body[at]), at + 2
    while end < len(body) and indent(body[end]) > level:
        end += 1
    return end + 1


def same_value(source, wanted):
    """Every value of 'source' is the same value held as 'wanted'."""
    if source == wanted:
        return True
    a, b = WIDTHS.get(source), WIDTHS.get(wanted)
    return bool(a and b and a > 0 and b > a)


def tests(function):
    """"x = E;" then, with E's parts unchanged, "if (x)" with x read nowhere after: "if (E)"."""
    for name in function.locals():
        put = 0
        while put < len(function.body):
            body = function.body
            found = re.match(rf"{name} = (.*);$", code(body[put]))
            test = next((number for number in range(put + 1, len(body)) if mentions(name, code(body[number]))), None)
            put += 1
            if not found or test is None or re.search(r"\w\(|->|\.|\[", found[1]):
                continue
            first = put - 1
            asked = re.match(rf"if \({name}( == 0u| != 0u)?\)$", code(body[test]))
            if not asked or indent(body[first]) != indent(body[test]) \
                    or name in live_after(function).get(test, {name}) \
                    or any(indent(body[number]) < indent(body[first]) for number in range(first, test)) \
                    or any(writes(code(body[number]), source) for number in range(first + 1, test)
                           for source in words(found[1]) | {name}):
                continue
            value = found[1]
            tree = expression(value)
            if asked[1] and (tree is None or tree.kind not in ("name", "group")):
                value = f"({value})"
            body[test] = "\t" * indent(body[test]) + f"if ({value}{asked[1] or ''})"
            del body[first]
        if not any(mentions(name, code(line)) for line in function.body):
            function.drop(name)


# loops

def loops(function):
    at = 0
    while at < len(function.body):
        if code(function.body[at]) == "for (;;)":
            counted(function, at)
        at += 1


def counted(function, head):
    body = function.body
    level = indent(body[head])
    end = region_of_loop(body, head) - 1    # the closing brace
    tail = [number for number in range(head + 2, end) if code(body[number])]
    if len(tail) < 3:
        return
    last = tail[-1]
    cycles = body[last] if TIMING.match(body[last]) else None
    if cycles is not None:
        last = tail[-2]
    if code(body[last]) != "break;" or indent(body[last]) != level + 2:
        return
    test = re.match(r"if \((\w+) == 0u\)$", code(body[last - 1]))
    if not test or code(body[last - 2]) != f"{test[1]}--;":
        return
    name = test[1]
    inner = body[head + 2:last - 2]
    # (an empty one only takes its time: what is left of it without the time goes, z80/untime.py)
    if name not in function.locals() or any(mentions(name, code(line)) or code(line) == "continue;" for line in inner):
        return
    margin = "\t" * level
    start = next((number for number in range(head - 1, -1, -1) if mentions(name, code(body[number]))), None)
    if start is None or indent(body[start]) != level:
        return
    count = re.match(rf"{name} = (0x[0-9A-Fa-f]+u|\d+u);$", code(body[start]))
    if not count or int(count[1].rstrip("u"), 0) == 0:
        return
    if name in live_after(function).get(last - 1, {name}) and \
            any(mentions(name, code(line)) for line in after_loop(body, end, name)):
        return
    if all(TIMING.match(line) for line in inner if code(line)):
        index, kind = "turn", function.types()[name] + " "    # (a delay: the loop's own counter, gone with the time)
    else:
        index, kind = counter_name(function, name), ""
    kept = inner + ([f"{margin}\tif ({index} + 1u < {count[1]})", "\t" + cycles] if cycles is not None else [])
    body[head:end + 1] = [f"{margin}for ({kind}{index} = 0u; {index} < {count[1]}; {index}++)", f"{margin}{{", *kept,
                          f"{margin}}}"]
    del body[start]


def counter_name(function, name):
    """What a loop that counts up calls the count that was 'name', declared."""
    if not name.endswith("s_left"):
        return name
    types = function.types()
    for new in (name[:-6] + "_index", name[:-6] + "_number"):
        if types.get(new) == types[name]:
            if not any(mentions(new, code(line)) for line in function.body):
                return new
        elif new not in types:
            function.declarations = retyped(function.declarations, new, types[name])
            return new
    return name


def after_loop(body, end, name):
    """The lines after the loop up to the first that gives 'name' a value of its own."""
    out = []
    for line in body[end + 1:]:
        put = target(code(line))
        if put and put[0] == name and put[1] == "=" and not mentions(name, put[2]):
            break
        out.append(line)
    return out


# the loops left: their test at the head or at the end

def own(lines, word):
    """The places in 'lines' (a loop's body) of the "break;" or "continue;" that are that loop's."""
    out, at = [], 0
    while at < len(lines):
        if re.match(r"(?:for|while) \(|do$" + (r"|switch \(" if word == "break;" else ""), code(lines[at])):
            at = region_of_loop(lines, at)
            continue
        if code(lines[at]) == word:
            out.append(at)
        at += 1
    return out


def statements(lines):
    """[(start, past)] of the statements of a block's lines."""
    out, at = [], 0
    while at < len(lines):
        if not code(lines[at]):
            at += 1
            continue
        if code(lines[at]).startswith("/*"):    # (a comment of several lines)
            while "*/" not in lines[at]:
                at += 1
            at += 1
            continue
        level, past = indent(lines[at]), at + 1
        while past < len(lines) and (indent(lines[past]) > level or code(lines[past]) in ("{", "}", "else")
                                     or code(lines[past]).startswith(("} while", "else if"))
                                     and indent(lines[past]) == level):
            past += 1
        out.append((at, past))
        at = past
    return out


def conditional(lines, place):
    """(condition, the lines it guards) of the statement lines[place[0]:place[1]] that is an "if" with no else."""
    part = lines[place[0]:place[1]]
    found = re.match(r"if \((.*)\)$", code(part[0]))
    if not found or any(code(line) == "else" and indent(line) == indent(part[0]) for line in part):
        return None
    inner = part[2:-1] if code(part[1]) == "{" else part[1:]
    return found[1], inner


def opposite(condition):
    tree = expression(condition)
    if tree is not None and tree.kind == "binary" and tree.parts[0] in ("==", "!="):
        operator, left, right = tree.parts
        other = "!=" if operator == "==" else "=="
        return f"{condition[:left.end]} {other} {condition[right.start:]}"
    if tree is not None and tree.kind in ("name", "group"):
        return "!" + condition
    if tree is not None and tree.kind == "unary" and tree.parts[0] == "!":
        return condition[1:]
    return f"!({condition})"


def block(margin, head, lines):
    return [margin + head, margin + "{", *lines, margin + "}"]


def moved(lines, margin):
    """'lines' with their outermost at 'margin'."""
    least = min((indent(line) for line in lines if code(line)), default=0)
    return [margin + line[least:] if line else line for line in lines]


def exits(function):
    """Every for (;;), the last written first: its test where it can be said."""
    for head in range(len(function.body) - 1, -1, -1):
        if head < len(function.body) and code(function.body[head]) == "for (;;)":
            shaped(function, head)


def shaped(function, head):
    body = function.body
    margin, inside = "\t" * indent(body[head]), "\t" * (indent(body[head]) + 1)
    end = region_of_loop(body, head) - 1
    inner = body[head + 2:end]
    places = statements(inner)

    # "if (more) { continue; } the rest; break;" is "if (not more) { the rest; break; }"
    for index, place in enumerate(places):
        found = conditional(inner, place)
        if not found or code(inner[places[-1][0]]) != "break;":
            continue
        guarded = [line for line in found[1] if code(line)]
        if not guarded or code(guarded[-1]) != "continue;" or not all(TIMING.match(line) for line in guarded[:-1]):
            continue
        rest = inner[place[1]:]
        if len(own(inner, "continue;")) != 1:
            break
        inner = inner[:place[0]] + block(inside, f"if ({opposite(found[0])})", ["\t" + line for line in rest]) \
            + [line[1:] for line in guarded[:-1]]
        body[head + 2:end] = inner
        end = head + 2 + len(inner)
        places = statements(inner)
        break

    if own(inner, "continue;"):
        return
    breaks = own(inner, "break;")

    # the test at the head: a while
    first = next((place for place in places if not TIMING.match(inner[place[0]])), None)
    found = conditional(inner, first) if first else None
    if found:
        guarded = [line for line in found[1] if code(line)]
        leaves, taking = code(guarded[-1]), guarded[:-1]
        others = [at for at in breaks if not first[0] <= at < first[1]]
        if leaves in ("break;", "return;") and all(TIMING.match(line) for line in taking) \
                and (not others or leaves == "break;" and not taking):
            before = [line for line in inner[:first[0]] if TIMING.match(line)]
            comments = [line for line in inner[:first[0]] if not TIMING.match(line)]
            after = moved(taking, margin) + ([margin + "return;"] if leaves == "return;" else [])
            body[head:end + 1] = moved(before, margin) \
                + block(margin, f"while ({opposite(found[0])})", comments + inner[first[1]:] + before) + after
            return

    # out of turns the function is over, and the one other way out goes on with what follows: that goes where it leaves
    tail = [place for place in places if not TIMING.match(inner[place[0]])]
    last = conditional(inner, tail[-1]) if tail else None
    if last and indent(body[head]) == 1 and function.head.rstrip().endswith("void") and len(breaks) == 1:
        guarded = [line for line in last[1] if code(line)]
        if guarded and code(guarded[-1]) == "return;" and all(TIMING.match(line) for line in guarded[:-1]):
            follows = body[end + 1:]
            while follows and not code(follows[-1]):
                follows.pop()
            if follows:
                leave = breaks[0]
                there = "\t" * indent(inner[leave])
                put = moved(follows, there)
                if code(put[-1]) != "return;" or indent(put[-1]) != len(there):
                    put.append(there + "return;")
                if re.match(r"(?:if \(.*\)|else)$", code(inner[leave - 1])):
                    put = block(there[:-1], "{", put)[1:]
                start, past = tail[-1]
                inner = inner[:leave] + put + inner[leave + 1:start] \
                    + [f"{inside}if ({last[0]})", inside + "\tbreak;"] + inner[past:]
                body[head + 2:] = inner + [body[end]] + moved(guarded[:-1], margin)
                counted(function, head)
                return

    # the test at the end: a do
    if not tail or not last:
        return
    condition, guarded = last
    guarded = [line for line in guarded if code(line)]
    if not guarded or code(guarded[-1]) != "break;" or not all(TIMING.match(line) for line in guarded[:-1]) \
            or re.search(r"\w\(|\+\+|--", condition):
        return
    start, past = tail[-1]
    cycles = inner[past:]
    if not all(TIMING.match(line) for line in cycles if code(line)):
        return
    kept = inner[:start]
    if guarded[:-1]:
        kept += block(inside, f"if ({condition})", moved(guarded[:-1], inside + "\t"))
    if cycles:
        kept += [f"{inside}if ({opposite(condition)})", *moved(cycles, inside + "\t")]
    body[head:end + 1] = [f"{margin}do", f"{margin}{{", *kept, f"{margin}}} while ({opposite(condition)});"]


# bits

TOKEN = re.compile(r"\s*(0x[0-9A-Fa-f]+u?|\d+u?|[A-Za-z_]\w*(?:(?:->|\.)\w+)*|->|<<|>>|<=|>=|==|!=|&&|\|\||[-+*/%&|^~!<>()\[\],?:.])")
LEVELS = [("||",), ("&&",), ("|",), ("^",), ("&",), ("==", "!="), ("<", ">", "<=", ">="), ("<<", ">>"), ("+", "-"),
          ("*", "/", "%")]


class Node:
    def __init__(self, kind, start, end, *parts):
        self.kind, self.start, self.end, self.parts = kind, start, end, parts


def expression(text):
    """The tree of a C expression, each node with its place in 'text'; None for one it does not read."""
    tokens, at = [], 0
    text = text.rstrip()
    while at < len(text):
        found = TOKEN.match(text, at)
        if not found:
            return None
        tokens.append((found[1], found.start(1), found.end(1)))
        at = found.end()
    place = 0

    def peek(offset=0):
        return tokens[place + offset][0] if place + offset < len(tokens) else None

    def take():
        nonlocal place
        place += 1
        return tokens[place - 1]

    def binary(level):
        if level == len(LEVELS):
            return unary()
        left = binary(level + 1)
        while peek() in LEVELS[level]:
            operator = take()[0]
            right = binary(level + 1)
            left = Node("binary", left.start, right.end, operator, left, right)
        return left

    def unary():
        token, start, end = take()
        if token in ("~", "-", "!", "&", "*"):
            inner = unary()
            return Node("unary", start, inner.end, token, inner)
        if token == "(":
            if peek() in WIDTHS and peek(1) == ")":
                kind = take()[0]
                take()
                inner = unary()
                return Node("cast", start, inner.end, kind, inner)
            inner = binary(0)
            closed = take()[2]
            return Node("group", start, closed, inner)
        if token[0].isdigit():
            return Node("number", start, end, int(token.rstrip("u"), 0))
        if not (token[0].isalpha() or token[0] == "_"):
            raise IndexError
        while peek() in ("(", "[", "->", "."):
            open_ = take()[0]
            if open_ in ("->", "."):
                end = take()[2]
                continue
            depth, last = 1, None
            while depth:
                last = take()
                depth += (last[0] in "([") - (last[0] in ")]")
            end = last[2]
        return Node("name", start, end, text[start:end])

    try:
        tree = binary(0)
        return tree if place == len(tokens) else None
    except IndexError:
        return None


class Bits:
    """Values as 32 bits, each 0, 1 or (source, bit): a source is a variable or member with the version of it."""

    def __init__(self, widths, members):
        self.widths, self.members = widths, members    # {local: width}, {member name: width}
        self.held, self.version = {}, {}

    def width_of(self, name):
        if name in self.widths:
            return self.widths[name]
        found = re.search(r"(?:->|\.)(\w+)$", name)
        return self.members.get(found[1]) if found else None

    def forget(self, name):
        self.held.pop(name, None)
        self.version[name] = self.version.get(name, 0) + 1

    def forget_members(self):
        for name in [each for each in set(self.held) | set(self.version) if "->" in each or "." in each]:
            self.forget(name)

    def variable(self, name):
        if name in self.held:
            return self.held[name]
        width = self.width_of(name)
        if not width or width < 0:
            return None
        self.version.setdefault(name, 0)
        return [((name, self.version[name]), bit) if bit < width else 0 for bit in range(32)]

    def value(self, node):
        if node.kind == "number":
            return [node.parts[0] >> bit & 1 for bit in range(32)]
        if node.kind == "name":
            name = node.parts[0]
            return self.variable(name) if re.fullmatch(r"\w+(?:(?:->|\.)\w+)*", name) else None
        if node.kind == "group":
            return self.value(node.parts[0])
        if node.kind == "cast":
            inner, width = self.value(node.parts[1]), WIDTHS[node.parts[0]]
            if inner is None or width < 0 or width == 1:
                return None
            return inner[:width] + [0] * (32 - width)
        if node.kind == "unary":
            inner = self.value(node.parts[1])
            if inner is None or node.parts[0] != "~" or any(bit not in (0, 1) for bit in inner[8:]):
                return None
            if all(bit in (0, 1) for bit in inner):
                return [1 - bit for bit in inner]
            return None
        operator, left, right = node.parts
        a, b = self.value(left), self.value(right)
        if a is None or b is None:
            return None
        if operator in ("&", "|"):
            out = []
            for x, y in zip(a, b):
                if x == y:
                    out.append(x)
                elif operator == "&" and (x == 0 or y == 0):
                    out.append(0)
                elif operator == "|" and (x == 1 or y == 1):
                    out.append(1)
                elif x == (1 if operator == "&" else 0):
                    out.append(y)
                elif y == (1 if operator == "&" else 0):
                    out.append(x)
                else:
                    return None
            return out
        if operator in ("<<", ">>") and all(bit in (0, 1) for bit in b):
            shift = sum(bit << n for n, bit in enumerate(b))
            if operator == "<<":
                return ([0] * shift + a)[:32]
            return None if a[31] != 0 else a[shift:] + [0] * shift
        if operator == "-" and all(bit == 0 for bit in a) and all(bit == 0 for bit in b[1:]):
            return [b[0]] * 32    # 0 - a flag: all ones or none
        return None

    def written(self, bits, width):
        """The C that has the low 'width' bits of 'bits' (all 32 for width 32), or None."""
        bits = bits[:width]
        ones = sum(1 << n for n, bit in enumerate(bits) if bit == 1)
        sources = {}
        for n, bit in enumerate(bits):
            if bit not in (0, 1):
                sources.setdefault((bit[0], bit[1] - n), []).append(n)
        if not sources:
            return f"{ones}u" if ones < 10 else f"0x{ones:X}u"
        for source, _ in sources:
            name, version = source
            if self.version.get(name, 0) != version or name in self.held:
                return None
        # a byte with its sign carried up
        if width >= 16 and not ones and not any(bits[16:]):
            names = {bit[0] for bit in bits if bit not in (0, 1)}
            if len(names) == 1:
                source = next(iter(names))
                if bits[:16] == [(source, min(n, 7)) for n in range(16)] and self.width_of(source[0]) == 8:
                    return f"(uint16_t)(int8_t){source[0]}"
        terms = []
        for (source, shift), places in sorted(sources.items(), key=lambda item: item[1][0]):
            name = source[0]
            size = self.width_of(name)
            natural = [n for n in range(width) if 0 <= n + shift < size]
            term = name if not shift else f"{name} >> {shift}" if shift > 0 else f"{name} << {-shift}"
            if places != natural:
                mask = sum(1 << n for n in places)
                if shift < 0:    # (the variable's own bits, then up)
                    mask >>= -shift
                    term = f"({name} & {f'0x{mask:X}' if mask > 9 else mask}u) << {-shift}"
                else:
                    term = (f"({term})" if shift else term) + (f" & 0x{mask:X}u" if mask > 9 else f" & {mask}u")
            terms.append(term)
        if ones:
            terms.append(f"0x{ones:X}u" if ones > 9 else f"{ones}u")
        if len(terms) > 3:
            return None
        if len(terms) == 1:
            return terms[0]
        return " | ".join(f"({term})" if " " in term else term for term in terms)


def operations(text):
    return len(re.findall(r"<<|>>|(?<![&])&(?![&])|(?<![|])\|(?![|])|\(uint\d+_t\)|\(int\d+_t\)|~|0u - ", text))


def simplified(bits, text, width):
    """'text' (an expression) with what comes to less written so: the whole, to 'width' bits, else its parts."""
    tree = expression(text)
    if tree is None:
        return text

    def walk(node, width):
        if node.kind in ("name", "number"):
            return []
        value = bits.value(node)
        if value is not None and operations(text[node.start:node.end]) and re.search(
                r"(?<![0-9a-zA-Z_])[a-z_]\w*", re.sub(r"\(u?int\d+_t\)", "", text[node.start:node.end])):
            said = bits.written(value, width)
            if said is None:    # (by what the variables are now, not by what was put in them)
                fresh = Bits(bits.widths, bits.members)
                value = fresh.value(node)
                said = fresh.written(value, width) if value is not None else None
            if said is not None and operations(said) < operations(text[node.start:node.end]):
                bare = node.start == 0 and node.end == len(text)
                return [(node.start, node.end, said if bare or said.startswith("(uint16_t)(int8_t)")
                         or re.fullmatch(r"[\w\->.]+", said) else f"({said})")]
        out = []
        for part in node.parts:
            if isinstance(part, Node):
                out += walk(part, 32)
        return out

    for start, end, said in sorted(walk(tree, width), reverse=True):
        text = text[:start] + said + text[end:]
    return text


def bit_rules(function, members):
    types = function.types()
    widths = {name: WIDTHS[kind] for name, kind in types.items() if kind in WIDTHS}
    before = None
    while before != function.body:
        before = list(function.body)
        forward(function, widths, members)
        dead_stores(function)
        runs(function, widths, members)
        dead_stores(function)


def split(line):
    """(text before the expression, the expression, after it, the variable it is put in, the bits wanted)."""
    put = re.match(r"(\t*)([\w\->.\[\]]+) (=|\|=|&=|\+=|-=) (.*);(\s*/\*.*\*/)?$", line)
    if put:
        return f"{put[1]}{put[2]} {put[3]} ", put[4], ";" + (put[5] or ""), put[2], put[3]
    test = re.match(r"(\t*if \()(.*)(\))$", line)
    if test:
        return test[1], test[2], test[3], None, None
    return None


def forward(function, widths, members):
    """Each line's expression with what its parts come to, from what the lines before it in its block put."""
    bits = Bits(widths, members)
    for number, line in enumerate(function.body):
        text = code(line)
        if not text or TIMING.match(line):
            continue
        parts = split(line)
        if not parts or not re.match(r"[\w\->.\[\]]+ (=|\|=|&=|\+=|-=) .*;$", text):
            if parts and parts[3] is None:
                function.body[number] = parts[0] + simplified(bits, parts[1], 32) + parts[2]
            bits.held, bits.version = {}, {}    # (control, calls, ++: what the lines before put is not followed)
            continue
        head, value, tail, name, operator = parts
        width = bits.width_of(name) if operator == "=" else None
        said = simplified(bits, value, width if width and width > 0 else 32)
        function.body[number] = head + said + tail
        tree = expression(said)
        found = bits.value(tree) if tree is not None and operator == "=" else None
        if re.search(r"\w\(", re.sub(r"\((?:u?int\d+_t)\)", "", said)):
            found = None
            bits.forget_members()
        if found is not None and re.fullmatch(r"\w+", name) and width and width > 0:
            sources = {bit[0][0] for bit in found[:width] if bit not in (0, 1)}
            bits.forget(name)
            if name not in sources:
                bits.held[name] = found[:width] + [0] * (32 - width)
        else:
            bits.forget(name)
            if "->" in name or "." in name or "[" in name:
                bits.forget_members()


def runs(function, widths, members):
    """A run of lines that only shift and mask locals, written as what each local something reads comes to."""
    number = 0
    while number < len(function.body):
        bits = Bits(widths, members)
        level, end, put = indent(function.body[number]), number, []
        while end < len(function.body) and indent(function.body[end]) == level:
            found = re.match(r"\t*(\w+) = (.*);$", function.body[end])
            if not found or widths.get(found[1], 0) <= 0:
                break
            tree = expression(found[2])
            value = bits.value(tree) if tree is not None else None
            if value is None:
                break
            width = widths[found[1]]
            bits.held[found[1]] = value[:width] + [0] * (32 - width)
            put.append(found[1])
            end += 1
        if end - number < 2:
            number += 1
            continue
        live = live_after(function).get(end - 1, set())
        wanted = [name for name in dict.fromkeys(put) if name in live]
        out = []
        held, bits.held = bits.held, {}
        values = {name: held[name] for name in wanted}
        # one that reads another's place goes first
        order = sorted(wanted, key=lambda name: sum(1 for other in wanted if other != name and any(
            bit not in (0, 1) and bit[0][0] == other for bit in values[other])))
        written, fine = set(), True
        for name in order:
            said = bits.written(values[name], widths[name])
            if said is None or any(mentions(other, said) for other in written):
                fine = False
                break
            written.add(name)
            if said != name:
                out.append("\t" * level + f"{name} = {said};")
        if fine and (len(out) < end - number
                     or sum(map(operations, out)) < sum(map(operations, function.body[number:end]))):
            function.body[number:end] = out
            number += len(out)
        else:
            number += 1


def dead_stores(function):
    """What is put in a local nothing reads afterwards."""
    again = True
    while again:
        again = False
        live, names = live_after(function), set(function.locals())
        for number in range(len(function.body) - 1, -1, -1):
            found = re.match(r"\t*(\w+) = (.*);$", function.body[number])
            if found and found[1] in names and found[1] not in live.get(number, {found[1]}) \
                    and "++" not in found[2] and "--" not in found[2] \
                    and not re.search(r"\w\(", re.sub(r"\((?:u?int\d+_t)\)", "", found[2])) \
                    and indent(function.body[number - 1] if number else "") <= indent(function.body[number]):
                del function.body[number]
                again = True
                break


HIGH_ADD = re.compile(r"^(\t*)(\w+) = \(\2 & 0xFFu\) \| \(\(uint32_t\)\(uint8_t\)\((.*) \+ \(\2 >> 8\)\) << 8\);$")


def high_bytes(function):
    """A byte added to a word's high byte; and a word whose low half is always 0, read by its high half, is a byte."""
    types = function.types()

    def added(line):
        found = HIGH_ADD.match(line)
        if not found or types.get(found[2]) != "uint16_t":
            return line
        value = found[3]
        tree = expression(value)
        while tree is not None and tree.kind == "group" and tree.parts[0].kind == "group":
            value = value[1:-1]
            tree = expression(value)
        if tree is None or tree.kind != "group":
            value = f"({value})"
        return f"{found[1]}{found[2]} = (uint16_t)({found[2]} + ({value} << 8));"

    function.body = [added(line) for line in function.body]
    for name in function.locals():
        if types[name] != "uint16_t":
            continue
        lines = [code(line) for line in function.body if mentions(name, code(line))]
        step = f"{name} = (uint32_t)(uint8_t)(({name} >> 8) - 1u) << 8;"
        high = re.compile(rf"{name} = (?:\(uint32_t\))?([A-Za-z_]\w*) << 8;$")
        puts = [line for line in lines if line == step or re.match(rf"{name} = 0x[0-9A-F]+00u;$", line)
                or (high.match(line) and types.get(high.match(line)[1]) == "uint8_t")]
        reads = [line for line in lines if line not in puts]
        if not reads or not puts or not all(
                not (target(line) and target(line)[0] == name)
                and len(re.findall(rf"\b{name}\b", line)) == len(re.findall(rf"\b{name} >> 8\b", line))
                for line in reads):
            continue
        for number, line in enumerate(function.body):
            text = code(line)
            if text == step:
                function.body[number] = "\t" * indent(line) + f"{name}--;"
            elif text in puts:
                line = re.sub(rf"^(\t*){name} = 0x([0-9A-F]+)00u;$", rf"\g<1>{name} = 0x\2u;", line)
                function.body[number] = re.sub(rf"^(\t*{name} = )(?:\(uint32_t\))?(\w+) << 8;", r"\1\2;", line)
            else:
                function.body[number] = line.replace(f"{name} >> 8", name)
        function.declarations = retyped(function.declarations, name, "uint8_t")


def retyped(declarations, name, kind):
    """'declarations' with 'name' (a number that starts at 0) declared as 'kind'."""
    declarations = screens.drop_local(declarations, name)
    lines = declarations.split("\n") if declarations else []
    for number, line in enumerate(lines):
        if line.startswith(f"\t{kind} ") and re.match(rf"\t{kind} \w+ = ", line):
            lines[number] = line[:-1] + f", {name} = 0;"
            return "\n".join(lines)
    return "\n".join(lines + [f"\t{kind} {name} = 0;"])


# casts

def narrow(function, members):
    """A word every one of whose values is a byte is a byte."""
    changed = True
    while changed:
        changed = False
        types = function.types()

        def byte(value):
            if types.get(value) == "uint8_t" or re.match(r"\(uint8_t\)(?:\w+|\(.*\))$", value):
                return True
            found = re.search(r"(?:->|\.)(\w+)$", value)
            if found and re.fullmatch(r"[\w\->.]+", value):
                return members.get(found[1]) == 8
            return bool(re.fullmatch(r"0x[0-9A-F]{1,2}u|\d{1,2}u", value))

        for name in function.locals():
            if types[name] != "uint16_t":
                continue
            puts = [target(code(line)) for line in function.body if target(code(line))
                    and target(code(line))[0] == name]
            if not puts or any(put[1] != "=" or not (byte(put[2]) or put[2] == f"(uint8_t){name}") for put in puts) \
                    or any(re.search(rf"&{name}\b", code(line)) for line in function.body):
                continue
            function.declarations = retyped(function.declarations, name, "uint8_t")
            function.body = [line.replace(f"(uint8_t){name}", name) for line in function.body]
            function.body = [line for line in function.body if code(line) != f"{name} = {name};"]
            changed = True
            break


def casts(function, members, signatures):
    types = function.types()

    def kind_of(value):
        if value in types:
            return types[value]
        found = re.fullmatch(r"[\w\->.\[\]]*(?:->|\.)(\w+)", value)
        if found and members.get(found[1]):
            width = members[found[1]]
            return f"{'u' if width > 0 else ''}int{abs(width)}_t"
        return None

    def whole(value, kind):
        """value without a cast of its whole to 'kind', which the place it goes to does anyway."""
        if kind not in WIDTHS:
            return value
        found = re.fullmatch(rf"\({kind}\)(.*)", value)
        if not found:
            return value
        inner = found[1]
        tree = expression(value)
        if tree is None or tree.kind != "cast":
            return value
        return inner[1:-1] if inner.startswith("(") and expression(inner) is not None \
            and expression(inner).kind == "group" else inner

    for number, line in enumerate(function.body):
        # a value that is already of the cast's type
        for found in re.findall(r"\((u?int(?:8|16)_t)\)([A-Za-z_]\w*(?:->\w+|\.\w+)*)(?![\w\[(>.-])", line):
            if kind_of(found[1]) == found[0]:
                line = re.sub(rf"\({found[0]}\){re.escape(found[1])}(?![\w\[(>.-])", found[1], line)
        # a byte moved up: an int holds it
        line = re.sub(r"\(uint32_t\)(\w+) << 8\b", lambda f: f"{f[1]} << 8" if types.get(f[1]) == "uint8_t" else f[0],
                      line)
        put = re.match(r"(\t*)([\w\->.\[\]]+) = (.*);(\s*/\*.*\*/)?$", line)
        if put:
            kind = kind_of(put[2]) or ("uint8_t" if re.match(r"sound->(?:midi_queue|channel_controls)\[", put[2])
                                       else "uint16_t" if put[2].startswith("sound->channel_pitch_bends[") else None)
            if kind:
                line = f"{put[1]}{put[2]} = {whole(put[3], kind)};{put[4] or ''}"
        for name, kinds in signatures.items():
            for found in list(re.finditer(rf"\b{name}\(", line))[::-1]:
                depth, at, last, given = 0, found.end() - 1, found.end(), []
                while at < len(line):
                    if line[at] in "([":
                        depth += 1
                    elif line[at] in ")]":
                        depth -= 1
                        if not depth:
                            given.append((last, at))
                            break
                    elif line[at] == "," and depth == 1:
                        given.append((last, at))
                        last = at + 1
                    at += 1
                for (start, end), kind in list(zip(given, kinds))[::-1]:
                    value = line[start:end]
                    lead = value[:len(value) - len(value.lstrip())]
                    line = line[:start] + lead + whole(value.strip(), kind) + line[end:]
        function.body[number] = line


# the processor's bytes in words

STEPS = 8    # (a byte by a byte, by shift and add)


def shift_add(functions):
    """8 by 8 bits by shift and add, unrolled, is a product; its two arguments are bytes. The time it takes goes by the
    bits of the multiplier, as it did. Proved over every input: tools/check_sound_arithmetic.py."""
    for function in functions.values():
        lines = [code(line) for line in function.body if code(line)]
        timed = [line for line in lines if not TIMING.match(line)]
        found = re.match(r"(\w+) &= 0xFFu; (\w+) &= (?:~0xFFu|0xFFFFFF00u|0xFF00u);", " ".join(timed))
        if not found or function.params != f"uint16_t {found[1]}, uint16_t {found[2]}":
            continue
        factor, value = found[1], found[2]
        step = f"carry = (int16_t){value} < 0; {value} = {value} * 2u;"
        add = f"{{ {value} += {factor}; }}"
        wanted = " ".join([found[0], *[f"{step} if (carry) {add}"] * (STEPS - 1),
                           f"{step} if (carry == 0u) {{ return {value}; }} {value} += {factor}; return {value};"])
        if " ".join(timed) != wanted:
            continue
        calls = [line for line in lines if TIMING.match(line)]
        body = []
        if calls:
            # (first; then 7 times the step's own when the bit is 1 and the one after it; then the last step's two ways)
            head, turns, tail = calls[0], calls[1:-2], calls[-2:]
            add_time, between, last = turns[0], turns[1], turns[-1]
            if turns != [add_time, between] * (STEPS - 2) + [add_time, last]:
                raise SystemExit(f"sound_tidy: {function.name}: a shift and add with other times")
            number = lambda call: re.search(r"\((\d+)\)", call)[1]
            body = ["\t" + head, f"\tfor (uint8_t turn = 0u; turn < {STEPS - 1}u; turn++)", "\t{",
                    f"\t\tif (({value} << turn) & 0x80u)", "\t\t\t" + add_time,
                    f"\t\tz80_block(turn < {STEPS - 2}u ? {number(between)} : {number(last)});", "\t}",
                    f"\tif ({value} & 1u)", "\t\t" + tail[1], "\telse", "\t\t" + tail[0]]
        function.body = body + [f"\treturn (uint16_t)({value} * {factor});"]
        function.declarations = ""
        function.params = f"uint8_t {factor}, uint8_t {value}"
        high_argument(functions, function.name)


def high_argument(functions, callee):
    """The callers of 'callee' give the byte where they gave it in a word's high half."""
    for function in functions.values():
        at = 0
        while at < len(function.body):
            call = re.match(rf"\t*(\w+) = {callee}\((?:\(\w+\))?\w+, (?:\(\w+\))?\1\);$", function.body[at])
            at += 1
            if not call:
                continue
            word = call[1]
            put = next((number for number in range(at - 2, -1, -1) if mentions(word, code(function.body[number]))),
                       None)
            high = put is not None and re.match(rf"\t*{word} = (?:\(uint32_t\))?([\w\->.]+) << 8;$",
                                                function.body[put])
            if not high or indent(function.body[put]) != indent(function.body[at - 1]) \
                    or any(writes(code(function.body[number]), high[1]) for number in range(put + 1, at - 1)):
                raise SystemExit(f"sound_tidy: {function.name} gives {callee} no byte moved up: "
                                 f"{function.body[at - 1].strip()}")
            function.body[at - 1] = re.sub(rf"(?:\(\w+\))?\b{word}\);$", f"{high[1]});", function.body[at - 1])
            del function.body[put]
            at -= 1


def byte_outputs(functions, signatures):
    """A word handed out keeps its high half and takes a byte in the low one; where no caller reads more than the low
    one, it is a byte. {function: its new parameters}."""
    changed = {}
    for function in functions.values():
        for at, line in enumerate(function.body):
            found = re.match(r"(\t*)\*(\w+) = .*\(\*\2 & 0xFF00u\) \| (?:\(\w+\))?(\w+)\)*;$", line)
            if not found:
                continue
            params = function.params.split(", ")
            place = params.index(f"uint16_t *{found[2]}")
            callers = []
            for caller in functions.values():
                given = [each[1] for text in caller.body for each in
                         [re.search(rf"\b{function.name}\(" + r"[^,()]*, " * place + r"&(\w+)\b", text)] if each]
                if given:
                    callers.append((caller, low_only(caller, set(given), function.name, signatures)))
            if any(low is None for _, low in callers):
                continue
            for caller, low in callers:
                for word in sorted(low):
                    caller.declarations = retyped(caller.declarations, word, "uint8_t")
            params[place] = f"uint8_t *{found[2]}"
            function.params = ", ".join(params)
            function.body[at] = f"{found[1]}*{found[2]} = {found[3]};"
            changed[function.name] = function.params
    return changed


def low_only(caller, given, callee, signatures):
    """'given' and the words they are copied to and from, when nothing reads more than their low bytes; else None."""
    types, found = caller.types(), set(given)
    pending = list(found)
    while pending:
        name = pending.pop()
        if types.get(name) != "uint16_t" or name not in caller.locals():
            return None
        for line in caller.body:
            text = re.sub(r"\(uint8_t\)(?=\w)", "", code(line))
            if not mentions(name, text) or re.search(rf"\b{callee}\(.*&{name}\b", text):
                continue
            put = re.match(r"([\w\->.\[\]]+) = (\w+);$", text)
            if put and name in (put[1], put[2]):
                other = put[2] if put[1] == name else put[1]
                if types.get(other) == "uint16_t" and other not in found:
                    found.add(other)
                    pending.append(other)
                continue    # (to or from a byte, or another of them)
            call = re.match(r"(\w+)\((.*)\);$", text)
            if call and call[1] in signatures:
                arguments = call[2].split(", ")
                if all(kind == "uint8_t" for argument, kind in zip(arguments, signatures[call[1]]) if argument == name):
                    continue
            return None
    return found


def high_words(functions):
    """A word each caller fills with a byte in its high half and reads by its high half again, which the function hands
    back there, is that byte. {function: (what it returns, its parameters)}."""
    changed = {}
    for function in functions.values():
        params = function.params.split(", ")
        if not params[0].startswith("uint16_t ") or not function.head.endswith("uint16_t "):
            continue
        word = params[0].split()[1]
        body = function.body
        plain = [re.sub(r"\(uint\d+_t\)(?=[\w(])", "", code(line)) for line in body]
        counts = [found[1] for found in (re.match(rf"(\w+) = \(?{word} >> 8\)?;$", line) for line in plain) if found]
        if len(counts) != 1 or function.types().get(counts[0]) != "uint8_t":
            continue
        count = counts[0]
        low = [found[1] for found in (re.match(rf"(\w+) = {word};$", line) for line in plain) if found]
        calls = []
        for caller in functions.values():
            for at, line in enumerate(caller.body):
                call = re.match(rf"\t*(\w+) = {function.name}\(\1, ", line)
                if call:
                    pair = call[1]
                    high = re.match(rf"\t*{pair} = (?:\(uint32_t\))?(\w+) << 8;$", caller.body[at - 1])
                    back = high and re.match(rf"\t*{high[1]} = (?:\(uint8_t\)\()?{pair} >> 8\)?;$", caller.body[at + 1])
                    if not back or sum(mentions(pair, code(each)) for each in caller.body) != 3:
                        raise SystemExit(f"sound_tidy: {caller.name} reads more of {function.name}'s word")
                    calls.append((caller, at, pair, high[1]))
        if not calls:
            continue
        out, fine = [], True
        for line, text in zip(body, plain):
            if re.match(rf"{word} = [^;]*\b{count}\b[^;]*<< 8\)*;$|{word} \|= \(?{count} << 8\)*;$|{word} = \d+u;$", text) \
                    or any(text == f"{name} = {word};" for name in low):
                continue
            if re.match(rf"{count} = \(?{word} >> 8\)?;$", text):
                out.append("\t" * indent(line) + f"{count} = {word};")
            elif text == f"return {word};":
                out.append("\t" * indent(line) + f"return {count};")
            else:
                fine = fine and not mentions(word, text) and not any(mentions(name, text) for name in low)
                out.append(line)
        if not fine:
            raise SystemExit(f"sound_tidy: {function.name} does more with {word} than hand {count} back")
        function.body = out
        for name in low:
            function.drop(name)
        params[0] = f"uint8_t {word}"
        function.params = ", ".join(params)
        function.head = function.head[:-len("uint16_t ")] + "uint8_t "
        for caller, at, pair, name in sorted(calls, key=lambda call: -call[1]):
            line = caller.body[at].replace(f"{pair} = {function.name}({pair}, ", f"{name} = {function.name}({name}, ")
            caller.body[at - 1:at + 2] = [line]
            caller.drop(pair)
        changed[function.name] = ("uint8_t", function.params)
    return changed


def split_words(function):
    """A word put together of two bytes and only ever read as one or the other is two bytes."""
    types = function.types()
    for name in function.locals():
        if types[name] != "uint16_t":
            continue
        put = re.compile(rf"(\t*){name} = (?:\(uint16_t\))?\((.+?) << 8\) \| ([\w\->.]+);$")
        lines = [number for number, line in enumerate(function.body) if mentions(name, code(line))]
        puts = [number for number in lines if put.match(function.body[number])]
        if len(puts) != 1:
            continue
        reads = [re.sub(r"\(uint8_t\)", "", code(function.body[number])) for number in lines if number != puts[0]]
        if not all(re.match(rf"[\w\->.]+ = {name};$", line)
                   or len(re.findall(rf"\b{name}\b", line)) == len(re.findall(rf"\b{name} >> 8\b", line))
                   for line in reads):
            continue
        found = put.match(function.body[puts[0]])
        for number in lines:
            if number != puts[0]:
                line = function.body[number].replace(f"{name} >> 8", f"{name}_high")
                function.body[number] = re.sub(rf"= (?:\(uint8_t\))?{name};$", f"= {name}_low;", line)
        function.body[puts[0]:puts[0] + 1] = [f"{found[1]}{name}_high = {found[2]};",
                                              f"{found[1]}{name}_low = {found[3]};"]
        function.drop(name)
        for half in ("low", "high"):
            function.declarations = retyped(function.declarations, f"{name}_{half}", "uint8_t")


def halves(function):
    """"h = W >> 8; l = W;" of a member W nothing writes until "(h << 8) | l": that is W."""
    body = function.body
    for at in range(len(body) - 1):
        high = re.match(r"\t*(\w+) = ([\w.]+->(\w+)) >> 8;$", body[at])
        low = high and re.match(rf"\t*(\w+) = {re.escape(high[2])};$", body[at + 1])
        if not low:
            continue
        pairs = (f"(({high[1]} << 8) | {low[1]})", f"({low[1]} | ({high[1]} << 8))")
        for number in range(at + 2, len(body)):
            for pair in pairs:
                body[number] = body[number].replace(pair, high[2])
            text = code(body[number])
            if re.search(rf"(?:->|\.){high[3]} *(?:[-+&|^]?=(?!=)|\+\+|--)", text) \
                    or re.search(r"(?<!int16_t)\b(?!if\b)\w+\(", text) and not TIMING.match(text):
                break


def sums(function):
    """"x = x + e" is "x += e"; two such that add a word's two parts add the word."""
    types = function.types()
    body = [re.sub(r"^(\t*)(\w+) = \2 \+ (.*);$", r"\1\2 += \3;", line) for line in function.body]
    at = 0
    while at < len(body):
        found = re.match(r"(\t*)(\w+) \+= \(?(\w+) & 0x([0-9A-F]+)u\)?;$", body[at])
        if found and found[2] != found[3] and types.get(found[3]) == "uint16_t":
            after = next((number for number in range(at + 1, len(body)) if not TIMING.match(body[number])), None)
            other = after is not None and re.match(rf"{found[1]}{found[2]} \+= \(?{found[3]} & 0x([0-9A-F]+)u\)?;$",
                                                   body[after])
            if other:
                first, second = int(found[4], 16), int(other[1], 16)
                if not first & second and first | second == 0xFFFF:
                    body[at] = f"{found[1]}{found[2]} += {found[3]};"
                    del body[after]
        at += 1
    function.body = body


def bit_locals(function):
    """A word that only ever holds one bit is a byte."""
    types = function.types()
    for name in function.locals():
        if types[name] != "uint32_t":
            continue
        puts = [code(line) for line in function.body if re.match(rf"\t*{name} *(?:[-+*/&|^]|<<|>>)?=(?!=)", line)]
        if puts and all(re.match(rf"{name} = [\w\->.]+ & 1u;$", line) for line in puts):
            function.declarations = retyped(function.declarations, name, "uint8_t")


def unused_pairs(functions, signatures):
    """A word of a function the C never calls, read only by its high half and as a byte, is two bytes. {function: (what
    it returns, its parameters)}."""
    changed = {}
    for function in functions.values():
        call = re.compile(rf"\b{function.name}\(")
        if any(call.search(line) for other in functions.values() for line in other.body):
            continue
        for place, param in enumerate(function.params.split(", ")):
            found = re.fullmatch(r"uint16_t (\w+)", param)
            if not found:
                continue
            name = found[1]
            function.body = [line.replace(f"(uint8_t){name},", f"{name},") for line in function.body]
            reads = [code(line) for line in function.body if mentions(name, code(line))]
            passed = [line for line in reads for each in [re.match(rf"(\w+)\({name}, ", line)]
                      if each and signatures.get(each[1], [""])[0] == "uint8_t"]
            if not passed or not all(line in passed or line.count(name) == line.count(f"{name} >> 8") for line in reads):
                continue
            function.body = [re.sub(rf"\b{name} >> 8\b", f"{name}_high",
                                    re.sub(rf"(\w+\(){name}, ", rf"\g<1>{name}_low, ", line))
                             for line in function.body]
            params = function.params.split(", ")
            params[place] = f"uint8_t {name}_high, uint8_t {name}_low"
            function.params = ", ".join(params)
            changed[function.name] = (function.head.split()[-1], function.params)
    return changed


def named_differences(function, names):
    """"v - array" by the function of 'names' that says which one 'v' is (game_profile.SOUND_DIFFERENCE_NAMES)."""
    for array, said in names.items():
        difference = rf"(\w+) - {re.escape(array)}(?![\w\[])"
        function.body = [re.sub(rf"(?<![\w.>]){difference}", rf"{said}(\1)",
                                re.sub(rf"\(uint8_t\)\({difference}\)", rf"{said}(\1)", line))
                         for line in function.body]


# all

def header(text, renames, changed):
    """The header's prototypes with the parameters' names of the functions, and the types apply() changed."""
    for function, (returns, params) in changed.items():
        text, count = re.subn(rf"^\w+ {function}\([^;{{]*\);", f"{returns} {function}({params});", text, flags=re.M)
        if count != 1:
            raise SystemExit(f"sound_tidy: no prototype of {function}")
    for function, renamed in renames.items():
        def named(found):
            line = found[0]
            for old, new in renamed.items():
                line = re.sub(rf"\b{old}\b", new, line)
            return line
        text = re.sub(rf"^[\w ]+[ *]{function}\([^;{{]*\);", named, text, flags=re.M)
    return text


def member_widths(records):
    """{member: width} of the structures' members that have one width wherever a structure has them."""
    found = {}
    for kind, name in re.findall(r"^\t+(\w+) (\w+)(?:\[\w+\])?;", records, re.M):
        width = WIDTHS.get(kind)
        found[name] = width if found.get(name, width) == width else 0
    return {name: width for name, width in found.items() if width}


def apply(texts, names, members, signatures, renames, kept, differences):
    """The rules over 'texts'; 'members' {member: width}, 'signatures' {function the C calls: its parameters' types},
    'renames' {function: {local: name}} (game_profile.SOUND_LOCAL_NAMES)."""
    functions = {entry: Function(text) for entry, text in texts.items()}
    by_name = {function.name: function for function in functions.values()}
    before = {name: function.params for name, function in by_name.items()}
    shift_add(by_name)

    def typed(outside):
        out = dict(outside)
        for function in functions.values():
            out[function.name] = [param[:re.search(r"(\w+)$", param).start()].strip()
                                  for param in function.params.split(", ") if param != "void"]
        return out

    changed = {name: ("uint16_t", function.params) for name, function in by_name.items()
               if function.params != before[name]}
    signatures = typed(signatures)
    for function in functions.values():
        copies(function, kept.get(function.name, ()))
    for function in functions.values():
        loops(function)
    for function in functions.values():
        high_bytes(function)
        bit_rules(function, members)
        tests(function)
        copies(function, kept.get(function.name, ()))
        loops(function)
    changed.update({name: ("void", params) for name, params in byte_outputs(by_name, typed(signatures)).items()})
    changed.update(high_words(by_name))
    changed.update(unused_pairs(by_name, typed(signatures)))
    signatures = typed(signatures)
    for function in functions.values():
        exits(function)
        narrow(function, members)
        split_words(function)
        copies(function, kept.get(function.name, ()))
        casts(function, members, signatures)
        halves(function)
        bit_locals(function)
        dead_stores(function)
        sums(function)
        renamed = renames.get(function.name, {})
        for old, new in renamed.items():
            if old not in function.types() and not re.search(rf"\b{old}\b", function.params):
                raise SystemExit(f"SOUND_LOCAL_NAMES: {function.name} has no {old}")
            if new in function.types():
                raise SystemExit(f"SOUND_LOCAL_NAMES: {function.name} has a {new} already")
            function.declarations = re.sub(rf"\b{old}\b", new, function.declarations)
            function.params = re.sub(rf"\b{old}\b", new, function.params)
            function.body = [re.sub(rf"(?<![\w.])(?<!->){old}\b", new, line) for line in function.body]
        named_differences(function, differences)
    changed = {name: (returns, by_name[name].params) for name, (returns, _) in changed.items()}
    for entry, function in functions.items():
        texts[entry] = function.text()
    return changed
