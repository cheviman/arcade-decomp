"""
Name:        data_cursors.py
Description: the variables and parameters that only walk the program's data, as const pointers (memory.DATA_CURSORS)
Version:     0.1.0
Created:     22-12-2026
Modified:    22-12-2026
Author:      Sebastian Toyos

A uint32_t local, a uint32_t parameter or what a uint32_t * parameter points to is a node. Nodes that are assigned or
passed to one another are one group. A group becomes const uint8_t * when every use of each of its names is one of:
a place of a table of the program's data (NAME_ADDRESS, with bytes added) or another node of the group put in it,
bytes added to or taken from it, a data record read over it (RECORD(x)), a byte read through it, pointer_to or
rom_pointer of it where a const pointer is kept, a comparison with a place of the data or a node, a store in a field
(address_of, once, at the store), or its handing to a function's node. Any other use leaves the whole group a number.
The sums are the V60's: what is added goes through int32_t."""
import re
from collections import Counter, defaultdict

HEAD = re.compile(r"^((?:static )?[\w][\w \*]*?)\b(\w+)\(([^()]*)\)\n\{", re.M)
DECL = re.compile(r"^(\t+)uint32_t ([^;()]*(?:\([^;]*\))?[^;]*);$", re.M)
COMMENT = re.compile(r"/\*.*?\*/|//[^\n]*", re.S)
ADDRESS = re.compile(r"(\w+)_ADDRESS$")
LITERAL = re.compile(r"(0x[0-9A-Fa-f]+|\d+)u?$")
COMPARE = re.compile(r"==|!=|<=|>=|(?<![-<>])[<>](?![<>=])")


def blank(text):
    return COMMENT.sub(lambda found: re.sub(r"[^\n]", " ", found.group(0)), text)


def pair(code, opening):
    """The place of the parenthesis that closes the one at 'opening'."""
    depth = 0
    for at in range(opening, len(code)):
        depth += {"(": 1, ")": -1}.get(code[at], 0)
        if not depth:
            return at
    return len(code) - 1


def split(code, start, end, marks):
    """[(start, end)] of code[start:end] cut at the characters of 'marks' outside parentheses and brackets."""
    parts, depth, last = [], 0, start
    for at in range(start, end):
        character = code[at]
        if character in "([{":
            depth += 1
        elif character in ")]}":
            depth -= 1
        elif not depth and character in marks:
            parts.append((last, at))
            last = at + 1
    parts.append((last, end))
    return parts


def trim(code, start, end):
    while start < end and code[start] in " \t\n":
        start += 1
    while end > start and code[end - 1] in " \t\n":
        end -= 1
    return start, end


def terms(code, start, end):
    """[(sign, start, end)] of a sum."""
    found, depth, last, sign, at = [], 0, start, "+", start
    while at < end:
        character = code[at]
        if character in "([":
            depth += 1
        elif character in ")]":
            depth -= 1
        elif not depth and code[at:at + 3] in (" + ", " - "):
            found.append((sign, *trim(code, last, at)))
            sign, last = code[at + 1], at + 3
            at += 2
        at += 1
    found.append((sign, *trim(code, last, end)))
    return found


class Function:
    def __init__(self, entry, found, code, end):
        self.entry, self.name, self.code = entry, found.group(2), code
        self.head = (found.start(3), found.end(3))
        self.body = (found.end(), end)
        self.params = []          # (type, name)
        for item in [item.strip() for item in found.group(3).split(",") if item.strip() and item.strip() != "void"]:
            made = re.fullmatch(r"(.*?[ \*])(\w+)", item)
            self.params.append((made.group(1).strip(), made.group(2)))
        self.nodes = {}           # name -> (name as written: x or *p_x)
        for kind, name in self.params:
            if kind == "uint32_t":
                self.nodes[name] = name
            elif kind == "uint32_t *":
                self.nodes[f"*{name}"] = f"*{name}"
        self.locals = set()
        for found_decl in DECL.finditer(code, *self.body):
            start = found_decl.start(2)
            for first, last in split(code, start, found_decl.end(2), ","):
                made = re.match(r"\s*(\w+)\s*(=|$)", code[first:last])
                if made:
                    self.nodes[made.group(1)] = made.group(1)
                    self.locals.add(made.group(1))
        # a name declared again in an inner block, or as another type, is two things
        for name in list(self.locals):
            if len(re.findall(rf"\b(?:u?int\d+_t|struct \w+ \*|\*)\s*{name}\b\s*[=;,]", code[self.body[0]:self.body[1]])) > 1:
                self.nodes.pop(name, None)


class Pass:
    def __init__(self, texts, casts, labels, wrapped, kept, split=frozenset(), places=(), bounds=frozenset(),
                 numbers=frozenset(), outputs=frozenset()):
        self.bounds, self.numbers, self.outputs = bounds, numbers, outputs
        self.boundaries = defaultdict(list)    # function -> [(statement start, end, [(arg start, end, callee node)])]
        self.places = [(name, re.compile(expression)) for name, expression in places]
        self.texts, self.casts, self.labels = texts, casts, labels
        self.split = split        # (function, node name): put a place in it and hand it at once, through a cursor
        self.sites = defaultdict(list)    # function -> [Site]
        self.skipped = defaultdict(set)   # function -> the places of the names the sites replace
        self.functions = {}
        self.parent = {}
        self.broken = {}          # node -> why
        self.sources = set()
        self.spares = defaultdict(list)
        self.edits = defaultdict(dict)    # (function) -> {(start, end): (render, [nodes it is for])}
        for entry, text in texts.items():
            code = blank(text)
            heads = list(HEAD.finditer(code))
            for number, found in enumerate(heads):
                end = heads[number + 1].start() if number + 1 < len(heads) else len(code)
                function = Function(entry, found, code, end)
                self.functions[function.name] = function
        for function in self.functions.values():
            for node in function.nodes:
                self.parent[function.name, node] = (function.name, node)
        for function in self.functions.values():
            if function.name in wrapped:
                for kind, name in function.params:
                    self.broke((function.name, name if kind == "uint32_t" else f"*{name}"), "called through a slot")
            if function.name in kept:
                for node in function.nodes:
                    self.broke((function.name, node), "coins and credits")

    def find(self, node):
        while self.parent[node] != node:
            self.parent[node] = self.parent[self.parent[node]]
            node = self.parent[node]
        return node

    def join(self, first, second):
        self.parent[self.find(first)] = self.find(second)

    def broke(self, node, why):
        if node in self.parent:
            self.broken.setdefault(node, why)

    # ---- what an expression is ----

    def place(self, function, start, end):
        """('node', node, offsets) or ('data', label, offsets) of a sum with one such term, else None."""
        code = function.code
        start, end = trim(code, start, end)
        while code[start:start + 1] == "(" and pair(code, start) == end - 1:
            start, end = trim(code, start + 1, end - 1)
        found, offsets = None, []
        for sign, first, last in terms(code, start, end):
            word = code[first:last]
            address = ADDRESS.match(word)
            if not offsets and self.listed(function, code[start:end]):
                return ("listed", (start, end), [])
            if word in function.nodes:
                term = ("node", (function.name, word))
            elif address and address.group(1) in self.labels:
                term = ("data", address.group(1))
            else:
                if word.startswith("-") or not word:
                    return None
                offsets.append((sign, first, last))
                continue
            if found or sign == "-":
                return None
            found = term
        return (*found, offsets) if found else None

    def listed(self, function, word):
        """Whether 'word', in 'function', is one of memory.DATA_CURSOR_PLACES: a number that is a place of the data."""
        return any(name in (None, function.name) and expression.fullmatch(word) for name, expression in self.places)

    def offset_text(self, function, render, offsets):
        code, out = function.code, ""
        for sign, first, last in offsets:
            word = code[first:last]
            literal = LITERAL.match(word)
            if literal:
                value = int(literal.group(1), 0)
                if value >= 0x80000000:
                    sign, word = "-" if sign == "+" else "+", f"0x{0x100000000 - value:X}u"
                out += f" {sign} {word}"
            else:
                inner = render(first, last)
                if inner.startswith("(") and pair(inner, 0) == len(inner) - 1:
                    inner = inner[1:-1]
                out += f" {sign} (int32_t)({inner})"
        return out

    def written(self, function, render, place):
        kind, what, offsets = place
        if kind == "listed":
            return f"rom_pointer({render(*what)})"
        added = self.offset_text(function, render, offsets)
        if kind == "node":
            return what[1] + added
        return f"(const uint8_t *){what}_data{added}" if added else f"{what}_data"

    def put(self, function, span, place, form, nodes):
        """The edit of 'span' (a place): form(its C) when the group of 'nodes' is turned."""
        self.edits[function.name][span] = (lambda render, p=place, f=form: f(self.written(function, render, p)),
                                           nodes)

    # ---- the uses ----

    def assignments(self, function):
        """Every statement that puts something in a node, and the declarations with a value."""
        code, seen = function.code, set()
        start, end = function.body
        statements = []
        for found in re.finditer(r"^\t+(\*?\w+) (=|\+=|-=) ([^;]*);$", code[:end], re.M):
            if found.start() >= start and found.group(1) in function.nodes:
                statements.append((found.group(1), found.group(2), found.start(3), found.end(3), found.start(1)))
        for found in DECL.finditer(code, start, end):
            for first, last in split(code, found.start(2), found.end(2), ","):
                made = re.match(r"(\s*)(\w+)\s*=\s*", code[first:last])
                if made and made.group(2) in function.nodes:
                    statements.append((made.group(2), "decl", first + made.end(), last, first + len(made.group(1))))
        for name, operator, first, last, at in statements:
            if at in self.skipped[function.name]:
                continue
            node = (function.name, name)
            seen.add(at)
            if operator in ("+=", "-="):
                sums = terms(code, *trim(code, first, last))
                word = code[first:last].strip()
                literal = LITERAL.match(word)
                if literal and int(literal.group(1), 0) < 0x80000000:
                    continue
                if not sums:
                    self.broke(node, "sum")
                self.edits[function.name][first, last] = (
                    lambda render, a=first, b=last: f"(int32_t)({render(a, b)})", [node])
                continue
            word = code[first:last].strip()
            if operator == "decl" and word in ("0", "0u"):
                self.edits[function.name][first, last] = (lambda render: "NULL", [node])
                continue
            handed = re.fullmatch(r"handed\((\w+)\)", word)    # (object_types.py writes it after: a copy)
            if handed and handed.group(1) in function.nodes:
                self.join(node, (function.name, handed.group(1)))
                seen.add(("rhs", first, last))
                continue
            place = self.place(function, first, last)
            if place is None:
                made = re.fullmatch(r"(?:pointer_to|rom_pointer)\((.*)\)", word)
                self.broke(node, "a value of another kind: " + re.sub(r"0x\w+|\d+", "N", word)[:40])
                continue
            if place[0] == "node":
                self.join(node, place[1])
            else:
                self.sources.add(node)
            seen.add(("rhs", first, last))
            self.put(function, (first, last), place, lambda text: text, [node])
        return statements

    def enclosing(self, code, at, floor):
        """(opening parenthesis, callee or keyword) around 'at', or None."""
        depth = 0
        while at > floor:
            at -= 1
            if code[at] == ")":
                depth += 1
            elif code[at] == "(":
                if not depth:
                    word = re.search(r"(\w+) ?$", code[max(floor, at - 60):at])
                    return at, word.group(1) if word else ""
                depth -= 1
            elif code[at] in ";{}" and not depth:
                return None
        return None

    def calls(self, function):
        """The arguments of every call of a generated function."""
        code = function.code
        start, end = function.body
        for found in re.finditer(r"\b(\w+)\(", code[:end]):
            if found.start() < start or found.group(1) not in self.functions:
                continue
            callee = self.functions[found.group(1)]
            closing = pair(code, found.end() - 1)
            arguments = [trim(code, a, b) for a, b in split(code, found.end(), closing, ",")]
            handed_at = []
            if function.name in self.bounds:
                self.boundaries[function.name].append((code.rfind("\n", 0, found.start()) + 1,
                                                       code.find("\n", closing), handed_at))
            for (kind, name), (first, last) in zip(callee.params, arguments):
                word = code[first:last]
                # (a result only: what comes in is read by no one, so the number is not made a pointer)
                own = word.removeprefix("p_") != word and (function.name, word) in self.outputs
                if kind == "uint32_t *" and (callee.name, name) in self.outputs and not own:
                    value = word[1:] if word.startswith("&") else f"*{word}"
                    if not (word.startswith("&") and word[1:] in self.dead[function.name]):
                        self.boundaries[function.name].append(
                            (code.rfind("\n", 0, found.start()) + 1, code.find("\n", closing),
                             [(first, last, (callee.name, f"*{name}"), "output")]))
                        continue
                if function.name in self.bounds and kind == "uint32_t *":
                    handed_at.append((first, last, (callee.name, f"*{name}")))
                    continue
                if kind == "uint32_t" and (callee.name, name) in self.numbers:
                    place = self.place(function, first, last)
                    if place is not None:    # (memory.DATA_CURSOR_NUMBERS: the parameter stays a number)
                        if place[0] == "node":
                            self.put(function, (first, last), place, lambda text: f"address_of({text})", [place[1]])
                    continue
                if first in self.skipped[function.name]:
                    self.sources.add((callee.name, f"*{name}"))
                    # (a site that is not written leaves the number: the call gets a pointer of its own)
                    if function.name not in self.bounds:
                        self.boundaries[function.name].append((code.rfind("\n", 0, found.start()) + 1,
                                                               code.find("\n", closing),
                                                               [(first, last, (callee.name, f"*{name}"))]))
                    continue
                if kind == "uint32_t":
                    node = (callee.name, name)
                    place = self.place(function, first, last)
                    if place is None:
                        self.broke(node, "handed a value of another kind")
                        continue
                    if place[0] == "node":
                        self.join(node, place[1])
                    else:
                        self.sources.add(node)
                    self.put(function, (first, last), place, lambda text: text, [node])
                elif kind == "uint32_t *":
                    node = (callee.name, f"*{name}")
                    if word.startswith("&") and word[1:] in self.dead[function.name]:
                        # (only there to be written: a variable of its own where the node is a pointer)
                        self.edits[function.name][first, last] = (lambda render, v=word[1:]: f"&{v}_data", [node])
                        self.spares[function.name].append((word[1:], node))
                    elif word.startswith("&") and word[1:] in function.nodes:
                        self.join(node, (function.name, word[1:]))
                    elif f"*{word}" in function.nodes:
                        self.join(node, (function.name, f"*{word}"))
                    else:
                        self.broke(node, "handed another address")

    def unread(self, function):
        """The locals that are only declared and handed by their address, once: what comes back is read by no one."""
        start, end = function.body
        dead = set()
        for name in function.locals:
            found = [match.start() for match in re.finditer(rf"(?<![\w.>]){name}\b", function.code[:end])
                     if match.start() >= start]
            if len(found) == 2 and function.code[found[1] - 1] == "&":
                dead.add(name)
        return dead

    def uses(self, function):
        code = function.code
        start, end = function.body
        assigned = [(a, b) for _, _, a, b, _ in self.assigned[function.name]]
        targets = {at for _, _, _, _, at in self.assigned[function.name]}
        declared = [(found.start(), found.end()) for found in DECL.finditer(code, start, end)]
        for name in function.nodes:
            node = (function.name, name)
            plain = name.lstrip("*")
            for found in re.finditer(rf"(?<![\w.]){plain}\b", code[:end]):
                at, stop = found.start(), found.end()
                if at < start or code[at - 2:at] == "->":
                    continue
                if name.startswith("*"):
                    if code[at - 1] == "*" and not re.search(r"[\w)\]] $", code[at - 5:at - 1]):
                        at -= 1
                    else:    # (the pointer itself: handed on to another function's node)
                        where = self.enclosing(code, at, start)
                        if not (where and where[1] in self.functions and re.match(r"\s*[,)]", code[stop:])):
                            self.broke(node, "the pointer used otherwise")
                        continue
                if at in targets or at in self.skipped[function.name] \
                        or at + len(name) - len(plain) in self.skipped[function.name]:
                    continue
                if any(first <= at < last for first, last in declared) and not any(a <= at < b for a, b in assigned):
                    continue
                self.use(function, node, at, stop, assigned)

    def use(self, function, node, at, stop, assigned):
        code = function.code
        start, end = function.body
        if code[max(start, at - 7):at] == "handed(":    # (the assignment already joined them)
            return
        line_start = code.rfind("\n", 0, at) + 1
        line_end = code.find("\n", stop)
        line = code[line_start:line_end]
        if re.fullmatch(rf"\t+(\+\+|--)?\*?\(?\*?{node[1].lstrip('*')}\)?(\+\+|--)?;", line):
            # (of what a pointer names, only as "(*p)++" and "++*p")
            if node[1].startswith("*") and re.fullmatch(rf"\t+\*{node[1][1:]}(\+\+|--);", line):
                self.broke(node, "an increment of the pointer itself")
            return
        if at and code[at - 1] == "&":
            where = self.enclosing(code, at - 1, start)
            if not (where and where[1] in self.functions):
                self.broke(node, "its address to " + (where[1] if where else "?"))
            return
        # the innermost call, comparison or statement it is part of
        where = self.enclosing(code, at, start)
        while where and not where[1]:    # (parentheses of a sum)
            where = self.enclosing(code, where[0], start)
        if where and where[1] not in ("if", "while"):
            opening, callee = where
            closing = pair(code, opening)
            argument = next(trim(code, a, b) for a, b in split(code, opening + 1, closing, ",") if a <= at < b + 1)
            place = self.place(function, *argument)
            begin = opening - len(callee) - (1 if code[opening - 1] == " " else 0)
            if callee in self.functions:
                if place is None:
                    self.broke(node, f"part of what {callee} takes")
                return
            if place is None or place[0] != "node" or place[1] != node:
                if any(a <= at < b for a, b in assigned):
                    return    # (the assignment already says what it is)
                self.broke(node, f"part of an argument of {callee}")
                return
            if callee in self.casts:
                kind = self.casts[callee]
                if kind == "uint8_t":
                    self.edits[function.name][begin, closing + 1] = (
                        lambda render, p=place: self.data_read(function, render, p, None), [node])
                else:
                    self.edits[function.name][begin, closing + 1] = (
                        lambda render, p=place, k=kind: self.data_read(function, render, p, k), [node])
            elif callee == "mem_read8":
                self.edits[function.name][begin, closing + 1] = (
                    lambda render, p=place: self.byte_read(function, render, p), [node])
            elif callee in ("rom_pointer", "pointer_to"):
                if callee == "pointer_to" and not self.kept_const(function, line, begin - line_start, closing):
                    self.broke(node, "pointer_to where it may be written")
                    return
                self.edits[function.name][begin, closing + 1] = (
                    lambda render, p=place: self.parenthesised(self.written(function, render, p)), [node])
            else:
                self.broke(node, f"argument of {callee}")
            return
        first, last = (where[0] + 1, pair(code, where[0])) if where else (line_start, line_end)
        for a, b in split(code, first, last, "&|?:") if where else [(first, last)]:
            if a <= at < b + 1:
                first, last = a, b
        compared = COMPARE.search(code, first, last)
        if compared:
            left, right = (first, compared.start()), (compared.end(), last)
            mine, other = (left, right) if left[0] <= at < left[1] else (right, left)
            if not where:
                made = re.match(r"\t+(?:\w+ = )", line)
                if made and mine[0] == line_start:
                    mine = (line_start + made.end(), mine[1])
                mine = (mine[0], mine[1] - (1 if code[mine[1] - 1] == ";" else 0))
            first_place, second_place = self.place(function, *mine), self.place(function, *other)
            word = code[other[0]:other[1]].strip().rstrip(";")
            if first_place and first_place[0] == "node" and (second_place or word in ("0", "0u")):
                self.put(function, trim(code, *mine), first_place, lambda text: text, [node])
                if second_place:
                    if second_place[0] == "node":
                        self.join(node, second_place[1])
                    self.put(function, trim(code, *other), second_place, lambda text: text, [node])
                else:
                    self.edits[function.name][trim(code, *other)] = (lambda render: "NULL", [node])
                return
            self.broke(node, "compared with a number")
            return
        if any(a <= at < b for a, b in assigned):
            return
        stored = re.match(r"(\t+)([\w\[\]]+(?:(?:->|\.)[\w\[\]]+)+) = ([^=;]+);$", line)
        if stored and line_start + stored.start(3) <= at:
            span = (line_start + stored.start(3), line_start + stored.end(3))
            place = self.place(function, *span)
            if place and place[0] == "node":
                self.put(function, span, place, lambda text: f"address_of({text})", [node])
                return
        self.broke(node, "used as a number: " + re.sub(r"0x\w+|\b\d+u?\b", "N", line.strip())[:50])

    def kept_const(self, function, line, column, closing):
        made = re.match(r"\t+(\w+) = (?:\(const [^)]*\*\))?pointer_to\(", line)
        if not made:
            return False
        return re.search(rf"\bconst (?:struct )?\w+ \*(?:\w+(?: = \w+)?, \*)*{made.group(1)}\b", function.code) is not None

    @staticmethod
    def parenthesised(text):
        return text if re.fullmatch(r"\w+", text) else f"({text})"

    def data_read(self, function, render, place, kind):
        text = self.written(function, render, place)
        if kind is None:
            return self.parenthesised(text)
        return f"((const {kind} *){self.parenthesised(text)})"

    def byte_read(self, function, render, place):
        text = self.written(function, render, place)
        return f"*{self.parenthesised(text)}"

    # ---- a place put in a variable and handed at once ----

    def find_sites(self, function):
        """"V = PLACE;" followed by calls of the same block that take V by its address, where V's node is one of
        self.split: the calls can take a cursor of their own, and V its number back after them."""
        code = function.code
        start, end = function.body
        if function.name in self.bounds:    # (its calls make their own pointers)
            return
        for found in re.finditer(r"^(\t+)(\*?\w+) = ([^;]*);\n", code[:end], re.M):
            indent, name = found.group(1), found.group(2)
            if found.start() < start or (function.name, name) not in self.split:
                continue
            place = self.place(function, *found.span(3))
            if place is None or place[0] == "node":
                continue
            plain = name.lstrip("*")
            handed_word = plain if name.startswith("*") else f"&{plain}"
            calls, at, after = [], found.end(), found.end()
            while True:
                # (statements of the block that do not name V may stand between)
                statement = re.compile(rf"{indent}(?=[^\t\n{{}}])[^\n]*;\n").match(code, at)
                if not statement or re.match(r"\s*(return|break|continue|goto)\b", statement.group(0)):
                    break
                mentions = len(re.findall(rf"(?<![\w.>]){plain}\b", statement.group(0)))
                if not mentions:
                    at = statement.end()
                    continue
                line = re.compile(rf"{indent}(?:[\w\->.\[\]]+ = )?(\w+)\(([^\n]*)\);\n").match(code, at)
                if not line or line.group(1) not in self.functions or mentions != 1:
                    break
                callee = self.functions[line.group(1)]
                arguments = [trim(code, a, b) for a, b in split(code, line.start(2), line.end(2), ",")]
                mine = [(first, f"*{param}") for (kind, param), (first, last) in zip(callee.params, arguments)
                        if kind == "uint32_t *" and code[first:last] == handed_word]
                if len(mine) != 1:
                    break
                calls.append((mine[0][0], (callee.name, mine[0][1])))
                at = after = line.end()
            if not calls:
                continue
            self.sites[function.name].append(dict(indent=indent, name=name, plain=plain, assign=found.span(), place=place,
                                                  value=found.span(3), calls=calls, end=after))
            self.skipped[function.name].add(found.start(2))
            self.skipped[function.name].update(first for first, _ in calls)
            if handed_word.startswith("&"):
                self.skipped[function.name].update(first + 1 for first, _ in calls)

    def place_sites(self, function, turned):
        """The edits of the sites of 'function' (after the pass): {name} of the cursors they declare."""
        code = function.code
        start, end = function.body
        cursors = {}
        skipped = self.skipped[function.name]
        for site in self.sites[function.name]:
            if any(node not in turned for _, node in site["calls"]):
                continue
            name, plain = site["name"], site["plain"]
            cursor = plain[2:] if plain.startswith("p_") else plain
            if not cursor.endswith("cursor"):
                cursor += "_cursor"
            while re.search(rf"\b{cursor}\b", code[function.head[0]:end]) and cursor not in cursors:
                cursor += "_data"
            cursors[cursor] = plain
            # (V's number is read elsewhere: it gets the cursor's after the calls)
            elsewhere = name.startswith("*") or any(
                found.start() >= start and found.start() not in skipped
                and not re.match(r"\tu?int\d+_t ", code[code.rfind("\n", 0, found.start()) + 1:found.start()])
                for found in re.finditer(rf"(?<![\w.>]){plain}\b", code[:end]))
            line = site["assign"]
            place = site["place"]
            self.edits[function.name][line[0] + len(site["indent"]), line[1] - 1] = (
                lambda render, c=cursor, p=place: f"{c} = {self.written(function, render, p)};", [])
            for first, _node in site["calls"]:
                length = len(name.lstrip("*")) + (0 if name.startswith("*") else 1)
                self.edits[function.name][first, first + length] = (lambda render, c=cursor: f"&{c}", [])
            if elsewhere:
                after = f"{site['indent']}{name} = address_of({cursor});\n"
                self.edits[function.name][site["end"], site["end"]] = (lambda render, a=after: a, [])
        return cursors

    def place_boundaries(self, function, turned):
        """Calls from a function left as it is that hand a number's address to a parameter turned into a pointer's:
        through a pointer of their own, and the number back after. Returns how many."""
        code, count = function.code, 0
        written = {first for site in self.sites[function.name] if all(node in turned for _, node in site["calls"])
                   for first, _ in site["calls"]}
        for start, end, handed_at in self.boundaries[function.name]:
            mine = [item for item in handed_at if item[2] in turned and item[0] not in written
                    and not self.is_pointer(function, item, turned)]
            if not mine:
                continue
            line = code[start:end]
            indent = line[:len(line) - len(line.lstrip("\t"))]
            if not re.fullmatch(r"\t+(?:\*?\w+ = )?\w+\(.*\);", line):
                raise SystemExit(f"DATA_CURSORS: {function.name} hands a number in the middle of an expression")
            made = []    # (cursor, the number's lvalue)
            output = len(mine[0]) > 3
            for number, (first, last, *_node) in enumerate(mine):
                word = code[first:last]
                cursor = "cursor" if not number else f"cursor_{number + 1}"
                value = word[1:] if word.startswith("&") else f"*{word}"
                made.append((cursor, value))
                self.edits[function.name][first, last] = (lambda render, c=cursor: f"&{c}", [])
            def statement(render, a=start, b=end, tabs=indent, made=tuple(made), output=output):
                before = "NULL" if output else "rom_pointer({})"
                after = "if ({c} != NULL)\n" + tabs + "\t\t" if output else ""
                return "".join([f"{tabs}{{\n"]
                               + [f"{tabs}\tconst uint8_t *{cursor} = {before.format(value)};\n" for cursor, value in made]
                               + [f"\t{render(a, b)}\n"]
                               + [f"{tabs}\t{after.format(c=cursor)}{value} = address_of({cursor});\n"
                                  for cursor, value in made]
                               + [f"{tabs}}}"])
            self.edits[function.name][start, end] = (statement, [])
            count += 1
        return count

    def is_pointer(self, function, item, turned):
        """Whether what a call hands at 'item' is a pointer already (a node of the caller's that is turned)."""
        word = function.code[item[0]:item[1]]
        node = word[1:] if word.startswith("&") else f"*{word}"
        return (function.name, node) in turned

    # ---- the whole ----

    def run(self):
        self.assigned = {}
        self.dead = {function.name: self.unread(function) for function in self.functions.values()}
        for function in self.functions.values():
            for name in self.dead[function.name]:
                function.nodes.pop(name, None)
                self.parent.pop((function.name, name), None)
            self.find_sites(function)
            self.assigned[function.name] = self.assignments(function)
        for function in self.functions.values():
            self.calls(function)
            self.uses(function)
        members = defaultdict(list)
        for node in self.parent:
            members[self.find(node)].append(node)
        sourced = {self.find(node) for node in self.sources}
        why = {}
        for node, reason in self.broken.items():
            if node in self.parent:
                why.setdefault(self.find(node), reason)
        turned = {node for root, nodes in members.items() if root in sourced and root not in why for node in nodes}
        left = Counter(why[root] for root in sourced if root in why)
        self.report = []
        for root in sorted(sourced, key=str):
            if root in why:
                nodes = members[root]
                self.report.append(f"group of {len(nodes)}: {why[root]}")
                self.report += [f"    {function}:{name}  {self.broken[function, name]}"
                                for function, name in sorted(nodes) if (function, name) in self.broken]
                self.report.append("    nodes: " + " ".join(sorted(f"{function}:{name}" for function, name in nodes)))
        return turned, left

    def render(self, function, turned, text):
        edits = sorted(((span, made) for span, made in self.edits[function.name].items()
                        if all(node in turned for node in made[1])), key=lambda item: (item[0][0], -item[0][1]))

        def rendered(first, last, skip=None):
            out, at = [], first
            for (a, b), made in edits:
                if a < at or b > last or (a, b) == skip:
                    continue
                out.append(text[at:a])
                out.append(made[0](lambda x, y, own=(a, b): rendered(x, y, own)))
                at = b
            out.append(text[at:last])
            return "".join(out)

        return rendered


def declarations(text, names):
    """The uint32_t declarations without 'names', which are declared const uint8_t * instead."""
    def one(found):
        indent, code = found.group(1), found.group(2)
        kept, made = [], []
        for first, last in split(code, 0, len(code), ","):
            item = code[first:last].strip()
            name = re.match(r"(\w+)", item)
            if name and name.group(1) in names:
                made.append("*" + (item if "=" in item else f"{item} = NULL"))
            else:
                kept.append(item)
        if not made:
            return found.group(0)
        lines = [f"{indent}uint32_t {', '.join(kept)};"] if kept else []
        lines.append(f"{indent}const uint8_t {', '.join(made)};")
        return "\n".join(lines)

    return DECL.sub(one, text)


def rewrite(texts, casts, labels, wrapped, kept, header, report=None, sites=False, places=(), bounds=frozenset(),
            numbers=frozenset(), outputs=frozenset()):
    """texts changed in place; casts: {record macro: type}; labels: the names of the data's places.
    Returns (header with the prototypes, {count}, Counter of why groups stayed numbers)."""
    made = Pass(texts, casts, labels, wrapped, kept, places=places, bounds=bounds, numbers=numbers, outputs=outputs)
    turned, left = made.run()
    if sites:    # (what stays a number, split where a place is handed at once, while every callee becomes a pointer)
        wanted = frozenset(node for node in made.parent if node not in turned)
        while True:
            made = Pass(texts, casts, labels, wrapped, kept, wanted, places, bounds, numbers, outputs)
            turned, left = made.run()
            # (a variable that is a pointer's anyway needs no cursor of its own)
            failed = {(function, site["name"]) for function, found in made.sites.items() for site in found
                      if (function, site["name"]) in turned}
            if not failed:
                break
            wanted = wanted - failed
    if report:
        report.write_text("\n".join(made.report) + "\n", encoding="ascii", errors="replace")
    counts = Counter()
    by_entry = defaultdict(list)
    for function in made.functions.values():
        by_entry[function.entry].append(function)
    for entry, functions in by_entry.items():
        text = texts[entry]
        for function in sorted(functions, key=lambda item: -item.head[0]):
            start, end = function.body
            counts["numbers at a call"] += made.place_boundaries(function, turned)
            cursors = made.place_sites(function, turned)
            counts["cursors at a call"] += sum(all(node in turned for _, node in site["calls"])
                                               for site in made.sites[function.name])
            body = made.render(function, turned, text)(start, end)
            names = {node for name, node in turned if name == function.name and node in function.locals}
            body = declarations(body, names)
            if cursors:
                first = re.search(r"^\t[^\n]*;\n", body, re.M)
                body = body[:first.end()] + "".join(f"\tconst uint8_t *{name} = NULL;\n" for name in cursors) \
                    + body[first.end():]
                for name in cursors.values():    # (the number's variable, when nothing names it any more)
                    if len(re.findall(rf"(?<![\w.>]){name}\b", blank(body))) == 1:
                        body = re.sub(rf"^(\t+uint32_t (?:[^;\n]*, )?){name} = 0, ", r"\1", body, flags=re.M)
                        body = re.sub(rf"^(\t+uint32_t [^;\n]*), {name} = 0\b", r"\1", body, flags=re.M)
                        body = re.sub(rf"^\t+uint32_t {name} = 0;\n", "", body, flags=re.M)
            spares = [name for name, node in made.spares[function.name] if node in turned]
            if spares:
                first = re.search(r"^\t[^\n]*;\n", body, re.M)
                body = body[:first.end()] + "".join(f"\tconst uint8_t *{name}_data = NULL;\n" for name in spares) \
                    + body[first.end():]
                for name in spares:    # (the number's variable, when nothing names it any more)
                    if not re.search(rf"&{name}\b", body):
                        body = re.sub(rf"^(\t+uint32_t (?:[^;\n]*, )?){name} = 0, ", r"\1", body, flags=re.M)
                        body = re.sub(rf"^(\t+uint32_t [^;\n]*), {name} = 0\b", r"\1", body, flags=re.M)
                        body = re.sub(rf"^\t+uint32_t {name} = 0;\n", "", body, flags=re.M)
            parameters = []
            for kind, name in function.params:
                if kind == "uint32_t" and (function.name, name) in turned:
                    parameters.append(f"const uint8_t *{name}")
                    counts["parameters"] += 1
                elif kind == "uint32_t *" and (function.name, f"*{name}") in turned:
                    parameters.append(f"const uint8_t **{name}")
                    counts["parameters"] += 1
                else:
                    parameters.append(f"{kind}{'' if kind.endswith('*') else ' '}{name}")
            counts["variables"] += len(names)
            head = ", ".join(parameters) or "void"
            if head != text[function.head[0]:function.head[1]]:
                before = text[function.head[0]:function.head[1]]
                header, found = re.subn(rf"\b{function.name}\({re.escape(before)}\);",
                                        lambda _: f"{function.name}({head});", header)
                if not found:
                    raise SystemExit(f"DATA_CURSORS: no prototype of {function.name}")
            text = text[:function.head[0]] + head + text[function.head[1]:start] + body + text[end:]
        texts[entry] = text
    return header, counts, left


# ---- what the calls hand, checked, and the frozen callers' own versions ----

PROTOTYPE = re.compile(r"^(?:static inline )?([A-Za-z_][\w \*]*?) ?\b(\w+)\(([^()\n]*)\)(?=;|\n\{)", re.M)
CURSOR = re.compile(r"const uint8_t \*+")


def parameters(text):
    """[(type, name)] of a list of parameters."""
    made = []
    for item in [item.strip() for item in text.split(",") if item.strip() not in ("", "void")]:
        found = re.fullmatch(r"(.*?[ \*])(\w+)", item)
        made.append((found.group(1).strip(), found.group(2)) if found else (item, ""))
    return made


def declared(code, head):
    """{name: type} of a function's parameters and locals."""
    names = {name: kind for kind, name in parameters(head.group(3))}
    for found in re.finditer(r"^\t+((?:const )?(?:struct )?\w+) ([^;()=\n:]*(?:=[^;\n]*)?);$", code, re.M):
        kind = found.group(1)
        for first, last in split(found.group(2), 0, len(found.group(2)), ","):
            made = re.match(r"\s*(\**)(\w+)", found.group(2)[first:last])
            if made and kind != "return":
                names[made.group(2)] = f"{kind} {made.group(1)}".strip()
    return names


def mismatch(wanted, argument, names):
    """Whether 'argument' is of another kind than the parameter, where either is a cursor's."""
    word = re.fullmatch(r"([&*]?)(\w+)", argument)
    found = None
    if word and word.group(2) in names:
        found = names[word.group(2)]
        if word.group(1) == "&":
            found += "*" if found.endswith("*") else " *"
        elif word.group(1) == "*":
            found = found[:-1].rstrip()
    if wanted == "const uint8_t **":
        return found != wanted
    if found and CURSOR.fullmatch(found):
        return not (wanted == found or wanted in ("const void *", "const char *"))
    if wanted == "const uint8_t *":
        bare = re.sub(r"\b(?:rom_pointer(?:_if_any)?|\(int32_t\))\((?:[^()]|\([^()]*\))*\)", "", argument)
        return any(names.get(name) in ("uint32_t", "uint32_t *") for name in re.findall(r"(?<![\w.>])[a-z_]\w*\b", bare))
    return False


def check_calls(texts, header):
    """[what] of every call that hands a cursor where a number is taken, or the other way round."""
    taken = {found.group(2): [kind for kind, _ in parameters(found.group(3))] for found in PROTOTYPE.finditer(header)}
    taken = {name: kinds for name, kinds in taken.items() if name not in ("if", "while", "switch", "for")}
    wrong = []
    for text in texts.values():
        code = blank(text)
        heads = list(HEAD.finditer(code))
        for number, head in enumerate(heads):
            end = heads[number + 1].start() if number + 1 < len(heads) else len(code)
            body = code[:end]
            names = declared(body[head.end():], head)
            for found in re.finditer(r"\b(\w+)\(", body[head.end():]):
                callee = found.group(1)
                if callee not in taken:
                    continue
                opening = head.end() + found.end() - 1
                arguments = [body[slice(*trim(body, a, b))] for a, b in
                             split(body, opening + 1, pair(body, opening), ",")]
                for at, (kind, argument) in enumerate(zip(taken[callee], arguments)):
                    if mismatch(kind, argument, names):
                        wrong.append(f"{head.group(2)}: {callee}'s argument {at + 1} ({kind}) is {argument}")
    return wrong


WRAPPER = re.compile(r"^(\t+)\{\n((?:\1\tconst uint8_t \*cursor(?:_\d+)? = rom_pointer\(\*?\w+\);\n)+)"
                     r"((?:\1\t[^\n]*\n)+?)((?:\1\t\*?\w+ = address_of\(cursor(?:_\d+)?\);\n)+)\1\}$", re.M)


def frozen_calls(texts, entries, names, header):
    """In the functions of 'entries' (left as they are), each call with pointers of its own becomes a call of the
    callee's twin that takes the numbers. texts changed in place; returns (header with the twins, the calls)."""
    prototypes = {found.group(2): (found.group(1), parameters(found.group(3)))
                  for found in PROTOTYPE.finditer(header)}
    twins, count = {}, 0

    def one(found):
        nonlocal count
        indent, made, body = found.group(1), found.group(2), found.group(3)
        values = dict(re.findall(r"\*(cursor(?:_\d+)?) = rom_pointer\((\*?\w+)\)", made))
        body = re.sub(rf"^{indent}\t", indent, body, flags=re.M)
        called = [call for call in re.finditer(r"\b(\w+)\(", body)
                  if call.group(1) in prototypes and "&cursor" in body[call.end():pair(body, call.end() - 1)]]
        if len(called) != 1:
            return found.group(0)
        call = called[0]
        closing = pair(body, call.end() - 1)
        arguments = [body[slice(*trim(body, a, b))] for a, b in split(body, call.end(), closing, ",")]
        positions = []
        for at, argument in enumerate(arguments):
            if argument[1:] in values and argument[0] == "&":
                value = values[argument[1:]]
                arguments[at] = value[1:] if value.startswith("*") else f"&{value}"
                positions.append(at)
        positions = tuple(positions)
        callee = call.group(1)
        if twins.setdefault(callee, positions) != positions:
            return found.group(0)
        count += 1
        return (body[:call.start()] + f"{callee}_by_address({', '.join(arguments)})" + body[closing + 1:]).rstrip("\n")

    for entry in entries:
        texts[entry] = WRAPPER.sub(one, texts[entry])
    lines = []
    for callee, positions in sorted(twins.items()):
        kind, listed = prototypes[callee]
        named = {at: re.sub(r"^p_", "", listed[at][1]) + "_cursor" for at in positions}
        head = [f"uint32_t *{name}" if at in named else f"{wanted}{'' if wanted.endswith('*') else ' '}{name}"
                for at, (wanted, name) in enumerate(listed)]
        call = f"{callee}({', '.join('&' + named[at] if at in named else name for at, (_, name) in enumerate(listed))});"
        lines += [f"static inline {kind} {callee}_by_address({', '.join(head)})", "{"]
        lines += [f"\tconst uint8_t *{named[at]} = rom_pointer(*{listed[at][1]});" for at in positions]
        lines += [f"\t{call}" if kind == "void" else f"\tconst {kind} result = {call}"]
        lines += [f"\t*{listed[at][1]} = address_of({named[at]});" for at in positions]
        lines += [] if kind == "void" else ["\treturn result;"]
        lines += ["}", ""]
    if lines:
        end = header.rindex("\n#endif")
        note = "/* (for the callers left as they are, which keep their places in the data as numbers) */"
        header = header[:end] + "\n" + "\n".join([note] + lines) + header[end:]
    return header, count
