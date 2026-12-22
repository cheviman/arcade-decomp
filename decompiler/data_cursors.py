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
    def __init__(self, texts, casts, labels, wrapped, kept):
        self.texts, self.casts, self.labels = texts, casts, labels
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
            for (kind, name), (first, last) in zip(callee.params, arguments):
                word = code[first:last]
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
                if at in targets:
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
            if node[1].startswith("*"):
                self.broke(node, "an increment through a pointer")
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
        return text if re.fullmatch(r"\*?\w+", text) else f"({text})"

    def data_read(self, function, render, place, kind):
        text = self.written(function, render, place)
        if kind is None:
            return self.parenthesised(text)
        return f"((const {kind} *){self.parenthesised(text)})"

    def byte_read(self, function, render, place):
        text = self.written(function, render, place)
        return f"*{self.parenthesised(text)}"

    # ---- the whole ----

    def run(self):
        self.assigned = {}
        self.dead = {function.name: self.unread(function) for function in self.functions.values()}
        for function in self.functions.values():
            for name in self.dead[function.name]:
                function.nodes.pop(name, None)
                self.parent.pop((function.name, name), None)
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


def rewrite(texts, casts, labels, wrapped, kept, header):
    """texts changed in place; casts: {record macro: type}; labels: the names of the data's places.
    Returns (header with the prototypes, {count}, Counter of why groups stayed numbers)."""
    made = Pass(texts, casts, labels, wrapped, kept)
    turned, left = made.run()
    counts = Counter()
    by_entry = defaultdict(list)
    for function in made.functions.values():
        by_entry[function.entry].append(function)
    for entry, functions in by_entry.items():
        text = texts[entry]
        for function in sorted(functions, key=lambda item: -item.head[0]):
            start, end = function.body
            body = made.render(function, turned, text)(start, end)
            names = {node for name, node in turned if name == function.name and node in function.locals}
            body = declarations(body, names)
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
