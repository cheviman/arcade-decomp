"""
Name:        place_splits.py
Description: a variable that holds a place of the screen in one part of a function and a number in another, as two
             variables: its webs by liveness over the flow of the written C, the webs a place is put into renamed
             and typed
Version:     0.1.0
Created:     22-12-2026
Modified:    22-12-2026
Author:      Sebastian Toyos

Works on the C of one function as the emitter writes it: a statement a line, braces on lines of their own. Off unless
a game's rules call split().
"""
import re

CONTROL = re.compile(r"(?:else )?if \(.*\)$|while \(.*\)$|for \(.*\)$|switch \(.*\)$")
LABEL = re.compile(r"(?:case .+|default|\w+):$")


class Flow:
    """The statements of a body as a graph: nodes[n] = (line index, text), next[n] = the nodes that follow."""

    def __init__(self, lines, first, last):
        self.lines, comment = [], False
        for index in range(first, last):
            text = lines[index].strip()
            if comment or text.startswith("/*"):
                comment = "*/" not in text
                continue
            text = re.sub(r"\s*/\*.*?\*/", "", text)    # (a comment after a statement)
            if text:
                self.lines.append((index, text))
        self.at = 0
        self.nodes, self.next, self.labels, self.jumps = [(None, "")], [[]], {}, []    # (node 0: the way out)
        tree = []
        while self.at < len(self.lines):
            tree.append(self.statement())
        self.entry = self.build(("block", tree), 0, None, None)
        for node, label in self.jumps:
            self.next[node] = [self.labels[label]]

    # ---- the tree ----

    def take(self):
        self.at += 1
        return self.lines[self.at - 1]

    def peek(self):
        return self.lines[self.at][1] if self.at < len(self.lines) else ""

    def statement(self):
        index, text = self.take()
        if text == "{":
            inside = []
            while self.peek() != "}" and not self.peek().startswith("} while"):
                inside.append(self.statement())
            if self.peek() == "}":
                self.take()
            return ("block", inside)
        if text == "do":
            body = self.statement()
            at, tail = self.take()
            if not re.match(r"(?:\} )?while \(.*\);$", tail):
                raise SystemExit(f"place_splits: a do without its while: {tail}")
            return ("do", body, at, tail)
        if CONTROL.match(text):
            body = self.statement()
            if text.startswith(("if", "else if")):
                other = None
                if self.peek() == "else":
                    self.take()
                    other = self.statement()
                elif self.peek().startswith("else if"):
                    other = self.statement()
                return ("if", index, text, body, other)
            return (text.split()[0], index, text, body)
        return ("line", index, text)

    # ---- the graph, from the end back ----

    def node(self, index, text, following):
        self.nodes.append((index, text))
        self.next.append(list(following))
        return len(self.nodes) - 1

    def build(self, tree, follow, leave, again):
        kind = tree[0]
        if kind == "block":
            for each in reversed(tree[1]):
                follow = self.build(each, follow, leave, again)
            return follow
        if kind == "line":
            _, index, text = tree
            if text == "break;":
                return self.node(index, text, [leave])
            if text == "continue;":
                return self.node(index, text, [again])
            if re.match(r"return\b", text):
                return self.node(index, text, [0])
            if text.startswith("goto "):
                node = self.node(index, text, [])
                self.jumps.append((node, text[5:-1]))
                return node
            node = self.node(index, text, [follow])
            if LABEL.match(text):
                self.labels[text[:-1]] = node
            return node
        if kind == "if":
            _, index, text, body, other = tree
            no = follow if other is None else self.build(other, follow, leave, again)
            return self.node(index, text, [self.build(body, follow, leave, again), no])
        if kind == "do":
            _, body, index, text = tree
            test = self.node(index, text, [follow])
            start = self.build(body, test, follow, test)
            self.next[test].append(start)
            return start
        if kind in ("for", "while"):
            _, index, text, body = tree
            test = self.node(index, text, [] if "(;;)" in text else [follow])
            self.next[test].append(self.build(body, test, follow, test))
            return test
        _, index, text, body = tree    # switch
        cases, after = [], follow
        for each in reversed(body[1]):
            after = self.build(each, after, follow, again)
            if each[0] == "line" and re.match(r"(?:case .+|default):$", each[2]):
                cases.append(after)
        if not any(each[0] == "line" and each[2] == "default:" for each in body[1]):
            cases.append(follow)
        return self.node(index, text, cases)


def occurrences(text, name):
    """[(start, is the statement's target)] of 'name' in a statement, and how the statement writes it: None, "set"
    (name = ...), "same" (name += ..., name++, &name: the same variable changed)."""
    found = [match.start() for match in re.finditer(rf"(?<![\w.])(?<!->){name}\b", text)]
    if not found:
        return [], None
    if re.match(rf"{name} = ", text):
        return [(start, start == 0) for start in found], "set"
    if re.match(rf"{name} ([-+|&^*/]|<<|>>)= |{name}(\+\+|--);", text) or re.search(rf"(?<!&)&{name}\b(?! [!=<>+*-])", text):
        return [(start, False) for start in found], "same"
    return [(start, False) for start in found], None


def split(text, name, new, seed, keeps=None, entry=False):
    """The C of a function with the webs of 'name' that hold a place named 'new' (renamed() declares it). A web
    holds a place when a statement matching 'seed' writes it; its other writes must change the place (name += ...,
    &name) or match 'keeps'. entry: the value the function is entered with is a place too. Returns
    (the text, how many webs keep 'name')."""
    lines = text.split("\n")
    first = next(index for index, line in enumerate(lines) if line == "{") + 1
    last = next(index for index in range(len(lines) - 1, -1, -1) if lines[index] == "}")
    declaration = re.compile(r"\t+(?:const )?(?:struct \w+|u?int\d+_t|bool|video_pixel) .*;$")
    body = [("" if declaration.match(line) else line) for line in lines]
    flow = Flow(body, first, last)
    count = len(flow.nodes)
    reaching = [set() for _ in range(count)]    # the writes that may have given 'name' its value
    reaching[flow.entry] = {0}
    writes = {node: occurrences(flow.nodes[node][1], name) for node in range(count)}
    pending = list(range(count))
    while pending:
        node = pending.pop()
        _, how = writes[node]
        out = {node} if how else reaching[node]
        for follower in flow.next[node]:
            if not out <= reaching[follower]:
                reaching[follower] |= out
                pending.append(follower)
    parent = {}

    def find(item):
        while parent.setdefault(item, item) != item:
            parent[item] = parent[parent[item]]
            item = parent[item]
        return item

    uses = {}
    for node in range(count):
        found, how = writes[node]
        read = [start for start, target in found if not target]
        if read:
            if not reaching[node]:
                continue
            for each in reaching[node]:
                parent[find(each)] = find(min(reaching[node]))
            uses[node] = min(reaching[node])
            if how == "same":
                parent[find(node)] = find(uses[node])
    places = {find(node) for node, (_, how) in writes.items() if how and re.search(seed, flow.nodes[node][1])}
    if entry:
        places.add(find(0))
    if not places:
        raise SystemExit(f"place_splits: {name}: no place is put into it")
    for node, (_, how) in writes.items():
        statement = flow.nodes[node][1]
        if how == "set" and find(node) in places and not re.search(seed, statement) \
                and not (keeps and re.search(keeps, statement)):
            raise SystemExit(f"place_splits: {name}: a number and a place meet at: {statement}")
    if not entry and find(0) in places:
        raise SystemExit(f"place_splits: {name}: a place meets the value it is entered with")
    edits = {}
    kept = set()
    for node in range(count):
        found, how = writes[node]
        for start, target in found:
            web = find(node if target or (how == "same") else uses[node])
            if web in places:
                edits.setdefault(flow.nodes[node][0], set()).add((flow.nodes[node][1], start))
            else:
                kept.add(web)
    for index, spots in edits.items():
        statement = lines[index].strip()
        indent = lines[index][:len(lines[index]) - len(lines[index].lstrip("\t"))]
        for _, start in sorted(spots, key=lambda spot: -spot[1]):
            statement = statement[:start] + new + statement[start + len(name):]
        lines[index] = indent + statement
    return "\n".join(lines), len(kept)
