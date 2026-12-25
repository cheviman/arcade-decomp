"""
Name:        c_demand.py
Description: over the written C, the whole program: how many low bits of each value anything reads, and the kept
             upper parts, masks and LINKED() bases that are in no bit anything reads go (memory.C_DEMAND; off by
             default)
Version:     0.1.0
Created:     22-12-2026
Modified:    22-12-2026
Author:      Sebastian Toyos

A demand is the number of low bits of a value that can change what the program does. It starts at 0 and only
grows, to the least fixed point over the call graph:

    a condition, comparison, index, address, division, switch or anything not understood reads all the bits;
    + - * & | ^ ~ and << give their low d bits from their operands' low d bits (check_demand.py tries them);
    x >> k reads k bits more; a cast, a narrower variable or field, or "& K" cuts the demand;
    a store into the state reads the field's width;
    a value parameter is read as far as the callee reads it; an out parameter as far as the callee reads what
    comes in and its callers read what comes back; a returned value as far as its callers read it.

A variable's demand is the largest of its reads anywhere in the function, whatever the order. Functions named
other than in a call (tables, the runtime's C, the sound) are read and written whole.
"""
import re
from pathlib import Path

try:
    from decompiler import c_widths
except ImportError:    # (run as a script)
    import c_widths

ALL = 64
COMPOUND = {"+=": "+", "-=": "-", "*=": "*", "/=": "/", "%=": "%", "&=": "&", "|=": "|", "^=": "^", "<<=": "<<",
            ">>=": ">>"}


def bare(node):
    while node.kind == "paren":
        node = node.args[0]
    return node


def constant(node):
    """The value of a constant expression, or None."""
    node = bare(node)
    if node.kind == "const":
        return node.value[1]
    if node.kind == "unary" and node.value == "~":
        inner = constant(node.args[0])
        return None if inner is None else ~inner & 0xFFFFFFFF
    return None


def pure(node):
    """Whether 'node' can go unevaluated."""
    return not any(n.kind in ("assign", "post") or (n.kind == "unary" and n.value in ("++", "--"))
                   or (n.kind == "call" and not (n.args[0].kind == "name" and n.args[0].value == "LINKED"))
                   for n in node.walk())


def width_of(kind):
    """The bits a variable or field of this type holds."""
    if kind and kind[0] == "i":
        return ALL if kind[1] >= 32 else kind[1]
    return ALL


class Program:
    def __init__(self, types):
        self.types = types
        self.functions = {}    # name -> Body
        self.demand = {}    # key -> bits
        self.aliases = {}    # function -> set of (param, param) its callers give the same object
        self.changed = False

    def need(self, key, bits):
        if bits > self.demand.get(key, 0):
            self.demand[key] = bits
            self.changed = True

    def get(self, *key):
        return self.demand.get(key, 0)


class Body:
    def __init__(self, program, path, name, head, first, lines):
        types = program.types
        self.program, self.path, self.name, self.head, self.first = program, path, name, head, first
        self.lines = lines
        self.result, parameters = types.functions[name]
        tokens = c_widths.tokens_of(head)
        start = next(i for i, token in enumerate(tokens) if token[1] == "(")
        try:
            parameters, _ = types.read_parameters(tokens, start + 1)
        except (SyntaxError, IndexError):
            pass
        self.parameters = [(n, k) for n, k in parameters]
        self.function = c_widths.Function(types, name, self.result, self.parameters, lines)
        self.scope = self.function.scope
        self.returns = set()
        self.unread = []    # the names on lines that do not parse
        for number, line in enumerate(lines):
            if re.match(r"\s*(?:else )?return\b", line):
                self.returns.add(number)
            if number not in self.function.statements:
                try:
                    c_widths.parse_line(types, line, self.result)
                except (SyntaxError, IndexError, TypeError, ValueError):
                    self.unread += re.findall(r"[A-Za-z_]\w*", re.sub(r"/\*.*?\*/|//.*", " ", line))
        self.outs = {n for n, k in self.parameters if k and k[0] == "p"}

    # ---- types ----

    def type_of(self, node):
        evaluation = c_widths.Evaluation(self.program.types, self.scope, set())
        try:
            return evaluation.visit(node).new
        except (c_widths.Invalid, RecursionError):
            return None

    # ---- demands ----

    def var(self, name, bits):
        self.program.need(("v", self.name, name), min(bits, width_of(self.scope.get(name))))

    def deref(self, name, bits):
        kind = self.scope.get(name)
        self.program.need(("*", self.name, name), min(bits, width_of(kind[1] if kind and kind[0] == "p" else None)))

    def pointee(self, name):
        """What the object an out parameter points at is read for: here and by the callers."""
        return max(self.program.get("*", self.name, name), self.program.get("out", self.name, name))

    def use(self, node, bits, drop=None):
        """'node' is read for its low 'bits'; with 'drop', the nodes that may go are added to it."""
        kind = node.kind
        if kind == "const":
            return
        if kind == "name":
            name = node.value
            if name in self.scope:
                if name in self.outs and bits:    # (the pointer itself goes somewhere)
                    self.deref(name, ALL)
                    self.program.need(("out", self.name, name), ALL)
                self.var(name, bits)
            return
        if kind == "paren":
            return self.use(node.args[0], bits, drop)
        if kind == "cast":
            target, inner = node.value, self.type_of(node.args[0])
            if target[0] == "i" and target[1] > 1 and inner and inner[0] == "i":
                return self.use(node.args[0], min(bits, width_of(target)), drop)
            return self.use(node.args[0], ALL if bits else 0, drop)
        if kind == "binary":
            return self.binary(node, bits, drop)
        if kind == "unary":
            return self.unary(node, bits, drop)
        if kind == "post":
            return self.update(node.args[0], bits, drop)
        if kind == "assign":
            return self.assign(node, bits, drop)
        if kind == "select":
            self.use(node.args[0], ALL, drop)
            self.use(node.args[1], bits, drop)
            return self.use(node.args[2], bits, drop)
        if kind == "index":
            self.use(node.args[0], ALL, drop)
            return self.use(node.args[1], ALL, drop)
        if kind == "member":
            return self.use(node.args[0], ALL, drop)
        if kind == "call":
            return self.call(node, bits, drop)

    def binary(self, node, bits, drop):
        operator = node.value
        left, right = node.args
        kinds = [self.type_of(left), self.type_of(right)]
        integers = all(k and k[0] == "i" for k in kinds)
        everything = ALL if bits else 0
        if operator in ("==", "!=", "<", ">", "<=", ">=", "&&", "||", "/", "%") or not integers:
            self.use(left, everything, drop)
            return self.use(right, everything, drop)
        if operator in ("<<", ">>"):
            count = constant(right)
            self.use(right, everything, drop)
            if operator == "<<":
                return self.use(left, max(0, bits - count) if count is not None and bits < ALL else bits, drop)
            if count is None or bits + count > 32:
                return self.use(left, everything, drop)
            return self.use(left, bits + count if bits else 0, drop)
        if operator == "&":
            for value, other in ((right, left), (left, right)):
                mask = constant(value)
                if mask is None:
                    continue
                if drop is not None and value is right and bits and mask in (0xFF, 0xFFFF) \
                        and bits <= mask.bit_length():
                    drop.add(id(node))
                low = mask & ((1 << min(bits, 32)) - 1)
                return self.use(other, min(bits, low.bit_length()), drop)
        if operator == "|" and drop is not None and bits:
            kept = bare(left)
            if kept.kind == "binary" and kept.value == "&":
                mask = constant(kept.args[1])
                if mask in (0xFFFF0000, 0xFFFFFF00) and pure(kept.args[0]) and not mask & ((1 << min(bits, 32)) - 1):
                    drop.add(id(node))
                    return self.use(right, bits, drop)
        self.use(left, bits, drop)
        self.use(right, bits, drop)

    def unary(self, node, bits, drop):
        operator, inner = node.value, node.args[0]
        if operator in ("++", "--"):
            return self.update(inner, bits, drop)
        if operator in ("-", "~", "+"):
            return self.use(inner, bits, drop)
        target = bare(inner)
        if operator == "*":
            if target.kind == "name" and target.value in self.outs:
                return self.deref(target.value, bits)
            return self.use(inner, ALL, drop)
        if operator == "&":
            if target.kind == "name" and target.value in self.scope:
                return self.var(target.value, ALL)    # (its address goes somewhere unknown)
            return self.use(inner, ALL, drop)
        return self.use(inner, ALL if bits else 0, drop)

    def update(self, target, bits, drop):
        """++ and --: only a use of the value itself asks more of the target."""
        target = bare(target)
        if target.kind == "name" and target.value in self.scope:
            return self.var(target.value, bits)
        if target.kind == "unary" and target.value == "*" and bare(target.args[0]).kind == "name" \
                and bare(target.args[0]).value in self.outs:
            return self.deref(bare(target.args[0]).value, bits)
        self.use(target, ALL if bits else 0, drop)

    def assign(self, node, bits, drop):
        target, value = bare(node.args[0]), node.args[1]
        if node.value != "=":
            value = c_widths.Node("binary", COMPOUND[node.value], (target, value))
        if target.kind == "name" and target.value in self.scope:
            self.var(target.value, bits)
            wanted = min(max(bits, self.program.get("v", self.name, target.value)),
                         width_of(self.scope[target.value]))
        elif target.kind == "unary" and target.value == "*" and bare(target.args[0]).kind == "name" \
                and bare(target.args[0]).value in self.outs:
            name = bare(target.args[0]).value
            self.deref(name, bits)
            wanted = min(max(bits, self.pointee(name)), width_of(self.scope[name][1]))
        else:
            self.use(target, ALL, drop)
            wanted = width_of(self.type_of(target))
        if node.value != "=" and drop is not None:    # (the compound's own node is never written)
            made = set()
            self.use(value, wanted, made)
            drop.update(made - {id(value)})
            return
        self.use(value, wanted, drop)

    def call(self, node, bits, drop):
        program, types = self.program, self.program.types
        head, arguments = node.args[0], node.args[1:]
        if head.kind == "name" and head.value == "LINKED" and len(arguments) == 2:
            if drop is not None and bits and bits <= 16 and pure(arguments[0]):
                drop.add(id(node))
            self.use(arguments[0], bits if bits > 16 else 0, drop)
            return self.use(arguments[1], bits, drop)
        callee = program.functions.get(head.value) if head.kind == "name" and head.value not in self.scope else None
        if callee is not None and len(arguments) == len(callee.parameters):
            program.need(("ret", callee.name), bits)
            targets = {}    # what is passed by address -> the parameters that get it
            for (name, kind), argument in zip(callee.parameters, arguments):
                if not (kind and kind[0] == "p"):
                    self.use(argument, min(program.get("v", callee.name, name), width_of(kind)), drop)
                    continue
                passed = bare(argument)
                wanted = program.get("*", callee.name, name)
                if passed.kind == "unary" and passed.value == "&" and bare(passed.args[0]).kind == "name" \
                        and bare(passed.args[0]).value in self.scope:
                    local = bare(passed.args[0]).value
                    self.var(local, wanted)
                    program.need(("out", callee.name, name), program.get("v", self.name, local))
                    targets.setdefault(local, []).append(name)
                elif passed.kind == "name" and passed.value in self.outs:
                    self.deref(passed.value, wanted)
                    program.need(("out", callee.name, name), self.pointee(passed.value))
                    targets.setdefault(passed.value, []).append(name)
                elif passed.kind == "unary" and passed.value == "&":
                    self.use(passed.args[0], ALL, drop)
                    program.need(("out", callee.name, name), ALL)
                else:
                    self.use(argument, ALL, drop)
                    program.need(("out", callee.name, name), ALL)
            # the same object by two parameters: they are read as one (and so where this function's own are one)
            pairs = program.aliases.setdefault(callee.name, set())
            mine = program.aliases.get(self.name, set())
            found = [(a, b) for names in targets.values() for a in names for b in names if a != b]
            found += [(x, y) for a, b in mine for x in targets.get(a, ()) for y in targets.get(b, ())]
            for pair in found:
                if pair not in pairs:
                    pairs.add(pair)
                    program.changed = True
            return
        parameters = None
        if head.kind == "name" and head.value in types.functions and head.value not in program.functions:
            parameters = types.functions[head.value][1]
        elif not (head.kind == "name"):
            self.use(head, ALL, drop)
        elif head.value in self.scope:
            self.var(head.value, ALL)
        for position, argument in enumerate(arguments):
            kind = parameters[position][1] if parameters and position < len(parameters) else None
            self.use(argument, width_of(kind), drop)

    def walk(self, drops=None):
        """One pass over the body; with 'drops' ({line: set}), what may go."""
        program = self.program
        for number, statement in self.function.statements.items():
            drop = None if drops is None else set()
            for root, need in statement.roots:
                if number in self.returns:
                    wanted = program.get("ret", self.name)
                else:
                    wanted = 0 if need == "effect" else ALL
                self.use(root, wanted, drop)
            if drop:
                drops[number] = drop
        for word in self.unread:
            if word in self.scope:
                self.var(word, ALL)
                if word in self.outs:
                    self.deref(word, ALL)
                    program.need(("out", self.name, word), ALL)
        for first, second in program.aliases.get(self.name, ()):
            for what in ("*", "out"):
                program.need((what, self.name, first), program.get(what, self.name, second))


def rewrite(out_dir, include_dirs, keep=()):
    """Rewrites the .c files under 'out_dir'; 'keep' are the files (their ends) left as they are (they are read)."""
    types = c_widths.Types()
    out_dir = Path(out_dir)
    headers = [path for directory in include_dirs for path in sorted(Path(directory).rglob("*.h"))]
    headers += sorted(out_dir.glob("*.h"))
    for path in headers * 2:    # (prototypes that name a typedef or a struct read later)
        types.read_file(path.read_text(encoding="utf-8", errors="replace"))
    sources = [path for path in sorted(out_dir.rglob("*.c")) if "sound" not in path.parts]
    texts = {path: path.read_bytes().decode("ascii") for path in sources}
    program = Program(types)
    for path, text in texts.items():
        lines = text.replace("\r\n", "\n").split("\n")
        for name, head, first, end in c_widths.functions_of(lines):
            if name in types.functions:
                program.functions[name] = Body(program, path, name, lines[head], first, lines[first:end])
    # named other than in a call or their own head: read and written whole
    named = set()
    others = list(texts.values()) + [path.read_text(encoding="ascii") for path in out_dir.glob("*.h")]
    others += [path.read_text(encoding="utf-8", errors="replace") for path in out_dir.rglob("*.c")
               if "sound" in path.parts]
    for directory in include_dirs:
        others += [path.read_text(encoding="utf-8", errors="replace") for path in Path(directory).parent.rglob("*.c")]
    for text in others:
        named.update(re.findall(r"\b([A-Za-z_]\w*)\b(?!\s*\()", re.sub(r"/\*.*?\*/|//[^\n]*", " ", text, flags=re.S)))
    sound = "\n".join(others[len(texts):])
    named.update(re.findall(r"\b([a-z]\w*)\s*\(", "\n".join(
        line for line in sound.split("\n") if line[:1] in (" ", "\t"))))    # (calls from the runtime and the sound)
    # calls this pass does not walk: in bodies it did not take (no prototype) and on lines it does not parse
    for path, text in texts.items():
        lines = text.replace("\r\n", "\n").split("\n")
        for body in program.functions.values():
            if body.path == path:
                lines[body.first:body.first + len(body.lines)] = [""] * len(body.lines)
        named.update(re.findall(r"\b([a-z]\w*)\s*\(", "\n".join(
            line for line in lines if line[:1] in (" ", "\t") and not line.lstrip().startswith(("/*", "//")))))
    for body in program.functions.values():
        named.update(word for word in body.unread if word in program.functions)
    escaped = [body for name, body in program.functions.items() if name in named]
    for body in escaped:
        program.need(("ret", body.name), ALL)
        for name, kind in body.parameters:
            if kind and kind[0] == "p":
                program.need(("out", body.name, name), ALL)
            else:
                program.need(("v", body.name, name), width_of(kind))
    rounds = 0
    program.changed = True
    while program.changed:
        program.changed = False
        rounds += 1
        for body in program.functions.values():
            body.walk()
    counts = {"rounds": rounds, "kept parts, masks and bases gone": 0, "lines": 0}
    edits = {}    # path -> {line number: new line}
    for body in program.functions.values():
        if any(body.path.relative_to(out_dir).as_posix().endswith(end) for end in keep):
            continue
        drops = {}
        body.walk(drops)
        for number, drop in drops.items():
            before = body.function.lines[number]
            body.function.rewrite_line(number, drop)
            if body.function.lines[number] != before:
                edits.setdefault(body.path, {})[body.first + number] = body.function.lines[number]
                counts["kept parts, masks and bases gone"] += len(drop)
                counts["lines"] += 1
    for path, changes in edits.items():
        newline = "\r\n" if "\r\n" in texts[path] else "\n"
        lines = texts[path].split(newline)
        for number, line in changes.items():
            lines[number] = line
        path.write_bytes(newline.join(lines).encode("ascii"))
    return counts


if __name__ == "__main__":    # (py c_demand.py DIR INCLUDE_DIR...: a copy rewritten in place)
    import sys
    print(rewrite(sys.argv[1], sys.argv[2:], ("system/coins.c", "board_memory_tests.c")))
