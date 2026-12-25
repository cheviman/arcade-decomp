"""
Name:        c_widths.py
Description: over the written C: variables take the signedness and width their reads want, and casts, masks and
             kept upper parts that change no value go (memory.C_WIDTHS; off by default)
Version:     0.1.0
Created:     22-12-2026
Modified:    22-12-2026
Author:      Sebastian Toyos

Every expression of a function is parsed and typed (32-bit int, ILP32). A change is a set of casts (or "& K",
"(x & K) |") taken out and maybe one variable declared with another integer type. It is kept only if, evaluated
old and new side by side, every consumer still gets what it needs:

    each node has a relation "new value = old value mod 2^n" (n = EXACT: the same mathematical value);
    a store, argument or return of n bits needs relation n; a condition, index, comparison, division, right
    shift or anything of unknown type needs the same values; a signed +, -, *, << that the change touches must
    stay inside int by the ranges of its operands.

So +, -, *, &, |, ^, ~ and << keep a congruence, and nothing else is assumed. A variable's own relation is the
weakest of what its writes give (a fixed point), and its reads are checked with it. What is not understood (a
line that does not parse, a type not known, an address taken) is left as it is.
"""
import re
import sys
from pathlib import Path

EXACT = 64

TOKEN = re.compile(r"""\s*(?:(?P<num>0[xX][0-9A-Fa-f]+[uUlL]*|\d+\.\d*f?|\d+[uUlL]*)|(?P<id>[A-Za-z_]\w*)
    |(?P<str>"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])*')
    |(?P<op><<=|>>=|\.\.\.|->|\+\+|--|<<|>>|<=|>=|==|!=|&&|\|\||[-+*/%&|^]=|[-+*/%&|^~!<>=?:;,.(){}\[\]\#]))""",
                   re.X)

INTS = {"int8_t": (8, True), "uint8_t": (8, False), "int16_t": (16, True), "uint16_t": (16, False),
        "int32_t": (32, True), "uint32_t": (32, False), "int64_t": (64, True), "uint64_t": (64, False),
        "char": (8, True), "short": (16, True), "int": (32, True), "unsigned": (32, False), "size_t": (32, False),
        "long": (32, True), "bool": (1, False), "_Bool": (1, False), "uintptr_t": (32, False)}
QUALIFIERS = {"const", "static", "volatile", "extern", "inline", "register", "GAME_NORETURN", "__inline", "signed"}


def tokens_of(text):
    found, position = [], 0
    text = text.rstrip()
    while position < len(text):
        match = TOKEN.match(text, position)
        if not match:
            raise SyntaxError(text[position:position + 20])
        kind = match.lastgroup
        found.append((kind, match.group(kind), match.start(kind), match.end(kind)))
        position = match.end()
    return found


def integer(bits, signed):
    return ("i", bits, signed)


U32, S32 = integer(32, False), integer(32, True)


def limits(kind):
    bits, signed = kind[1], kind[2]
    return (-(1 << (bits - 1)), (1 << (bits - 1)) - 1) if signed else (0, (1 << bits) - 1)


def promoted(kind):
    return S32 if kind[1] < 32 else kind


def common(left, right):
    left, right = promoted(left), promoted(right)
    if left == right:
        return left
    if left[1] == right[1]:
        return left if not left[2] else right
    return left if left[1] > right[1] else right


def convert(kind, value):
    """The range 'value' has once converted to 'kind'."""
    low, high = limits(kind)
    if low <= value[0] and value[1] <= high:
        return value
    return low, high


class Node:
    __slots__ = ("kind", "value", "args", "start", "end")

    def __init__(self, kind, value=None, args=(), start=0, end=0):
        self.kind, self.value, self.args, self.start, self.end = kind, value, list(args), start, end

    def walk(self):
        yield self
        for arg in self.args:
            yield from arg.walk()


# ---- declarations ----

class Types:
    """Struct members, variables, prototypes and macros of the C's headers."""

    def __init__(self):
        self.structs = {}    # name -> {member: type}
        self.typedefs = {}
        self.variables = {}
        self.functions = {}    # name -> (result, [params])
        self.macros = {}    # name -> ("const", node) or ("type", type) or ("call", type)
        self.anonymous = 0

    def is_type_word(self, word):
        return word in INTS or word in self.typedefs or word in ("struct", "union", "enum", "void", "float", "double") \
            or word in QUALIFIERS

    def read_type(self, tokens, at):
        """(type, next position) of the specifiers at 'at'; None where there are none."""
        kind, unsigned, signed = None, False, False
        while at < len(tokens):
            word = tokens[at][1]
            if word in QUALIFIERS:
                signed = signed or word == "signed"
                at += 1
            elif word in ("struct", "union"):
                at += 1
                name = None
                if tokens[at][0] == "id":
                    name = tokens[at][1]
                    at += 1
                if at < len(tokens) and tokens[at][1] == "{":
                    if name is None:
                        self.anonymous += 1
                        name = f"__{self.anonymous}"
                    members, at = self.read_members(tokens, at + 1)
                    self.structs[name] = members
                kind = ("s", name)
            elif word == "enum":
                at += 1
                if tokens[at][0] == "id":
                    at += 1
                if at < len(tokens) and tokens[at][1] == "{":
                    while tokens[at][1] != "}":
                        if tokens[at][0] == "id" and tokens[at - 1][1] in ("{", ","):
                            self.variables[tokens[at][1]] = S32
                        at += 1
                    at += 1
                kind = S32
            elif word == "unsigned":
                unsigned = True
                at += 1
            elif word in ("void", "float", "double") and kind is None:
                kind = ("v",) if word == "void" else ("f",)
                at += 1
            elif word in self.typedefs and kind is None and not unsigned:
                kind = self.typedefs[word]
                at += 1
            elif word in INTS and (kind is None or kind[0] == "i"):
                if not (word == "int" and kind is not None):
                    kind = integer(*INTS[word])
                at += 1
            else:
                break
        if unsigned:
            kind = integer(kind[1] if kind else 32, False)
        elif signed:
            kind = integer(kind[1] if kind else 32, True)
        return (kind, at)

    def read_declarator(self, tokens, at, base):
        """(name, type, next position): stars, a name or (*name)(...), arrays and a parameter list."""
        kind = base
        while tokens[at][1] in ("*", "const", "volatile", "restrict"):
            if tokens[at][1] == "*":
                kind = ("p", kind)
            at += 1
        name, pointer_to_function = None, False
        if tokens[at][1] == "(" and tokens[at + 1][1] == "*":
            pointer_to_function = True
            at += 2
            while tokens[at][1] in ("*", "const"):
                at += 1
        if at < len(tokens) and tokens[at][0] == "id":
            name = tokens[at][1]
            at += 1
        arrays = 0
        while at < len(tokens) and tokens[at][1] == "[":
            depth = 0
            while True:
                depth += {"[": 1, "]": -1}.get(tokens[at][1], 0)
                at += 1
                if not depth:
                    break
            arrays += 1
        if pointer_to_function:
            while tokens[at][1] != ")":
                at += 1
            at += 1
        parameters = None
        if at < len(tokens) and tokens[at][1] == "(":
            parameters, at = self.read_parameters(tokens, at + 1)
        for _ in range(arrays):
            kind = ("a", kind)
        if pointer_to_function:
            kind = ("p", ("fn", kind, parameters))
            for _ in range(arrays):
                kind = ("a", kind[1] if kind[0] == "a" else kind)
        elif parameters is not None:
            kind = ("fn", kind, parameters)
        return name, kind, at

    def read_parameters(self, tokens, at):
        found = []
        while tokens[at][1] != ")":
            if tokens[at][1] in (",", "..."):
                at += 1
                continue
            base, at = self.read_type(tokens, at)
            name, kind, at = self.read_declarator(tokens, at, base)
            if kind != ("v",):
                found.append((name, kind))
        return found, at + 1

    def read_members(self, tokens, at):
        members = {}
        while tokens[at][1] != "}":
            base, after = self.read_type(tokens, at)
            if base is None:
                raise SyntaxError(f"member at {tokens[at][1]}")
            at = after
            if tokens[at][1] == ";":
                if base[0] == "s":    # (an anonymous member: its own are this one's)
                    members.update(self.structs.get(base[1], {}))
                at += 1
                continue
            while True:
                name, kind, at = self.read_declarator(tokens, at, base)
                if tokens[at][1] == ":":
                    at += 2
                    kind = None
                members[name] = kind
                while tokens[at][1] not in (",", ";"):
                    at += 1    # (attributes)
                if tokens[at][1] == ",":
                    at += 1
                    continue
                at += 1
                break
        return members, at + 1

    def read_file(self, text):
        text = re.sub(r"/\*.*?\*/|//[^\n]*", " ", text, flags=re.S)
        defines, kept = [], []
        lines = iter(text.split("\n"))
        for line in lines:
            if line.lstrip().startswith("#"):
                while line.endswith("\\"):
                    line = line[:-1] + " " + next(lines, "")
                defines.append(line)
            else:
                kept.append(line)
        for line in defines:
            self.read_define(line)
        self.read_top(tokens_of("\n".join(kept)))

    def read_define(self, line):
        match = re.match(r"\s*#\s*define\s+(\w+)(\([^)]*\))?\s+(.*)$", line)
        if not match:
            return
        name, parameters, body = match.groups()
        body = body.strip()
        cast = re.match(r"^\(\s*\(\s*((?:const\s+|volatile\s+)*(?:struct\s+)?\w+)\s*(\**)\s*\)", body)
        deref = re.match(r"^\(\s*\*\s*\(\s*((?:const\s+|volatile\s+)*(?:struct\s+)?\w+)\s*(\**)\s*\)", body)
        found = cast or deref
        if found:
            try:
                base, _ = self.read_type(tokens_of(found.group(1)), 0)
            except SyntaxError:
                return
            if base is None:
                return
            for _ in found.group(2)[1 if deref else 0:]:
                base = ("p", base)
            self.macros[name] = ("call" if parameters else "type", base)
        elif parameters is None:
            if re.fullmatch(r"\(?-?(0[xX][0-9A-Fa-f]+|\d+)[uU]?\)?", body):
                plain = body.strip("()")
                value = int(plain.rstrip("uU"), 0)
                kind = U32 if plain[-1] in "uU" or value > 0x7FFFFFFF else S32
                self.macros[name] = ("type", kind)
                self.macros[name] = ("const", (kind, value))

    def read_top(self, tokens):
        at = 0
        while at < len(tokens):
            if tokens[at][1] in (";", "}"):
                at += 1
                continue
            if tokens[at][1] == "typedef":
                base, at = self.read_type(tokens, at + 1)
                name, kind, at = self.read_declarator(tokens, at, base)
                while tokens[at][1] != ";":
                    if tokens[at][0] == "id" and name is None:
                        name = tokens[at][1]
                    at += 1
                self.typedefs[name] = kind
                continue
            try:
                base, after = self.read_type(tokens, at)
                if base is None:
                    raise SyntaxError(tokens[at][1])
                at = after
                while tokens[at][1] != ";":
                    name, kind, at = self.read_declarator(tokens, at, base)
                    if name and kind and kind[0] == "fn":
                        self.functions[name] = (kind[1], kind[2])
                    elif name:
                        self.variables[name] = kind
                    if tokens[at][1] == "=" or tokens[at][1] == "{":
                        depth = 0
                        while depth or tokens[at][1] not in (",", ";"):
                            depth += {"{": 1, "}": -1, "(": 1, ")": -1}.get(tokens[at][1], 0)
                            at += 1
                            if at == len(tokens) or (not depth and tokens[at - 1][1] == "}"
                                                     and kind and kind[0] == "fn"):
                                break
                        if kind and kind[0] == "fn":
                            break
                    if at >= len(tokens):
                        break
                    if tokens[at][1] == ",":
                        at += 1
                    elif tokens[at][1] != ";":
                        break
            except (SyntaxError, IndexError):
                at += 1


# ---- expressions ----

BINARY = {"||": 1, "&&": 2, "|": 3, "^": 4, "&": 5, "==": 6, "!=": 6, "<": 7, ">": 7, "<=": 7, ">=": 7,
          "<<": 8, ">>": 8, "+": 9, "-": 9, "*": 10, "/": 10, "%": 10}
ASSIGNS = {"=", "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "<<=", ">>="}


class Parser:
    def __init__(self, types, tokens):
        self.types, self.tokens, self.at = types, tokens, 0

    def peek(self, ahead=0):
        return self.tokens[self.at + ahead][1] if self.at + ahead < len(self.tokens) else None

    def take(self, word=None):
        token = self.tokens[self.at]
        if word is not None and token[1] != word:
            raise SyntaxError(f"{token[1]} where {word} was due")
        self.at += 1
        return token

    def expression(self):
        left = self.conditional()
        if self.peek() in ASSIGNS:
            operator = self.take()[1]
            right = self.expression()
            return Node("assign", operator, (left, right), left.start, right.end)
        return left

    def conditional(self):
        test = self.binary(1)
        if self.peek() != "?":
            return test
        self.take()
        first = self.expression()
        self.take(":")
        second = self.conditional()
        return Node("select", None, (test, first, second), test.start, second.end)

    def binary(self, level):
        left = self.unary()
        while self.peek() in BINARY and BINARY[self.peek()] >= level:
            operator = self.take()[1]
            right = self.binary(BINARY[operator] + 1)
            left = Node("binary", operator, (left, right), left.start, right.end)
        return left

    def unary(self):
        kind, word, start, _end = self.tokens[self.at]
        if word in ("-", "~", "!", "*", "&", "++", "--", "+"):
            self.take()
            inner = self.unary()
            return Node("unary", word, (inner,), start, inner.end)
        if word == "sizeof":
            self.take()
            self.take("(")
            depth = 1
            while depth:
                token = self.take()
                depth += {"(": 1, ")": -1}.get(token[1], 0)
            return Node("const", (U32, None), (), start, token[3])
        if word == "(" and self.at + 1 < len(self.tokens) and self.types.is_type_word(self.peek(1)):
            self.take()
            base, self.at = self.types.read_type(self.tokens, self.at)
            while self.peek() in ("*", "const"):
                if self.take()[1] == "*":
                    base = ("p", base)
            self.take(")")
            if self.peek() == "{":
                raise SyntaxError("compound literal")
            inner = self.unary()
            return Node("cast", base, (inner,), start, inner.end)
        return self.postfix()

    def postfix(self):
        kind, word, start, end = self.take()
        if kind == "num":
            if "." in word:
                node = Node("const", (("f",), None), (), start, end)
            else:
                value = int(word.rstrip("uUlL"), 0)
                unsigned = "u" in word.lower() or value > 0x7FFFFFFF
                wide = "ll" in word.lower() or value > 0xFFFFFFFF
                node = Node("const", (integer(64 if wide else 32, not unsigned), value), (), start, end)
        elif kind == "str":
            node = Node("const", (("p", integer(8, True)), None), (), start, end)
        elif kind == "id":
            node = Node("name", word, (), start, end)
        elif word == "(":
            inner = self.expression()
            node = Node("paren", None, (inner,), start, self.take(")")[3])
        else:
            raise SyntaxError(word)
        while True:
            word = self.peek()
            if word == "[":
                self.take()
                index = self.expression()
                node = Node("index", None, (node, index), start, self.take("]")[3])
            elif word in ("->", "."):
                self.take()
                member = self.take()
                node = Node("member", (word, member[1]), (node,), start, member[3])
            elif word == "(":
                self.take()
                arguments = []
                while self.peek() != ")":
                    if self.types.is_type_word(self.peek()) :
                        raise SyntaxError("a type as an argument")
                    arguments.append(self.expression())
                    if self.peek() == ",":
                        self.take()
                node = Node("call", None, [node] + arguments, start, self.take(")")[3])
            elif word in ("++", "--"):
                node = Node("post", word, (node,), start, self.take()[3])
            else:
                return node


# ---- the statements of a function ----

class Statement:
    """One line: its expressions, each with what it needs ("exact", "effect" or a number of bits)."""

    def __init__(self, line, roots):
        self.line, self.roots = line, roots


def parse_line(types, line, result):
    """(roots, declarations) of a line of a function's body; roots are (node, need)."""
    tokens = tokens_of(line)
    parser = Parser(types, tokens)
    roots, declarations = [], []
    if not tokens:
        return roots, declarations
    word = tokens[0][1]
    if word == "}" and len(tokens) > 1 and tokens[1][1] == "while":
        parser.at = 1
        word = "while"
    if word == "else" and len(tokens) > 1:
        parser.at = 1
        word = tokens[1][1]
    if word in ("{", "}", "break", "continue", "goto", "default", "else", "do") or (len(tokens) == 2
                                                                                 and tokens[1][1] == ":"):
        return roots, declarations
    if word == "case":
        return roots, declarations
    if word in ("if", "while", "switch"):
        parser.take()
        parser.take("(")
        roots.append((parser.expression(), "exact"))
        parser.take(")")
        if tokens[0][1] == "}" and parser.peek() == ";":    # (a do's "} while (...);")
            parser.take()
    elif word == "for":
        parser.take()
        parser.take("(")
        for need in ("effect", "exact", "effect"):
            while parser.peek() not in (";", ")"):
                roots.append((parser.expression(), need))
                if parser.peek() == ",":
                    parser.take()
            parser.take()
    elif word == "return":
        parser.take()
        if parser.peek() != ";":
            node = parser.expression()
            roots.append((node, result[1] if result and result[0] == "i" and result[1] > 1 else "exact"))
        parser.take(";")
    elif types.is_type_word(word):
        base, parser.at = types.read_type(tokens, parser.at)
        while True:
            kind = base
            while parser.peek() in ("*", "const"):
                if parser.take()[1] == "*":
                    kind = ("p", kind)
            name = parser.take()
            arrays = 0
            while parser.peek() == "[":
                parser.take()
                while parser.peek() != "]":
                    parser.take()
                parser.take()
                kind, arrays = ("a", kind), arrays + 1
            declarations.append((name[1], kind, name[2]))
            if parser.peek() == "=":
                parser.take()
                value = parser.expression()
                target = Node("name", name[1], (), name[2], name[3])
                roots.append((Node("assign", "=", (target, value), name[2], value.end), "effect"))
            if parser.take()[1] == ";":
                break
    else:
        roots.append((parser.expression(), "effect"))
        parser.take(";")
    if parser.at != len(tokens):
        raise SyntaxError("more after the statement")
    return roots, declarations


class Info:
    __slots__ = ("old", "new", "old_range", "new_range", "relation", "touched")

    def __init__(self, old, new, old_range, new_range, relation, touched):
        self.old, self.new, self.old_range, self.new_range = old, new, old_range, new_range
        self.relation, self.touched = relation, touched

    def settle(self):
        """A congruence whose two ranges fit one window of its size is equality."""
        bits = self.relation
        if 0 < bits < EXACT and self.old_range and self.new_range:
            low = min(self.old_range[0], self.new_range[0])
            high = max(self.old_range[1], self.new_range[1])
            if (low >= 0 and high < 1 << bits) or (low >= -(1 << (bits - 1)) and high < 1 << (bits - 1)):
                self.relation = EXACT
        return self


def same(kind):
    value = limits(kind) if kind and kind[0] == "i" else None
    return Info(kind, kind, value, value, EXACT, False)


class Invalid(Exception):
    pass


def bare(node):
    """'node' without its parentheses."""
    while node.kind == "paren":
        node = node.args[0]
    return node


class Evaluation:
    """Old and new side by side. 'dropped': ids of nodes taken out; 'retyped': (name, type, relation)."""

    def __init__(self, types, scope, dropped, retyped=None):
        self.types, self.scope, self.dropped, self.retyped = types, scope, dropped, retyped
        self.written = []    # relations the retyped variable's writes give

    def need(self, info, need):
        if need == "effect":
            return
        if need == "exact" or info.old is None or info.old[0] != "i" or info.new[0] != "i":
            if info.relation != EXACT:
                raise Invalid
        elif info.relation < need:
            raise Invalid

    def name(self, word):
        if self.retyped and word == self.retyped[0]:
            old, new = self.scope[word], self.retyped[1]
            return Info(old, new, limits(old), limits(new), self.retyped[2], True)
        if word in self.scope:
            return same(self.scope[word])
        if word in self.types.variables:
            return same(self.types.variables[word])
        macro = self.types.macros.get(word)
        if macro and macro[0] == "const":
            kind, value = macro[1]
            return Info(kind, kind, (value, value), (value, value), EXACT, False)
        if macro and macro[0] == "type":
            return same(macro[1])
        return same(None)

    def visit(self, node):
        kind = node.kind
        if kind == "const":
            type_, value = node.value
            if value is None:
                return same(type_)
            return Info(type_, type_, (value, value), (value, value), EXACT, False)
        if kind == "name":
            return self.name(node.value)
        if kind == "paren":
            return self.visit(node.args[0])
        if kind == "cast":
            return self.cast(node)
        if kind == "binary":
            return self.binary(node)
        if kind == "unary":
            return self.unary(node)
        if kind == "post":
            return self.step(node.args[0], node.value[0], None)
        if kind == "assign":
            return self.assign(node)
        if kind == "select":
            self.need(self.visit(node.args[0]), "exact")
            first, second = self.visit(node.args[1]), self.visit(node.args[2])
            if not (first.old and second.old and first.old[0] == "i" and second.old[0] == "i"):
                self.need(first, "exact")
                self.need(second, "exact")
                return same(first.old if first.old == second.old else None)
            old, new = common(first.old, second.old), common(first.new, second.new)
            old_range = tuple(f(convert(old, first.old_range), convert(old, second.old_range))[i]
                              for i, f in ((0, min), (1, max)))
            new_range = tuple(f(convert(new, first.new_range), convert(new, second.new_range))[i]
                              for i, f in ((0, min), (1, max)))
            relation = min(first.relation, second.relation)
            if relation == EXACT and old != new and not (min(first.old_range[0], second.old_range[0]) >= 0):
                relation = 32
            return Info(old, new, old_range, new_range, relation, first.touched or second.touched).settle()
        if kind == "index":
            base = self.visit(node.args[0])
            self.need(base, "exact")
            self.need(self.visit(node.args[1]), "exact")
            return same(base.old[1] if base.old and base.old[0] in ("a", "p") else None)
        if kind == "member":
            arrow, member = node.value
            base = self.visit(node.args[0])
            self.need(base, "exact")
            found = base.old
            if arrow == "->":
                found = found[1] if found and found[0] in ("p", "a") else None
            if found and found[0] == "s":
                return same(self.types.structs.get(found[1], {}).get(member))
            return same(None)
        if kind == "call":
            return self.call(node)
        raise Invalid

    def cast(self, node):
        inner = self.visit(node.args[0])
        target = node.value
        dropped = id(node) in self.dropped
        if target[0] != "i" or inner.old is None or inner.old[0] != "i":
            if dropped:
                raise Invalid
            self.need(inner, "exact")
            return Info(target, target, limits(target) if target[0] == "i" else None,
                        limits(target) if target[0] == "i" else None, EXACT, inner.touched)
        width = target[1]
        old_range = convert(target, inner.old_range)
        if target == integer(1, False):
            self.need(inner, "exact")
        if dropped:
            relation = inner.relation
            if old_range != inner.old_range:    # (the cast changed some values: only its low bits are the same)
                relation = min(relation, width)
            return Info(target, inner.new, old_range, inner.new_range, relation, True).settle()
        relation = EXACT if inner.relation >= width else inner.relation
        return Info(target, target, old_range, convert(target, inner.new_range), relation, inner.touched).settle()

    def signed_result(self, result, exact_low, exact_high, touched):
        """The range of a signed operation; a changed one must stay inside int."""
        low, high = limits(result)
        if touched and (exact_low < low or exact_high > high):
            raise Invalid
        return max(low, exact_low), min(high, exact_high)

    def arithmetic(self, operator, result, left, right, touched):
        """Range of 'left operator right' computed in 'result' (the operands already converted)."""
        low, high = limits(result)
        if operator in "+-*":
            if operator == "+":
                found = (left[0] + right[0], left[1] + right[1])
            elif operator == "-":
                found = (left[0] - right[1], left[1] - right[0])
            else:
                products = [a * b for a in left for b in right]
                found = (min(products), max(products))
            if result[2]:
                return self.signed_result(result, found[0], found[1], touched)
            return found if found[0] >= 0 and found[1] <= high else (low, high)
        if operator == "&":
            tops = [value[1] for value in (left, right) if value[0] >= 0]
            return (0, min(tops)) if tops else (low, high)
        if left[0] >= 0 and right[0] >= 0:
            return 0, min(high, (1 << max(left[1].bit_length(), right[1].bit_length())) - 1)
        return low, high

    def binary(self, node):
        operator = node.value
        left_node, right_node = node.args
        if operator == "|" and id(node) in self.dropped:
            return self.drop_kept(node)
        if operator == "&" and id(node) in self.dropped:
            return self.drop_mask(node)
        left, right = self.visit(left_node), self.visit(right_node)
        touched = left.touched or right.touched
        if operator in ("&&", "||"):
            self.need(left, "exact")
            self.need(right, "exact")
            return Info(S32, S32, (0, 1), (0, 1), EXACT, touched)
        integers = all(info.old and info.old[0] == "i" and info.new[0] == "i" for info in (left, right))
        if not integers:
            self.need(left, "exact")
            self.need(right, "exact")
            if operator in ("==", "!=", "<", ">", "<=", ">="):
                return Info(S32, S32, (0, 1), (0, 1), EXACT, touched)
            pointers = [info for info in (left, right) if info.old and info.old[0] in ("p", "a")]
            if operator == "-" and len(pointers) == 2:
                return same(S32)
            if operator in "+-" and pointers:
                return same(("p", pointers[0].old[1]))
            return same(None)
        if operator in ("<<", ">>"):
            self.need(right, "exact")
            old, new = promoted(left.old), promoted(left.new)
            old_in, new_in = convert(old, left.old_range), convert(new, left.new_range)
            count = right.old_range if right.old_range[0] == right.old_range[1] else (0, 31)
            count = (max(0, min(count[0], 31)), max(0, min(count[1], 31)))
            if operator == ">>":
                if touched:
                    self.need(left, "exact")
                    if old != new and left.old_range[0] < 0 or old != new and left.new_range[0] < 0:
                        raise Invalid
                return Info(old, new, (old_in[0] >> (count[1] if old_in[0] >= 0 else count[0]), old_in[1] >> count[0]),
                            (new_in[0] >> (count[1] if new_in[0] >= 0 else count[0]), new_in[1] >> count[0]),
                            left.relation, touched)
            ranges = []
            for kind, value in ((old, old_in), (new, new_in)):
                found = (value[0] << count[0], value[1] << count[1])
                if kind[2]:
                    if kind == new and touched and (value[0] < 0 or found[1] > limits(kind)[1]):
                        raise Invalid
                    ranges.append((max(limits(kind)[0], found[0]), min(limits(kind)[1], found[1])))
                else:
                    ranges.append(found if 0 <= found[0] and found[1] <= limits(kind)[1] else limits(kind))
            relation = left.relation if left.relation == EXACT and old == new else min(left.relation, old[1])
            return Info(old, new, ranges[0], ranges[1], relation, touched).settle()
        old, new = common(left.old, right.old), common(left.new, right.new)
        old_ranges = convert(old, left.old_range), convert(old, right.old_range)
        new_ranges = convert(new, left.new_range), convert(new, right.new_range)
        if operator in ("<", ">", "<=", ">=") and touched:
            # (a signed against an unsigned 32-bit value where there was none: the compilers report it)
            mixed = [any(a[2] and not b[2] and b[1] == 32 and r[0] != r[1] and q[0] != q[1]
                         for a, b, q, r in ((x, y, p, m), (y, x, m, p)))
                     for x, y, p, m in ((left.old, right.old, left.old_range, right.old_range),
                                        (left.new, right.new, left.new_range, right.new_range))]
            if mixed[1] and not mixed[0]:
                raise Invalid
        if operator in ("<", ">", "<=", ">=") and self.retyped:
            # (two variables of one type that are compared keep one type)
            names = [bare(side) for side in (left_node, right_node)]
            if all(side.kind == "name" for side in names) and names[0].value != names[1].value:
                for mine, other in (names, names[::-1]):
                    if mine.value == self.retyped[0] and self.scope.get(other.value) == self.scope[mine.value] \
                            and self.retyped[1] != self.scope[mine.value]:
                        raise Invalid
        if operator in ("==", "!=", "<", ">", "<=", ">=", "/", "%"):
            if touched and operator in ("==", "!=") and left.relation == EXACT and right.relation == EXACT:
                # (two values less than 2^32 apart are equal converted to 32 bits exactly when they are equal)
                apart = max(abs(a[i] - b[1 - i]) for a, b in ((left.old_range, right.old_range),
                                                             (left.new_range, right.new_range)) for i in (0, 1))
                if apart < 1 << 32 and min(old[1], new[1]) >= 32:
                    return Info(S32, S32, (0, 1), (0, 1), EXACT, touched)
            if touched:
                # (both operands, converted as C converts them, must be what they were)
                for info, was, now in ((left, old_ranges[0], new_ranges[0]), (right, old_ranges[1], new_ranges[1])):
                    self.need(info, "exact")
                    if old != new:
                        negative = info.old_range[0] < 0 or info.new_range[0] < 0
                        if negative:
                            raise Invalid
            if operator in ("/", "%"):
                return Info(old, new, limits(old), limits(new), EXACT if old == new or
                            min(old_ranges[0][0], old_ranges[1][0]) >= 0 else 32, touched).settle()
            return Info(S32, S32, (0, 1), (0, 1), EXACT, touched)
        old_range = self.arithmetic(operator, old, *old_ranges, False)
        new_range = self.arithmetic(operator, new, *new_ranges, touched)
        relation = min(left.relation, right.relation)
        if relation == EXACT and old != new:
            relation = 32
        elif relation < EXACT:
            relation = min(relation, 32)
        return Info(old, new, old_range, new_range, relation, touched).settle()

    def drop_kept(self, node):
        """(a & K) | b as b: the same in the bits below K's lowest one."""
        kept, rest = node.args
        while kept.kind == "paren":
            kept = kept.args[0]
        mask = kept.args[1].value[1]
        self.visit(kept.args[0])
        inner = self.visit(rest)
        if not inner.old or inner.old[0] != "i":
            raise Invalid
        low = (mask & -mask).bit_length() - 1
        return Info(U32, inner.new, (0, 0xFFFFFFFF), inner.new_range, min(inner.relation, low), True).settle()

    def drop_mask(self, node):
        """a & K as a: the same in the bits below K's first zero."""
        inner, mask = self.visit(node.args[0]), node.args[1].value[1]
        if not inner.old or inner.old[0] != "i":
            raise Invalid
        low = (~mask & (mask + 1)).bit_length() - 1
        old = common(inner.old, node.args[1].value[0])
        old_range = self.arithmetic("&", old, convert(old, inner.old_range), (mask, mask), False)
        return Info(old, inner.new, old_range, inner.new_range, min(inner.relation, low), True).settle()

    def unary(self, node):
        operator = node.value
        if operator in ("++", "--"):
            return self.step(node.args[0], operator[0], None)
        inner = self.visit(node.args[0])
        if operator == "&":
            self.need(inner, "exact")
            return same(("p", inner.old))
        if operator == "*":
            self.need(inner, "exact")
            return same(inner.old[1] if inner.old and inner.old[0] in ("p", "a") else None)
        if operator == "!":
            self.need(inner, "exact")
            return Info(S32, S32, (0, 1), (0, 1), EXACT, inner.touched)
        if not inner.old or inner.old[0] != "i":
            self.need(inner, "exact")
            return same(inner.old)
        old, new = promoted(inner.old), promoted(inner.new)
        ranges = []
        for kind, value, changed in ((old, inner.old_range, False), (new, inner.new_range, inner.touched)):
            value = convert(kind, value)
            if operator == "+":
                ranges.append(value)
                continue
            flipped = (-value[1], -value[0]) if operator == "-" else (~value[1], ~value[0])
            if kind[2]:
                ranges.append(self.signed_result(kind, *flipped, changed))
            elif operator == "~":
                ranges.append((limits(kind)[1] - value[1], limits(kind)[1] - value[0]))
            else:
                ranges.append((0, 0) if value == (0, 0) else limits(kind))
        relation = inner.relation if inner.relation == EXACT and old == new else min(inner.relation, 32)
        return Info(old, new, ranges[0], ranges[1], relation, inner.touched).settle()

    def store(self, target_node, value):
        """'value' (an Info) put into the lvalue 'target_node'."""
        node = target_node
        while node.kind == "paren":
            node = node.args[0]
        if self.retyped and node.kind == "name" and node.value == self.retyped[0]:
            old, new = self.scope[node.value], self.retyped[1]
            if value.old is None or value.old[0] != "i":
                raise Invalid
            relation = min(value.relation, old[1], new[1])
            if value.relation == EXACT and convert(old, value.old_range) == value.old_range \
                    and convert(new, value.new_range) == value.new_range \
                    and convert(new, value.old_range) == value.old_range:
                relation = EXACT
            self.written.append(relation)
            return Info(old, new, limits(old), limits(new), self.retyped[2], True)
        target = self.visit(node)
        if target.old is None:
            self.need(value, "exact")
        elif target.old[0] == "i":
            self.need(value, "exact" if target.old[1] == 1 else target.old[1])
        else:
            self.need(value, "exact")
        return target

    def step(self, target, operator, value):
        """target += value, ++ and --."""
        if value is None:
            value = Node("const", (S32, 1))
        node = Node("binary", operator, (target, value))
        return self.store(target, self.binary(node))

    def narrows(self, node, width, retyped_target=False):
        """Whether 'node', stored in 'width' bits as it would be written, is a wider variable or field with no
        cast: the compilers report that as a possible loss of data, so the cast that says it stays."""
        gone = retyped_target
        while True:
            if node.kind == "paren":
                node = node.args[0]
            elif id(node) in self.dropped:
                gone = True
                node = node.args[1] if node.value == "|" else node.args[0]
            else:
                break
        gone = gone or bool(self.retyped) and node.kind == "name" and node.value == self.retyped[0]
        if not gone or not (node.kind in ("name", "member", "index") or (node.kind == "unary" and node.value == "*")):
            return False
        if node.kind == "name" and node.value not in self.scope and node.value not in self.types.variables:
            return False    # (a constant)
        found = self.visit(node).new
        return bool(found) and found[0] == "i" and (found[1], width) == (16, 8)    # (what /W3 reports)

    def assign(self, node):
        target, value = node.args
        if node.value == "=":
            to = target
            while to.kind == "paren":
                to = to.args[0]
            retyped = bool(self.retyped) and to.kind == "name" and to.value == self.retyped[0]
            kind = self.retyped[1] if retyped else self.visit(to).old
            if kind and kind[0] == "i" and kind[1] > 1 and self.narrows(value, kind[1], retyped):
                raise Invalid
            return self.store(target, self.visit(value))
        return self.step(target, node.value[:-1], value)

    def call(self, node):
        head, arguments = node.args[0], node.args[1:]
        result, parameters = None, None
        if head.kind == "name" and head.value not in self.scope:
            if head.value in self.types.functions:
                result, parameters = self.types.functions[head.value]
            elif head.value in self.types.macros and self.types.macros[head.value][0] == "call":
                result = self.types.macros[head.value][1]
        else:
            found = self.visit(head)
            self.need(found, "exact")
            found = found.old
            while found and found[0] in ("p", "a"):
                found = found[1]
            if found and found[0] == "fn":
                result, parameters = found[1], found[2]
        for position, argument in enumerate(arguments):
            info = self.visit(argument)
            kind = parameters[position][1] if parameters is not None and position < len(parameters) else None
            if kind and kind[0] == "i" and kind[1] > 1:
                if self.narrows(argument, kind[1]):
                    raise Invalid
                self.need(info, kind[1])
            else:
                self.need(info, "exact")
        return same(result)

    def root(self, node, need):
        if isinstance(need, int) and need > 1 and self.narrows(node, need):
            raise Invalid
        self.need(self.visit(node), need)


# ---- a function ----

class Function:
    def __init__(self, types, name, result, parameters, lines):
        self.types, self.name, self.result = types, name, result
        self.lines = lines    # the body's
        self.parameters = [name for name, _ in parameters]
        self.scope = {name: kind for name, kind in parameters}
        self.statements = {}    # line number -> Statement
        self.removed = self.count = 0
        self.declared = {}    # variable -> (line, column)
        self.fixed = set()    # variables whose type stays
        for number, line in enumerate(lines):
            try:
                roots, declarations = parse_line(types, line, result)
            except (SyntaxError, IndexError, TypeError, ValueError):
                self.fixed.update(re.findall(r"[A-Za-z_]\w*", line))
                continue
            for name, kind, column in declarations:
                if name in self.scope:
                    self.fixed.add(name)    # (declared twice: two scopes)
                self.scope[name] = kind
                self.declared[name] = (number, column)
            if roots:
                self.statements[number] = Statement(line, roots)
        for statement in self.statements.values():
            for root, _ in statement.roots:
                for node in root.walk():
                    if node.kind == "unary" and node.value == "&":
                        self.fixed.update(leaf.value for leaf in node.walk() if leaf.kind == "name")
        self.uses = {}
        for number, statement in self.statements.items():
            for root, _ in statement.roots:
                for node in root.walk():
                    if node.kind == "name":
                        self.uses.setdefault(node.value, set()).add(number)
        self.dropped = {number: set() for number in self.statements}

    def valid(self, number, dropped, retyped=None):
        evaluation = Evaluation(self.types, self.scope, dropped, retyped)
        try:
            for root, need in self.statements[number].roots:
                evaluation.root(root, need)
        except Invalid:
            return None
        except RecursionError:
            return None
        return evaluation

    def candidates(self, number):
        """The nodes of a line that may go, outer first."""
        found = []
        for root, _ in self.statements[number].roots:
            for node in root.walk():
                if node.kind == "cast" and node.value[0] == "i" and node.value[1] > 1:
                    found.append(node)
                elif node.kind == "binary" and node.value == "&" and node.args[1].kind == "const" \
                        and node.args[1].value[1] in (0xFF, 0xFFFF):
                    found.append(node)
                elif node.kind == "binary" and node.value == "|":
                    kept = node.args[0]
                    while kept.kind == "paren":
                        kept = kept.args[0]
                    if kept.kind == "binary" and kept.value == "&" and kept.args[1].kind == "const" \
                            and kept.args[1].value[1] in (0xFFFF0000, 0xFFFFFF00):
                        found.append(node)
        return found

    def best(self, number, retyped=None):
        """The largest set of nodes a line loses (greedy), or None where the line is not valid at all."""
        dropped = set()
        candidates = self.candidates(number)
        changed = True
        base = self.valid(number, dropped, retyped)
        while changed:
            changed = False
            for node in candidates:
                if id(node) not in dropped and self.valid(number, dropped | {id(node)}, retyped):
                    dropped.add(id(node))
                    changed = True
            if base is None and not changed:
                # (a retyped variable may need two nodes gone at once)
                for first in candidates:
                    for second in candidates:
                        if first is not second and self.valid(number, {id(first), id(second)}, retyped):
                            dropped = {id(first), id(second)}
                            base, changed = True, True
                            break
                    if changed:
                        break
        return dropped if self.valid(number, dropped, retyped) else None

    def casts_left(self, number, dropped):
        count = 0

        def visit(node):
            nonlocal count
            if id(node) in dropped:
                if node.kind == "cast":
                    visit(node.args[0])
                elif node.value == "|":
                    visit(node.args[1])
                    count -= 1
                else:
                    visit(node.args[0])
                return
            if node.kind == "cast" and node.value[0] == "i":
                count += 1
            for arg in node.args:
                visit(arg)
        for root, _ in self.statements[number].roots:
            visit(root)
        return count

    def try_type(self, name, kind):
        """(gain, {line: dropped}) with 'name' declared 'kind', or None."""
        lines = sorted(self.uses.get(name, ()))
        relation = EXACT
        while True:
            retyped = (name, kind, relation)
            found, written = {}, []
            for number in lines:
                dropped = self.best(number, retyped)
                if dropped is None:
                    return None
                found[number] = dropped
                written += self.valid(number, dropped, retyped).written
            weakest = min(written, default=EXACT)
            if name in self.parameters:
                weakest = min(weakest, kind[1], self.scope[name][1])
            if weakest >= relation:
                break
            relation = weakest
        gain = sum(self.casts_left(number, self.dropped[number]) - self.casts_left(number, found[number])
                   for number in lines)
        return gain, found

    def run(self, params_allowed):
        for number in self.statements:
            self.dropped[number] = self.best(number) or set()
        retyped = {}
        for name in list(self.scope):
            kind = self.scope[name]
            if not kind or kind[0] != "i" or kind[1] not in (8, 16, 32) or name in self.fixed \
                    or name not in self.uses or (name in self.parameters and not params_allowed) \
                    or (name not in self.parameters and name not in self.declared):
                continue
            best = None
            for bits, signed in ((kind[1], not kind[2]), (16, False), (16, True), (8, False), (8, True)):
                other = integer(bits, signed)
                if bits > kind[1] or other == kind or (name in self.parameters and bits != kind[1]):
                    continue
                found = self.try_type(name, other)
                if found and found[0] > 0 and (best is None or found[0] > best[0]):
                    best = (found[0], other, found[1])
            if best:
                _, other, found = best
                retyped[name] = (kind, other)
                # (the lines are rewritten for the new type before the next variable is tried)
                self.apply_type(name, other, found)
        return retyped

    def apply_type(self, name, kind, found):
        for number, dropped in found.items():
            self.removed += len(dropped)
            self.rewrite_line(number, dropped)
        self.scope[name] = kind
        for number in found:
            self.reparse(number)

    def reparse(self, number):
        roots, _ = parse_line(self.types, self.lines[number], self.result)
        self.statements[number] = Statement(self.lines[number], roots)
        self.dropped[number] = self.best(number) or set()

    def rewrite_line(self, number, dropped):
        if not dropped:
            return
        statement = self.statements[number]
        line = statement.line
        edits = []    # (start, end, text)

        def text_of(node, context):
            """'node' as written with its dropped descendants; 'context' is the precedence it stands in."""
            if id(node) in dropped:
                return text_of(survivor(node), context)
            if node.kind == "paren":
                inner = text_of(node.args[0], 0)
                under = strip(node.args[0])
                precedence = self.precedence(under)
                if context == 0 or precedence >= 12:
                    return inner
                return f"({inner})"
            if not node.args:
                return line[node.start:node.end]
            if not any(id(below) in dropped for below in node.walk()):
                return line[node.start:node.end]
            pieces, at = [], node.start
            for position, arg in enumerate(node.args):
                pieces.append(line[at:arg.start])
                pieces.append(text_of(arg, self.context_of(node, position)))
                at = arg.end
            pieces.append(line[at:node.end])
            return "".join(pieces)

        def survivor(node):
            """What is left of a dropped node: the value of "kept | value" and of LINKED(), else the operand."""
            if node.kind == "call":
                return node.args[2]
            return node.args[1] if node.value == "|" else node.args[0]

        def strip(node):
            while id(node) in dropped or node.kind == "paren":
                node = survivor(node) if id(node) in dropped else node.args[0]
            return node

        for root, _ in statement.roots:
            if not any(id(node) in dropped for node in root.walk()):
                continue
            text = text_of(root, 0)
            if root.kind == "assign" and root.value == "=":
                text = self.shorter(root.args[0], line, text)
            edits.append((root.start, root.end, text))
        for start, end, text in sorted(edits, reverse=True):
            line = line[:start] + text + line[end:]
        self.lines[number] = line

    def shorter(self, target, line, text):
        """x = x + y as x += y (also ++ and --)."""
        name = line[target.start:target.end]
        if not text.startswith(name + " = "):
            return text
        rest = text[len(name) + 3:]
        parser = Parser(self.types, tokens_of(rest))
        node = parser.expression()
        if node.kind == "binary" and node.value in ("+", "-", "&", "|", "^", "<<", ">>", "*") \
                and rest[node.args[0].start:node.args[0].end] == name:
            right = node.args[1]
            while right.kind == "paren":
                right = right.args[0]
            value = rest[right.start:right.end]
            if node.value in "+-" and value in ("1", "1u"):
                return name + node.value * 2
            return f"{name} {node.value}= {value}"
        return text

    @staticmethod
    def precedence(node):
        if node.kind == "binary":
            return BINARY[node.value]
        if node.kind in ("assign", "select"):
            return 0
        return 12 if node.kind in ("name", "const", "call", "index", "member", "post") else 11

    @staticmethod
    def context_of(node, position):
        if node.kind == "binary":
            return BINARY[node.value] + position
        if node.kind in ("unary", "cast"):
            return 11
        if node.kind == "call":
            return 12 if position == 0 else 0
        if node.kind == "index":
            return 12 if position == 0 else 0
        if node.kind in ("member", "post"):
            return 12
        return 0

    def finish(self):
        self.count = 0
        for number in list(self.statements):
            self.count += len(self.dropped[number])
            if self.dropped[number]:
                self.rewrite_line(number, self.dropped[number])


# ---- the files ----

HEAD = re.compile(r"^(?:static )?\w[\w *]*?\b(\w+)\([^\n]*\)$")


def functions_of(lines):
    """(name, head line, first body line, the closing brace's line) of each function."""
    at = 0
    while at < len(lines) - 1:
        found = HEAD.match(lines[at])
        if found and lines[at + 1] == "{":
            end = lines.index("}", at + 2)
            yield found.group(1), at, at + 2, end
            at = end
        at += 1


def rewrite(out_dir, include_dirs, keep=()):
    """Rewrites the .c files under 'out_dir' and the prototypes that change; 'keep' are the files (their ends)
    left as they are."""
    types = Types()
    out_dir = Path(out_dir)
    headers = [path for directory in include_dirs for path in sorted(Path(directory).rglob("*.h"))]
    headers += sorted(out_dir.glob("*.h"))
    for path in headers:
        types.read_file(path.read_text(encoding="utf-8", errors="replace"))
    for path in headers:    # (prototypes that name a typedef or a struct read later)
        types.read_file(path.read_text(encoding="utf-8", errors="replace"))
    sources = [path for path in sorted(out_dir.rglob("*.c")) if "sound" not in path.parts]
    texts = {path: path.read_bytes().decode("ascii") for path in sources}
    kept = {path for path in sources if any(path.relative_to(out_dir).as_posix().endswith(end) for end in keep)}
    # functions whose parameters stay: named other than by a call (tables, handlers), and those a kept file names
    everything = "\n".join(re.sub(r"/\*.*?\*/", " ", text, flags=re.S) for path, text in texts.items())
    everything += "\n".join(path.read_text(encoding="ascii") for path in out_dir.glob("*.h"))
    named = set(re.findall(r"\b([a-z]\w*)\b(?!\s*\()", everything))
    for path in kept:
        named.update(re.findall(r"\b\w+\b", texts[path]))
    for directory in include_dirs:
        for path in Path(directory).parent.rglob("*.c"):
            named.update(re.findall(r"\b\w+\b", path.read_text(encoding="utf-8", errors="replace")))
    counts = {"casts and masks": 0, "variables retyped": 0, "parameters retyped": 0, "lines": 0}
    prototypes = {}    # function -> {position: (name, old, new)}
    spelled = {(bits, signed): f"{'' if signed else 'u'}int{bits}_t" for bits in (8, 16, 32) for signed in (0, 1)}
    for round_ in range(3):
        for path in sources:
            if path in kept:
                continue
            newline = "\r\n" if "\r\n" in texts[path] else "\n"
            lines = texts[path].split(newline)
            for name, head, first, end in reversed(list(functions_of(lines))):
                if name not in types.functions:
                    continue
                result, parameters = types.functions[name]
                header = lines[head]
                parameters = list(parameters)
                try:
                    tokens = tokens_of(header)
                    start = next(i for i, token in enumerate(tokens) if token[1] == "(")
                    parameters, _ = types.read_parameters(tokens, start + 1)
                except (SyntaxError, IndexError, StopIteration):
                    continue
                body = lines[first:end]
                before = list(body)
                function = Function(types, name, result, parameters, body)
                retyped = function.run(name not in named)
                function.finish()
                counts["casts and masks"] += function.removed + function.count
                changes = {}
                for variable, (old, new) in retyped.items():
                    word, other = spelled[old[1], old[2]], spelled[new[1], new[2]]
                    if variable in function.parameters:
                        position = function.parameters.index(variable)
                        lines[head] = re.sub(rf"\b{word} {variable}\b", f"{other} {variable}", lines[head])
                        parameters[position] = (variable, new)
                        types.functions[name] = (result, list(parameters))
                        prototypes.setdefault(name, {})[variable] = (word, other)
                        counts["parameters retyped"] += 1
                    else:
                        changes[variable] = (function.declared[variable][0], word, other)
                        counts["variables retyped"] += 1
                counts["lines"] += sum(a != b for a, b in zip(before, body))
                redeclare(body, changes)    # (a declaration may split in two)
                lines[first:end] = body
            texts[path] = newline.join(lines)
    for path in sources:
        if path not in kept:
            path.write_bytes(texts[path].encode("ascii"))
    for path in out_dir.glob("*.h"):
        if not prototypes:
            break
        text = path.read_bytes().decode("ascii")
        new_text = text
        for name, changes in prototypes.items():
            def change(match, changes=changes):
                line = match.group(0)
                for variable, (word, other) in changes.items():
                    line = re.sub(rf"\b{word} {variable}\b", f"{other} {variable}", line)
                return line
            new_text = re.sub(rf"(?m)^[\w *]*\b{name}\([^\n]*\);", change, new_text)
        if new_text != text:
            path.write_bytes(new_text.encode("ascii"))
    return counts


def redeclare(body, changes):
    """The declarations of body with each variable of 'changes' ({name: (line, word, other)}) declared 'other'."""
    for number in sorted({line for line, _, _ in changes.values()}, reverse=True):
        line = body[number]
        indent = line[:len(line) - len(line.lstrip())]
        mine = {name: (word, other) for name, (at, word, other) in changes.items() if at == number}
        word = next(iter(mine.values()))[0]
        groups = {}
        for declarator in split_declarators(line.strip()[len(word) + 1:-1]):
            name = re.match(r"\w+", declarator).group(0)
            groups.setdefault(mine.get(name, (word, word))[1], []).append(declarator)
        body[number:number + 1] = [f"{indent}{kind} {', '.join(found)};" for kind, found in groups.items()]


def split_declarators(text):
    found, depth, start = [], 0, 0
    for position, char in enumerate(text):
        depth += {"(": 1, "[": 1, "{": 1, ")": -1, "]": -1, "}": -1}.get(char, 0)
        if char == "," and not depth:
            found.append(text[start:position].strip())
            start = position + 1
    found.append(text[start:].strip())
    return found


if __name__ == "__main__":    # c_widths.py DIR INCLUDE_DIR...: DIR rewritten in place (to try a rule on written C)
    print(rewrite(sys.argv[1], sys.argv[2:], keep=("system/coins.c", "board_memory_tests.c", "projection.c",
                                                   "video/bitmap.c", "video/shapes.c", "video/text.c",
                                                   "video/video.c")))
