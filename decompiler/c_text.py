# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        c_text.py
Description: reads the C the decompiler writes (its own subset: functions, declarations, statements, expressions) into
             a tree whose nodes know where they are in the text, so that a last step can change it in place
Version:     0.1.0
Created:     29-12-2026
Modified:    29-12-2026
Author:      Sebastian Toyos

parse(text) gives the functions of a text (Function), each with its statements (Statement) and their expressions
(Expression). Every node has 'start' and 'end', its place in the text. What the decompiler never writes is no part of
it: a construct it does not know stops with CTextError, never a guess.
"""
import re

TOKEN = re.compile(r"""
    (?P<space>\s+|/\*.*?\*/|//[^\n]*|\#[^\n]*)
  | (?P<number>0[xX][0-9A-Fa-f]+[uUlL]*|\d+[uUlL]*)
  | (?P<name>[A-Za-z_]\w*)
  | (?P<text>"(?:[^"\\]|\\.)*"|'(?:[^'\\]|\\.)*')
  | (?P<mark><<=|>>=|->|\+\+|--|<<|>>|<=|>=|==|!=|&&|\|\||[-+*/%&|^]=|[-+*/%&|^~!<>=?:;,.(){}\[\]])
""", re.X | re.S)
TYPES = {"void", "bool", "int", "unsigned", "size_t"} \
    | {f"{sign}int{bits}_t" for sign in ("", "u") for bits in (8, 16, 32, 64)}
BINARY = {"*": 10, "/": 10, "%": 10, "+": 9, "-": 9, "<<": 8, ">>": 8, "<": 7, ">": 7, "<=": 7, ">=": 7, "==": 6,
          "!=": 6, "&": 5, "^": 4, "|": 3, "&&": 2, "||": 1}
ASSIGNMENTS = {"=", "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "<<=", ">>="}


class CTextError(Exception):
    pass


class Expression:
    """kind, with its parts in 'parts' and what the mark or name is in 'value':
         name VALUE / number VALUE / text VALUE
         paren (inner) / call (function, arguments...) / index (array, index) / member (record), '->x' or '.x' in value
         unary (operand) / postfix (operand) / cast (operand), the type in value / binary (left, right)
         ternary (condition, one, other) / assign (left, right)"""
    __slots__ = ("kind", "value", "parts", "start", "end")

    def __init__(self, kind, value, parts, start, end):
        self.kind, self.value, self.parts, self.start, self.end = kind, value, parts, start, end

    def walk(self):
        yield self
        for part in self.parts:
            yield from part.walk()


class Statement:
    """kind, with its expressions in 'expressions' and the statements in it in 'body' (and 'other', an else's):
         expression / return / if / while / do / for / switch / block / case / jump (break, continue, goto, a label)
         declare: 'type', 'names' [(name, stars, initial value or None)]"""
    __slots__ = ("kind", "expressions", "body", "other", "start", "end", "type", "names", "value")

    def __init__(self, kind, start):
        self.kind, self.start, self.end = kind, start, start
        self.expressions, self.body, self.other = [], [], []
        self.type, self.names, self.value = None, [], None

    def walk(self):
        yield self
        for inner in self.body + self.other:
            yield from inner.walk()


class Function:
    """'type' (what it returns), 'stars' (of a pointer it returns), 'name', 'params' [(type, stars, name, start, end)],
    'type_place' (start, end), 'body' (its statements; None for a prototype), 'start', 'end'"""
    def __init__(self):
        self.type = self.name = self.type_place = None
        self.stars = 0
        self.params, self.body = [], None
        self.start = self.end = 0


class Reader:
    def __init__(self, text):
        self.text = text
        self.tokens = []
        position = 0
        while position < len(text):
            found = TOKEN.match(text, position)
            if found is None:
                raise CTextError(f"no C the decompiler writes: {text[position:position + 40]!r}")
            if found.lastgroup != "space":
                self.tokens.append((found.lastgroup, found.group(), position, found.end()))
            position = found.end()
        self.at = 0

    def fail(self, what):
        start = self.tokens[self.at][2] if self.at < len(self.tokens) else len(self.text)
        raise CTextError(f"{what} at {self.text[max(0, start - 40):start + 60]!r}")

    def peek(self, ahead=0):
        return self.tokens[self.at + ahead][1] if self.at + ahead < len(self.tokens) else None

    def kind(self, ahead=0):
        return self.tokens[self.at + ahead][0] if self.at + ahead < len(self.tokens) else None

    def take(self, wanted=None):
        if self.at >= len(self.tokens) or wanted is not None and self.peek() != wanted:
            self.fail(f"expected {wanted!r}")
        self.at += 1
        return self.tokens[self.at - 1]

    # ---- expressions ----

    def expression(self):
        left = self.ternary()
        if self.peek() in ASSIGNMENTS:
            mark = self.take()[1]
            right = self.expression()
            return Expression("assign", mark, [left, right], left.start, right.end)
        return left

    def ternary(self):
        condition = self.binary(1)
        if self.peek() != "?":
            return condition
        self.take()
        one = self.expression()
        self.take(":")
        other = self.ternary()
        return Expression("ternary", None, [condition, one, other], condition.start, other.end)

    def binary(self, least):
        left = self.unary()
        while BINARY.get(self.peek(), 0) >= least:
            mark = self.take()[1]
            right = self.binary(BINARY[mark] + 1)
            left = Expression("binary", mark, [left, right], left.start, right.end)
        return left

    def cast_type(self):
        """The type of a cast that starts here, "(uint16_t)" or "(const struct player *)", its tokens taken; or None"""
        if self.peek() != "(" or not (self.peek(1) in TYPES or self.peek(1) in ("const", "struct")):
            return None
        self.take()
        words = []
        while self.peek() != ")":
            words.append(self.take()[1])
        self.take()
        return " ".join(words)

    def unary(self):
        start = self.tokens[self.at][2] if self.at < len(self.tokens) else 0
        if self.peek() in ("-", "~", "!", "&", "*", "+", "++", "--"):
            mark = self.take()[1]
            operand = self.unary()
            return Expression("unary", mark, [operand], start, operand.end)
        kind = self.cast_type()
        if kind is not None:
            operand = self.unary()
            return Expression("cast", kind, [operand], start, operand.end)
        return self.postfix()

    def postfix(self):
        kind, value, start, end = self.take()
        if value == "(":
            inner = self.expression()
            node = Expression("paren", None, [inner], start, self.take(")")[3])
        elif value == "struct" and self.tokens[self.at][0] == "name":    # (a type, given to a macro)
            _, tag, _, end = self.take()
            node = Expression("name", f"struct {tag}", [], start, end)
        elif kind in ("name", "number", "text"):
            node = Expression(kind, value, [], start, end)
        else:
            self.at -= 1
            self.fail("no expression")
        while True:
            mark = self.peek()
            if mark == "(":
                self.take()
                parts = [node]
                while self.peek() != ")":
                    parts.append(self.expression())
                    if self.peek() == ",":
                        self.take()
                node = Expression("call", None, parts, start, self.take(")")[3])
            elif mark == "[":
                self.take()
                index = self.expression()
                node = Expression("index", None, [node, index], start, self.take("]")[3])
            elif mark in ("->", "."):
                self.take()
                name = self.take()
                node = Expression("member", mark + name[1], [node], start, name[3])
            elif mark in ("++", "--"):
                node = Expression("postfix", mark, [node], start, self.take()[3])
            else:
                return node

    # ---- statements ----

    def statement(self):
        kind, value, start, _ = self.tokens[self.at]
        node = Statement("expression", start)
        if value == "{":
            node.kind = "block"
            node.body = self.block()
        elif value == "if":
            node.kind = "if"
            self.take()
            self.condition(node)
            node.body = [self.statement()]
            if self.peek() == "else":
                self.take()
                node.other = [self.statement()]
        elif value in ("while", "switch"):
            node.kind = value
            self.take()
            self.condition(node)
            if self.peek() == ";":
                self.take()
            else:
                node.body = [self.statement()]
        elif value == "do":
            node.kind = "do"
            self.take()
            node.body = [self.statement()]
            self.take("while")
            self.condition(node)
            self.take(";")
        elif value == "for":
            node.kind = "for"
            self.take()
            self.take("(")
            if self.peek() == ";":
                self.take()
            else:
                node.other = [self.simple()]
            for end in (";", ")"):
                if self.peek() != end:
                    node.expressions.append(self.expression())
                self.take(end)
            node.body = [self.statement()]
        elif value in ("case", "default"):
            node.kind = "case"
            self.take()
            if value == "case":
                node.expressions = [self.ternary()]
            self.take(":")
        elif value == "return":
            node.kind = "return"
            self.take()
            if self.peek() != ";":
                node.expressions = [self.expression()]
            self.take(";")
        elif value in ("break", "continue", "goto") or kind == "name" and self.peek(1) == ":":
            node.kind, node.value = "jump", value
            while self.take()[1] not in (";", ":"):
                pass
        elif value == ";":
            node.kind = "jump"
            self.take()
        else:
            return self.simple()
        node.end = self.tokens[self.at - 1][3]
        return node

    def condition(self, node):
        self.take("(")
        node.expressions.append(self.expression())
        self.take(")")

    def simple(self):
        """A declaration or an expression, with its ';'"""
        node = Statement("expression", self.tokens[self.at][2])
        if self.peek() in TYPES or self.peek() in ("const", "struct", "static"):
            node.kind = "declare"
            node.type = self.type_words()
            while True:
                stars = 0
                while self.peek() == "*":
                    self.take()
                    stars += 1
                name = self.take()[1]
                if self.peek() == "[":
                    self.fail("an array declared in a function")
                value = None
                if self.peek() == "=":
                    self.take()
                    value = self.expression()
                    node.expressions.append(value)
                node.names.append((name, stars, value))
                if self.peek() != ",":
                    break
                self.take()
        else:
            node.expressions = [self.expression()]
        self.take(";")
        node.end = self.tokens[self.at - 1][3]
        return node

    def type_words(self):
        words = []
        while self.peek() in TYPES or self.peek() in ("const", "struct", "static"):
            words.append(self.take()[1])
            if words[-1] == "struct":
                words.append(self.take()[1])
        return " ".join(words)

    def block(self):
        self.take("{")
        found = []
        while self.peek() != "}":
            found.append(self.statement())
        self.take("}")
        return found

    # ---- functions ----

    def function(self):
        """A function's definition, or its prototype"""
        node = Function()
        node.start = self.tokens[self.at][2]
        node.type = self.type_words()
        node.type_place = (node.start, self.tokens[self.at - 1][3])
        while self.peek() == "*":
            self.take()
            node.stars += 1
        node.name = self.take()[1]
        if self.peek(1) and re.fullmatch(r"[A-Z]+_ORIGINAL", node.name):
            self.take("(")    # (BOARD_ORIGINAL(name): the original the board puts its own in place of)
            node.name = f"{node.name}({self.take()[1]})"
            self.take(")")
        self.take("(")
        while self.peek() != ")":
            start = self.tokens[self.at][2]
            kind, stars = self.type_words(), 0
            while self.peek() == "*":
                self.take()
                stars += 1
            if kind == "void" and not stars:
                break
            name = self.take()
            node.params.append((kind, stars, name[1], start, name[3]))
            if self.peek() == ",":
                self.take()
        self.take(")")
        if self.peek() == ";":
            self.take()
        else:
            node.body = self.block()
        node.end = self.tokens[self.at - 1][3]
        return node


def parse(text):
    """The functions (definitions and prototypes) of 'text', which has nothing else but comments and # lines"""
    reader = Reader(text)
    found = []
    while reader.at < len(reader.tokens):
        found.append(reader.function())
    return found
