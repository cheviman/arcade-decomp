"""
Name:        tree.py
Description: reads the C the decompiler writes into a tree, and prints it back the same
Version:     0.1.0
Created:     24-12-2026
Modified:    24-12-2026
Author:      Sebastian Toyos

The C is the decompiler's own: functions of integers of 8, 16 and 32 bits, no preprocessor inside them, a comment before
each. A file read and printed with nothing changed in between is the same file (native/check.py).
"""
import re

TOKEN = re.compile(r"""\s*(?:
    (?P<number>0x[0-9A-Fa-f]+[uUlL]*|\d+[uUlL]*)
  | (?P<name>[A-Za-z_]\w*)
  | (?P<op><<=|>>=|\.\.\.|->|\+\+|--|<<|>>|<=|>=|==|!=|&&|\|\||[-+*/%&|^]=|[-+*/%&|^~!<>=?:;,.(){}\[\]])
  )""", re.X)
TYPE_NAMES = {"uint8_t", "uint16_t", "uint32_t", "int8_t", "int16_t", "int32_t", "uint64_t", "int64_t", "void", "bool", "char", "int",
              "unsigned", "size_t"}
LEVELS = [("||",), ("&&",), ("|",), ("^",), ("&",), ("==", "!="), ("<", ">", "<=", ">="), ("<<", ">>"), ("+", "-"), ("*", "/", "%")]
PRECEDENCE = {op: level + 4 for level, ops in enumerate(LEVELS) for op in ops}
UNARY, POSTFIX, PRIMARY = 15, 16, 17
ASSIGNMENTS = {"=", "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "<<=", ">>="}


class Node:
    __slots__ = ()

    def __eq__(self, other):
        return type(self) is type(other) and all(getattr(self, name) == getattr(other, name) for name in self.__slots__)

    def __ne__(self, other):
        return not self == other

    def __hash__(self):
        return hash((type(self).__name__,) + tuple(tuple(value) if isinstance(value, list) else value
                                                   for value in (getattr(self, name) for name in self.__slots__)))

    def __repr__(self):
        return f"{type(self).__name__}({', '.join(repr(getattr(self, name)) for name in self.__slots__)})"


def node(name, *fields):
    """A class of nodes with those fields, taken in that order"""
    def __init__(self, *values):
        for field, value in zip(fields, values, strict=True):
            setattr(self, field, value)
    return type(name, (Node,), {"__slots__": fields, "__init__": __init__, "__hash__": Node.__hash__})


# expressions; a Type is the text before the stars, and how many there are
Type = node("Type", "name", "stars")
Num = node("Num", "value", "text")
Name = node("Name", "name")
Call = node("Call", "name", "args")
Member = node("Member", "base", "field", "arrow")
Index = node("Index", "base", "index")
Unary = node("Unary", "op", "value")
Step = node("Step", "op", "value")               # x++, x--
Binary = node("Binary", "op", "left", "right")
Cast = node("Cast", "type", "value")
Choice = node("Choice", "test", "yes", "no")
# statements
Set = node("Set", "op", "place", "value")
Do = node("Do", "value")                         # an expression on its own
Declare = node("Declare", "type", "names")       # names: [(stars, name, value or None)]
If = node("If", "test", "yes", "no")
While = node("While", "test", "body")
DoWhile = node("DoWhile", "body", "test")
Forever = node("Forever", "body")
For = node("For", "start", "test", "step", "body")
Switch = node("Switch", "value", "cases")        # cases: [(values, statements)], a value None for the default
Return = node("Return", "value")
Break = node("Break")
Continue = node("Continue")
Block = node("Block", "body")
Function = node("Function", "comment", "type", "name", "params", "body")    # params: [(Type, name)]


class Reader:
    def __init__(self, text):
        self.tokens = []
        at = 0
        while at < len(text):
            match = TOKEN.match(text, at)
            if match is None:
                if not text[at:].strip():
                    break
                raise SyntaxError(f"cannot read {text[at:at + 60]!r}")
            self.tokens.append((match.lastgroup, match.group(match.lastgroup)))
            at = match.end()
        self.at = 0

    def peek(self, ahead=0):
        return self.tokens[self.at + ahead][1] if self.at + ahead < len(self.tokens) else None

    def take(self, expected=None):
        kind, text = self.tokens[self.at]
        if expected is not None and text != expected:
            raise SyntaxError(f"{expected!r} expected before {' '.join(t for _, t in self.tokens[self.at:self.at + 12])!r}")
        self.at += 1
        return text

    def accept(self, text):
        if self.peek() == text:
            self.at += 1
            return True
        return False

    # ---- types ----

    def type_ahead(self, ahead=0):
        return self.peek(ahead) in TYPE_NAMES or self.peek(ahead) in ("const", "struct", "static")

    def type(self):
        words = []
        while self.type_ahead():
            words.append(self.take())
            if words[-1] == "struct":
                words.append(self.take())
        stars = 0
        while self.accept("*"):
            stars += 1
        return Type(" ".join(words), stars)

    # ---- expressions ----

    def expression(self):
        test = self.binary(0)
        if self.accept("?"):
            yes = self.expression()
            self.take(":")
            return Choice(test, yes, self.expression())
        return test

    def binary(self, level):
        if level == len(LEVELS):
            return self.unary()
        left = self.binary(level + 1)
        while self.peek() in LEVELS[level]:
            op = self.take()
            left = Binary(op, left, self.binary(level + 1))
        return left

    def unary(self):
        text = self.peek()
        if text in ("~", "!", "-", "*", "&", "+"):
            self.take()
            return Unary(text, self.unary())
        if text in ("++", "--"):
            self.take()
            return Unary(text, self.unary())
        if text == "(" and self.type_ahead(1):
            self.take()
            kind = self.type()
            self.take(")")
            return Cast(kind, self.unary())
        return self.postfix()

    def postfix(self):
        kind, text = self.tokens[self.at]
        self.at += 1
        if text == "(":
            value = self.expression()
            self.take(")")
        elif kind == "number":
            value = Num(int(text.rstrip("uUlL"), 0), text)
        elif kind == "name":
            value = Name(text)
            if text == "sizeof":
                self.take("(")
                value = Call("sizeof", [self.type() if self.type_ahead() else self.expression()])
                self.take(")")
        else:
            raise SyntaxError(f"no expression at {text!r}")
        while True:
            text = self.peek()
            if text == "(" and isinstance(value, Name):
                self.take()
                args = []
                while not self.accept(")"):
                    args.append(self.expression())
                    self.accept(",")
                value = Call(value.name, args)
            elif text == "[":
                self.take()
                value = Index(value, self.expression())
                self.take("]")
            elif text in (".", "->"):
                self.take()
                value = Member(value, self.take(), text == "->")
            elif text in ("++", "--"):
                self.take()
                value = Step(text, value)
            else:
                return value

    # ---- statements ----

    def body(self):
        """The statements of a block, or the one there is without braces"""
        if self.accept("{"):
            found = []
            while not self.accept("}"):
                found.append(self.statement())
            return found
        return [self.statement()]

    def simple(self):
        """An assignment or an expression, without its semicolon"""
        value = self.expression()
        if self.peek() in ASSIGNMENTS:
            return Set(self.take(), value, self.expression())
        return Do(value)

    def statement(self):
        text = self.peek()
        if text == "{":
            return Block(self.body())
        if self.type_ahead():
            words = self.type()
            names, stars = [], words.stars
            while True:
                name = self.take()
                names.append((stars, name, self.expression() if self.accept("=") else None))
                if not self.accept(","):
                    break
                stars = 0
                while self.accept("*"):
                    stars += 1
            self.take(";")
            return Declare(words.name, names)
        if text == "if":
            self.take()
            self.take("(")
            test = self.expression()
            self.take(")")
            yes = self.body()
            return If(test, yes, self.body() if self.accept("else") else None)
        if text == "while":
            self.take()
            self.take("(")
            test = self.expression()
            self.take(")")
            return While(test, [] if self.accept(";") else self.body())
        if text == "do":
            self.take()
            body = self.body()
            self.take("while")
            self.take("(")
            test = self.expression()
            self.take(")")
            self.take(";")
            return DoWhile(body, test)
        if text == "for":
            self.take()
            self.take("(")
            if self.accept(";"):
                self.take(";")
                self.take(")")
                return Forever(self.body())
            start = self.simple()
            self.take(";")
            test = self.expression()
            self.take(";")
            step = self.simple()
            self.take(")")
            return For(start, test, step, self.body())
        if text == "switch":
            self.take()
            self.take("(")
            value = self.expression()
            self.take(")")
            self.take("{")
            cases = []
            while not self.accept("}"):
                values = []
                while self.peek() in ("case", "default"):
                    values.append(self.expression() if self.take() == "case" else None)
                    self.take(":")
                body = []
                while self.peek() not in ("case", "default", "}"):
                    body.append(self.statement())
                cases.append((values, body))
            return Switch(value, cases)
        if text in ("return", "break", "continue"):
            self.take()
            if text == "return":
                value = None if self.peek() == ";" else self.expression()
                self.take(";")
                return Return(value)
            self.take(";")
            return Break() if text == "break" else Continue()
        value = self.simple()
        self.take(";")
        return value


# ======== the printer ========

BITWISE = {"&", "|", "^"}


def type_text(kind):
    return kind.name + (" " + "*" * kind.stars if kind.stars else "")


def precedence(value):
    if isinstance(value, Binary):
        return PRECEDENCE[value.op]
    if isinstance(value, Choice):
        return 3
    if isinstance(value, (Unary, Cast)):
        return UNARY
    if isinstance(value, Num) and value.text.startswith("-"):
        return UNARY
    return PRIMARY


def inside(value, parent, right=False):
    """An operand of a binary operator, in parentheses where C or the eye needs them"""
    text, own, of = show(value), precedence(value), PRECEDENCE[parent]
    if own < of or (right and own == of) or (own == of and parent in ("==", "!=", "<", ">", "<=", ">=", "<<", ">>")):
        return f"({text})"
    if parent in BITWISE and own != of and own < UNARY:
        return f"({text})"
    if parent in ("<<", ">>") and own < UNARY and not right:
        return f"({text})"
    if parent == "||" and own == PRECEDENCE["&&"]:
        return f"({text})"
    return text


def show(value):
    """The C of an expression"""
    if isinstance(value, Num):
        return value.text
    if isinstance(value, Name):
        return value.name
    if isinstance(value, Binary):
        return f"{inside(value.left, value.op)} {value.op} {inside(value.right, value.op, True)}"
    if isinstance(value, Call):
        return f"{value.name}({', '.join(show(arg) for arg in value.args)})"
    if isinstance(value, Type):
        return type_text(value)
    if isinstance(value, Member):
        return f"{tight(value.base)}{'->' if value.arrow else '.'}{value.field}"
    if isinstance(value, Index):
        return f"{tight(value.base)}[{show(value.index)}]"
    if isinstance(value, Cast):
        inner = show(value.value)
        return f"({type_text(value.type)}){inner if precedence(value.value) >= UNARY else f'({inner})'}"
    if isinstance(value, Unary):
        inner = show(value.value)
        return f"{value.op}{inner if precedence(value.value) >= UNARY else f'({inner})'}"
    if isinstance(value, Step):
        return f"{tight(value.value)}{value.op}"
    if isinstance(value, Choice):
        return f"{show(value.test)} ? {show(value.yes)} : {show(value.no)}"
    raise TypeError(value)


def tight(value):
    text = show(value)
    return text if precedence(value) >= POSTFIX else f"({text})"


def simple_text(statement):
    if isinstance(statement, Set):
        return f"{show(statement.place)} {statement.op} {show(statement.value)}"
    return show(statement.value)


def block_lines(body, depth, out):
    """The body of an if or a loop: in braces unless it is one statement of one line"""
    if len(body) == 1 and not isinstance(body[0], (If, While, DoWhile, Forever, For, Switch, Block, Declare)):
        lines(body, depth + 1, out)
        return
    tabs = "\t" * depth
    out.append(tabs + "{")
    lines(body, depth + 1, out)
    out.append(tabs + "}")


def lines(body, depth, out):
    tabs = "\t" * depth
    for statement in body:
        kind = type(statement)
        if kind in (Set, Do):
            out.append(f"{tabs}{simple_text(statement)};")
        elif kind is Declare:
            names = ", ".join("*" * stars + name + (f" = {show(value)}" if value is not None else "")
                              for stars, name, value in statement.names)
            out.append(f"{tabs}{statement.type} {names};")
        elif kind is If:
            word = "if"
            while True:
                out.append(f"{tabs}{word} ({show(statement.test)})")
                block_lines(statement.yes, depth, out)
                if statement.no is None:
                    break
                if len(statement.no) == 1 and isinstance(statement.no[0], If):
                    statement, word = statement.no[0], "else if"
                    continue
                out.append(tabs + "else")
                block_lines(statement.no, depth, out)
                break
        elif kind is While:
            if statement.body:
                out.append(f"{tabs}while ({show(statement.test)})")
                block_lines(statement.body, depth, out)
            else:
                out.append(f"{tabs}while ({show(statement.test)})")
                out.append(f"{tabs}\t;")
        elif kind is DoWhile:
            out.append(tabs + "do")
            out.append(tabs + "{")
            lines(statement.body, depth + 1, out)
            out.append(f"{tabs}}} while ({show(statement.test)});")
        elif kind is Forever:
            out.append(tabs + "for (;;)")
            block_lines(statement.body, depth, out)
        elif kind is For:
            out.append(f"{tabs}for ({simple_text(statement.start)}; {show(statement.test)}; {simple_text(statement.step)})")
            block_lines(statement.body, depth, out)
        elif kind is Switch:
            out.append(f"{tabs}switch ({show(statement.value)})")
            out.append(tabs + "{")
            for values, inner in statement.cases:
                for value in values:
                    out.append(f"{tabs}default:" if value is None else f"{tabs}case {show(value)}:")
                lines(inner, depth + 1, out)
            out.append(tabs + "}")
        elif kind is Return:
            out.append(tabs + ("return;" if statement.value is None else f"return {show(statement.value)};"))
        elif kind is Break:
            out.append(tabs + "break;")
        elif kind is Continue:
            out.append(tabs + "continue;")
        elif kind is Block:
            out.append(tabs + "{")
            lines(statement.body, depth + 1, out)
            out.append(tabs + "}")
        else:
            raise TypeError(statement)


def prototype(function):
    params = ", ".join(f"{type_text(kind)}{'' if kind.stars else ' '}{name}" for kind, name in function.params) or "void"
    return f"{type_text(function.type)}{'' if function.type.stars else ' '}{function.name}({params})"


def function_text(function):
    out = [function.comment] if function.comment else []
    out += [prototype(function), "{"]
    declared = 0
    while declared < len(function.body) and isinstance(function.body[declared], Declare):
        declared += 1
    lines(function.body[:declared], 1, out)
    if declared:
        out.append("")
    lines(function.body[declared:], 1, out)
    return "\n".join(out + ["}"])


# ======== a file ========

START = re.compile(r"(?P<comment>/\*(?:(?!\*/).)*\*/\n)?(?P<head>[a-z][\w ]*[ *]\w+\([^()]*\))\n\{\n(?P<body>(?:(?!\})[^\n]*\n)*)\}\n", re.S)


class Source:
    """A file of the decompiler's C: what comes before its functions, and them"""

    def __init__(self, path):
        self.path = path
        text = path.read_text(encoding="utf-8")
        self.functions = []
        at = None
        for match in START.finditer(text):
            if at is None:
                self.head = text[:match.start()]
            elif text[at:match.start()].strip():
                raise SyntaxError(f"{path}: between functions: {text[at:match.start()][:80]!r}")
            at = match.end()
            reader = Reader(match["head"])
            kind = reader.type()
            name = reader.take()
            reader.take("(")
            params = []
            while not reader.accept(")"):
                param = reader.type()
                if param.name == "void" and not param.stars:
                    continue
                params.append((param, reader.take()))
                reader.accept(",")
            reader = Reader("{" + match["body"] + "}")
            self.functions.append(Function((match["comment"] or "").rstrip("\n"), kind, name, params, reader.body()))
        if at is None or text[at:].strip():
            raise SyntaxError(f"{path}: not read to its end")

    def text(self):
        return self.head + "\n\n".join(function_text(function) for function in self.functions) + "\n"
