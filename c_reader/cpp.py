"""
Name:        cpp.py
Description: C's preprocessor: a file and what it includes, as the tokens a compiler goes over. A macro's call has the line
             it is at; #pragma pack goes on as a token of its own, and any other pragma is said
Version:     0.1.0
Created:     31-12-2026
Modified:    31-12-2026
Author:      Sebastian Toyos
"""
import re
from pathlib import Path

HEADERS = Path(__file__).resolve().parent / "headers"
TOKEN = re.compile(r"""
  (?P<space>(?:[ \t\f\v\r]|\\\r?\n)+)
 |(?P<comment>//[^\n]*|/\*.*?\*/)
 |(?P<nl>\n)
 |(?P<num>\.?\d(?:[eEpP][+-]|[\w.])*)
 |(?P<str>(?:u8|[uUL])?"(?:[^"\\\n]|\\.)*")
 |(?P<chr>[uUL]?'(?:[^'\\\n]|\\.)*')
 |(?P<id>[A-Za-z_]\w*)
 |(?P<op>\.\.\.|<<=|>>=|->|\+\+|--|<<|>>|<=|>=|==|!=|&&|\|\||[-+*/%&|^]=|\#\#|[][(){}.&*+\-~!/%<>^|?:;=,\#])
 |(?P<bad>.)""", re.X | re.S)


class Tok:
    """k: id, num, str, chr, op, pack, end; t: its text; s: is there a space before it; hide: the macros it is no call of"""
    __slots__ = ("k", "t", "s", "line", "file", "hide")

    def __init__(self, k, t, s, line, file, hide=None):
        self.k, self.t, self.s, self.line, self.file, self.hide = k, t, s, line, file, hide

    def at(self, other, hide):
        """The same one at the place of another, with these macros hidden too"""
        return Tok(self.k, self.t, self.s, other.line, other.file, hide if self.hide is None else self.hide | hide)

    def __repr__(self):
        return f"{self.t}@{self.line}"


class Macro:
    __slots__ = ("name", "params", "variadic", "body", "file", "line", "used")

    def __init__(self, name, params, variadic, body, file, line):
        self.name, self.params, self.variadic, self.body, self.file, self.line = name, params, variadic, body, file, line
        self.used = False

    def like(self, other):
        return (self.params, self.variadic) == (other.params, other.variadic) and \
            [(t.t, bool(t.s)) for t in self.body][1:] == [(t.t, bool(t.s)) for t in other.body][1:] and \
            [t.t for t in self.body][:1] == [t.t for t in other.body][:1]


class Source:
    """A file as its logical lines: (its tokens, the line's text if it is a directive), and its comments by their last line"""
    held = {}

    def __init__(self, path, text):
        self.path, self.name = path, None
        self.lines, self.comments, self.bad = [], {}, []
        line, row, space, at, start = 1, [], False, 0, 0
        for found in TOKEN.finditer(text):
            kind, said = found.lastgroup, found.group()
            if kind == "nl":
                self.close(row, text[start:found.start()])
                row, space, start = [], False, found.end()
                line += 1
            elif kind == "space":
                space = True
                line += said.count("\n")
            elif kind == "comment":
                space = True
                line += said.count("\n")
                self.comments[line] = self.comments.get(line, "") + said
                if "/*" in said[2:] and said.startswith("/*"):
                    self.bad.append((line, "a /* in a comment"))
            else:
                if kind == "bad":
                    self.bad.append((line, f"a character C does not have: {said!r}"))
                row.append(Tok(kind, said, space, line, self))
                space = False
        self.close(row, text[start:])
        if text and not text.endswith("\n"):
            self.bad.append((line, "no end of line at the end of the file"))

    def close(self, row, raw):
        if row:
            self.lines.append((row, raw if row[0].t == "#" and row[0].k == "op" else None))

    @classmethod
    def of(cls, path):
        if path not in cls.held:
            cls.held[path] = cls(path, path.read_text(encoding="utf-8"))
        return cls.held[path]


class Preprocessor:
    def __init__(self, include, defines, say):
        """include: the folders of -I; defines: {name: text}; say(kind, token, what)"""
        self.include, self.say, self.macros, self.out, self.depth = include, say, {}, [], 0
        self.includes = []                  # (the file that includes, the line, what, the path it leads to)
        for name, text in defines.items():
            row = Source("<command line>", f"#define {name} {text}\n").lines[0][0]
            self.define(row[2:], row[0])

    # ---- the directives ----

    def run(self, source):
        """The tokens of a file, after self.out's"""
        taken = []                          # for each #if: [is this part read, was one before it, is what is around it read]
        part = []
        for row, raw in source.lines:
            reading = all(t[0] for t in taken)
            if raw is None:
                if reading:
                    part += row
                continue
            if len(row) == 1:
                continue
            word, rest = row[1].t, row[2:]
            if word in ("if", "ifdef", "ifndef"):
                yes = reading and (self.value(rest, row[1]) != 0 if word == "if"
                                   else (rest[0].t in self.macros) == (word == "ifdef"))
                taken.append([yes, yes, reading])
                if word != "if" and len(rest) != 1:
                    self.say("syntax", row[0], f"#{word} with more than a name")
                continue
            if word in ("elif", "else", "endif"):
                if not taken:
                    self.say("syntax", row[0], f"#{word} with no #if")
                elif word == "endif":
                    taken.pop()
                else:
                    now = taken[-1]
                    now[0] = now[2] and not now[1] and (word == "else" or self.value(rest, row[1]) != 0)
                    now[1] = now[1] or now[0]
                if word != "elif" and rest and reading:
                    self.say("extra-tokens", row[0], f"text after #{word}")
                continue
            if not reading:
                continue
            self.out += self.expand(part)
            part = []
            if word == "include":
                self.include_file(source, row, rest, raw)
            elif word == "define":
                self.define(rest, row[0])
            elif word == "undef":
                self.macros.pop(rest[0].t, None)
            elif word == "error":
                self.say("hash-error", row[0], raw.strip())
            elif word == "pragma":
                if rest and rest[0].t == "pack":
                    self.out.append(Tok("pack", " ".join(t.t for t in rest[1:]), True, row[0].line, source))
                elif not (rest and rest[0].t == "once"):
                    self.say("unknown-pragma", row[0], raw.strip())
            else:
                self.say("syntax", row[0], f"#{word} is no directive")
        if taken:
            self.say("syntax", source.lines[-1][0][0], "an #if with no #endif")
        self.out += self.expand(part)

    def include_file(self, source, row, rest, raw):
        found = re.match(r'\s*#\s*include\s*(?:"([^"]+)"|<([^>]+)>)', raw)
        if not found:
            self.say("syntax", row[0], "an #include this does not read")
            return
        near, name = found.group(1) is not None, found.group(1) or found.group(2)
        folders = ([Path(source.path).parent] if near else []) + list(self.include) + [HEADERS]
        for folder in folders:
            path = folder / name
            if path.is_file():
                names = [p.name for p in path.parent.iterdir() if p.name.lower() == path.name.lower()]
                if path.name not in names:
                    self.say("missing-include", row[0], f"{name}: the file's name has other capitals")
                self.includes.append((source.path, row[0].line, name, path))
                self.depth += 1
                if self.depth > 60:
                    self.say("syntax", row[0], f"{name} includes itself")
                else:
                    self.run(Source.of(path.resolve()))
                self.depth -= 1
                return
        self.includes.append((source.path, row[0].line, name, None))
        self.say("missing-include", row[0], f"{name}: no such file")

    def define(self, row, hash_token):
        if not row or row[0].k != "id":
            self.say("syntax", hash_token, "#define with no name")
            return
        name, params, variadic, body = row[0].t, None, False, row[1:]
        if body and body[0].t == "(" and not body[0].s:
            params, at = [], 1
            while body[at].t != ")":
                if body[at].t == "...":
                    variadic = True
                elif body[at].k == "id":
                    params.append(body[at].t)
                at += 1
            body = body[at + 1:]
        elif body and not body[0].s:
            self.say("syntax", row[0], f"no space after the macro's name {name}")
        new = Macro(name, params, variadic, body, hash_token.file, hash_token.line)
        old = self.macros.get(name)
        if old and not old.like(new):
            self.say("macro-redefined", hash_token, f"{name} is defined in another way")
        for one, two in zip(body, body[1:]):
            if one.t == "#" and params is not None and two.t not in params + ["__VA_ARGS__"]:
                self.say("syntax", hash_token, f"{name}: # with no parameter after it")
        self.macros[name] = new

    # ---- #if's expression ----

    def value(self, row, where):
        out, at = [], 0
        while at < len(row):
            if row[at].t == "defined":
                name = row[at + 2] if row[at + 1].t == "(" else row[at + 1]
                out.append(Tok("num", "1" if name.t in self.macros else "0", True, where.line, where.file))
                at += 4 if row[at + 1].t == "(" else 2
            else:
                out.append(row[at])
                at += 1
        out = self.expand(out)
        for token in out:
            if token.k == "id":
                self.say("undef", where, f"#if with {token.t}, which is not defined")
        try:
            return Condition(out).whole()
        except (IndexError, ValueError, ZeroDivisionError) as wrong:
            self.say("syntax", where, f"an #if this does not read: {wrong}")
            return 0

    # ---- macros ----

    def expand(self, row):
        macros = self.macros
        if not any(t.k == "id" and t.t in macros for t in row) and not any(t.t in ("__LINE__", "__FILE__") for t in row):
            return row
        out, todo = [], row[::-1]
        while todo:
            token = todo.pop()
            if token.k != "id":
                out.append(token)
                continue
            if token.t == "__LINE__":
                out.append(Tok("num", str(token.line), token.s, token.line, token.file))
                continue
            if token.t == "__FILE__":
                out.append(Tok("str", '"file"', token.s, token.line, token.file))
                continue
            macro = macros.get(token.t)
            if macro is None or token.hide is not None and token.t in token.hide:
                out.append(token)
                continue
            if macro.params is None:
                macro.used = True
                hide = (token.hide or frozenset()) | {token.t}
                body = self.fill(macro, {}, {}, token, hide)
            else:
                if not todo or todo[-1].t != "(":
                    out.append(token)
                    continue
                macro.used = True
                todo.pop()
                given, deep, last = [[]], 0, None
                while True:
                    if not todo:
                        self.say("syntax", token, f"the call of the macro {token.t} does not end")
                        return out
                    last = todo.pop()
                    if last.t == "(":
                        deep += 1
                    elif last.t == ")":
                        if not deep:
                            break
                        deep -= 1
                    if last.t == "," and not deep and (not macro.variadic or len(given) <= len(macro.params)):
                        given.append([])
                    else:
                        given[-1].append(last)
                if not macro.params and not macro.variadic and given == [[]]:
                    given = []
                wanted = len(macro.params) + macro.variadic
                if macro.variadic and len(given) == len(macro.params):
                    given.append([])
                if len(given) != wanted:
                    self.say("syntax", token, f"the macro {token.t} takes {wanted} arguments and is given {len(given)}")
                    return out
                names = macro.params + (["__VA_ARGS__"] if macro.variadic else [])
                raw = dict(zip(names, given))
                hide = ((token.hide or frozenset()) & (last.hide or frozenset())) | {token.t}
                body = self.fill(macro, raw, {}, token, hide)
            if body:
                body[0].s = token.s
            todo += body[::-1]
        return out

    def fill(self, macro, raw, ready, token, hide):
        """A macro's body with its arguments in"""
        out, body, at = [], macro.body, 0
        while at < len(body):
            one = body[at]
            if one.t == "#" and macro.params is not None and at + 1 < len(body):
                said = "".join((" " if t.s and n else "") + t.t for n, t in enumerate(raw[body[at + 1].t]))
                out.append(Tok("str", '"' + said.replace("\\", "\\\\").replace('"', '\\"') + '"', one.s, token.line,
                               token.file))
                at += 2
                continue
            pasted = at + 1 < len(body) and body[at + 1].t == "##"
            if one.t == "##" and out is not None:
                following = body[at + 1]
                right = [t.at(token, hide) for t in raw[following.t]] if following.t in raw else [following.at(token, hide)]
                if out and right:
                    left = out.pop()
                    text = left.t + right[0].t
                    kinds = [m.lastgroup for m in TOKEN.finditer(text)]
                    if len(kinds) != 1:
                        self.say("syntax", token, f"## makes no token: {text}")
                    out.append(Tok(kinds[0], text, left.s, token.line, token.file, hide))
                    out += right[1:]
                else:
                    out += right
                at += 2
                continue
            if one.t in raw:
                if pasted:
                    out += [t.at(token, hide) for t in raw[one.t]]
                else:
                    if one.t not in ready:
                        ready[one.t] = self.expand([Tok(t.k, t.t, t.s, t.line, t.file, t.hide) for t in raw[one.t]])
                    now = [t.at(token, hide) for t in ready[one.t]]
                    if now:
                        now[0].s = one.s
                    out += now
            else:
                out.append(one.at(token, hide))
            at += 1
        return out


class Condition:
    """The value of #if's tokens"""
    LEVELS = (("||",), ("&&",), ("|",), ("^",), ("&",), ("==", "!="), ("<", ">", "<=", ">="), ("<<", ">>"), ("+", "-"),
              ("*", "/", "%"))
    DOES = {"|": lambda a, b: a | b, "^": lambda a, b: a ^ b, "&": lambda a, b: a & b, "==": lambda a, b: int(a == b),
            "!=": lambda a, b: int(a != b), "<": lambda a, b: int(a < b), ">": lambda a, b: int(a > b),
            "<=": lambda a, b: int(a <= b), ">=": lambda a, b: int(a >= b), "<<": lambda a, b: a << b,
            ">>": lambda a, b: a >> b, "+": lambda a, b: a + b, "-": lambda a, b: a - b, "*": lambda a, b: a * b,
            "/": lambda a, b: a // b if b else 0, "%": lambda a, b: a % b if b else 0,
            "||": lambda a, b: int(bool(a) or bool(b)), "&&": lambda a, b: int(bool(a) and bool(b))}

    def __init__(self, row):
        self.row, self.at = [t.t for t in row], 0

    def whole(self):
        found = self.choice()
        if self.at != len(self.row):
            raise ValueError("text after it")
        return found

    def next(self):
        return self.row[self.at] if self.at < len(self.row) else None

    def choice(self):
        test = self.level(0)
        if self.next() != "?":
            return test
        self.at += 1
        one = self.choice()
        if self.row[self.at] != ":":
            raise ValueError("no : after ?")
        self.at += 1
        two = self.choice()
        return one if test else two

    def level(self, deep):
        if deep == len(self.LEVELS):
            return self.one()
        found = self.level(deep + 1)
        while self.next() in self.LEVELS[deep]:
            does = self.DOES[self.row[self.at]]
            self.at += 1
            found = does(found, self.level(deep + 1))
        return found

    def one(self):
        text = self.row[self.at]
        self.at += 1
        if text == "(":
            found = self.choice()
            if self.row[self.at] != ")":
                raise ValueError("no )")
            self.at += 1
            return found
        if text in "!-+~":
            return {"!": lambda v: int(not v), "-": lambda v: -v, "+": lambda v: v, "~": lambda v: ~v}[text](self.one())
        if text[0].isdigit():
            digits = text.rstrip("uUlL")
            return int(digits, 8) if re.fullmatch(r"0[0-7]+", digits) else int(digits, 0)
        if text[0] == "'":
            return ord(text[1])
        return 0
