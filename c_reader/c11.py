"""
Name:        c11.py
Description: a file of C11 as a compiler reads it, after its preprocessor (cpp.py): its declarations, statements and
             expressions with their types (types.py), and what it says of each that breaks a constraint of the language, or
             that GCC or MSVC warn of. What a function does with its variables, and how it ends, is flow.py's
Version:     0.1.0
Created:     31-12-2026
Modified:    31-12-2026
Author:      Sebastian Toyos
"""
import re

from .cpp import Tok
from .types import (BAD, BASE, CHAR, CONST, FLOATS, INT, INTS, RESTRICT, T, UINT, UNSIGNED, VOID, VOLATILE, Tag, bare,
                    is_int, is_number, is_scalar, ptr, qualified, show)

QUALIFIERS = {"const": CONST, "volatile": VOLATILE, "restrict": RESTRICT, "__restrict": RESTRICT}
TYPE_WORDS = {"void", "char", "short", "int", "long", "float", "double", "signed", "unsigned", "_Bool"}
STORAGE = {"typedef", "extern", "static", "register", "auto", "_Thread_local"}
KEYWORDS = TYPE_WORDS | STORAGE | set(QUALIFIERS) | set(
    "break case continue default do else enum for goto if inline return sizeof struct switch union while _Alignas _Alignof "
    "_Atomic _Complex _Generic _Imaginary _Noreturn _Static_assert".split())
WORDS = {("char",): "char", ("char", "signed"): "signed char", ("char", "unsigned"): "unsigned char", ("short",): "short",
         ("short", "unsigned"): "unsigned short", ("int",): "int", ("unsigned",): "unsigned int", ("long",): "long",
         ("long", "unsigned"): "unsigned long", ("long", "long"): "long long", ("long", "long", "unsigned"):
         "unsigned long long", ("float",): "float", ("double",): "double", ("double", "long"): "long double",
         ("void",): "void", ("_Bool",): "_Bool"}
LEVELS = {"||": 1, "&&": 2, "|": 3, "^": 4, "&": 5, "==": 6, "!=": 6, "<": 7, ">": 7, "<=": 7, ">=": 7, "<<": 8, ">>": 8,
          "+": 9, "-": 9, "*": 10, "/": 10, "%": 10}
ASSIGNS = {"=", "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "<<=", ">>="}
COMPARES = {"==", "!=", "<", ">", "<=", ">="}
FALLS = re.compile(r"fall(s|ing)?[ -]*(s[ -]*)?(thr(ough|u)|into)|goes on|and so", re.I)


class Sym:
    __slots__ = ("name", "type", "kind", "storage", "tok", "file", "used", "defined", "value", "inline", "static", "param",
                 "constant", "init", "deep")

    def __init__(self, name, type, kind, storage, tok, file):
        self.name, self.type, self.kind, self.storage, self.tok, self.file = name, type, kind, storage, tok, file
        self.used = self.defined = self.inline = self.param = self.init = False
        self.value, self.constant, self.deep = None, None, 0
        self.static = storage == "static"   # (it lasts: a file's, or static in a function)

    def copy(self):
        new = Sym.__new__(Sym)
        for name in Sym.__slots__:
            setattr(new, name, getattr(self, name))
        return new


class N:
    """An expression: op, its type, is it an lvalue, its value if a constant one; a: its parts; x: what op goes by; con: 1 an
    integer constant expression, 2 constant enough to start what lasts; par: in parentheses; place: it is at a fixed place"""
    __slots__ = ("op", "t", "lv", "val", "a", "tok", "x", "con", "par", "place", "null", "bits")

    def __init__(self, op, t, tok, a=(), x=None, val=None, con=0, lv=False, place=False):
        self.op, self.t, self.tok, self.a, self.x, self.val, self.con, self.lv = op, t, tok, a, x, val, con, lv
        self.par, self.place, self.null, self.bits = False, place, False, None


class Stop(Exception):
    """What the reader does not go on after: the rest of the declaration is passed by"""


class Unit:
    """What a file leaves for the others: what it defines and what it asks for"""

    def __init__(self, path):
        self.path = path
        self.defines, self.asks, self.functions, self.locals_seen = {}, {}, [], set()
        self.asks_by = {}                   # function, or None out of them all: {name: (where, what)}

    def settle(self):
        """What the file asks for: the functions others can call, and the file's own ones that those lead to"""
        mine = {f.sym.name: f for f in self.functions if f.sym.storage == "static"}
        todo = [None] + [f.sym.name for f in self.functions if f.sym.name not in mine]
        seen = set(todo)
        while todo:
            for name, who in self.asks_by.get(todo.pop(), {}).items():
                if name in mine:
                    if name not in seen:
                        seen.add(name)
                        todo.append(name)
                elif who[1] is None or who[1].storage != "static":
                    self.asks.setdefault(name, who)


class Reader:
    def __init__(self, model, say):
        self.model, self.say_at = model, say
        self.scopes, self.tags = [{}], [{}]
        self.base = None                    # what a header held before gives: its names, copied when one is asked for
        self.base_tags = {}
        self.pack, self.packs = None, []
        self.function = None
        self.unit = None
        self.toks, self.at = [], 0

    # ---- the tokens ----

    def say(self, kind, what, tok=None):
        self.say_at(kind, tok or self.toks[min(self.at, len(self.toks) - 1)], what)

    @property
    def tok(self):
        return self.toks[self.at]

    def sees(self, text):
        tok = self.toks[self.at]
        return tok.t == text and tok.k in ("op", "id")

    def take(self, text):
        tok = self.toks[self.at]
        if tok.t == text and tok.k in ("op", "id"):
            self.at += 1
            return tok
        return None

    def need(self, text):
        tok = self.toks[self.at]
        if tok.t == text and tok.k in ("op", "id"):
            self.at += 1
            return tok
        self.say("syntax", f"{text} is missing before {tok.t or 'the end of the file'}")
        raise Stop

    # ---- names ----

    def find(self, name):
        for scope in reversed(self.scopes):
            if name in scope:
                return scope[name]
        if self.base and name in self.base:
            self.scopes[0][name] = new = self.base[name].copy()
            return new
        return None

    def find_tag(self, name):
        for scope in reversed(self.tags):
            if name in scope:
                return scope[name]
        return self.base_tags.get(name)

    def is_type_name(self, tok):
        if tok.k != "id":
            return False
        if tok.t in TYPE_WORDS or tok.t in QUALIFIERS or tok.t in ("struct", "union", "enum", "_Atomic", "_Alignas", "typeof",
                                                                   "__typeof__"):
            return True
        found = self.find(tok.t)
        return found is not None and found.kind == "typedef"

    def starts_declaration(self, tok):
        return tok.k == "id" and (tok.t in STORAGE or tok.t in ("inline", "_Noreturn", "__declspec", "__attribute__",
                                  "__inline", "__forceinline", "_Static_assert") or self.is_type_name(tok))

    # ---- a file ----

    def read(self, toks, unit):
        end = Tok("end", "", True, toks[-1].line if toks else 1, toks[-1].file if toks else None)
        self.toks, self.at, self.unit = toks + [end], 0, unit
        while self.tok.k != "end":
            start = self.at
            try:
                self.external()
            except Stop:
                self.function = None
                del self.scopes[1:], self.tags[1:]
                self.skip(start)

    def skip(self, start):
        """Past the declaration the reader stopped in"""
        self.at, deep = start, 0
        while self.tok.k != "end":
            text = self.tok.t if self.tok.k == "op" else ""
            self.at += 1
            if text == "{":
                deep += 1
            elif text == "}":
                deep -= 1
                if deep <= 0:
                    self.take(";")
                    return
            elif text == ";" and not deep:
                return

    def pragma(self):
        words = self.tok.t.replace("(", " ").replace(")", " ").replace(",", " ").split()
        self.at += 1
        if words[:1] == ["push"]:
            self.packs.append(self.pack)
            words = words[1:]
        elif words[:1] == ["pop"]:
            if not self.packs:
                self.say("syntax", "#pragma pack(pop) with no push")
            else:
                self.pack = self.packs.pop()
            return
        self.pack = int(words[0]) if words else None

    def external(self):
        if self.tok.k == "pack":
            self.pragma()
            return
        if self.take(";"):
            self.say("pedantic", "a ; that ends nothing", self.toks[self.at - 1])
            return
        if self.sees("_Static_assert"):
            self.static_assert()
            return
        first = self.tok
        t, how = self.specifiers()
        if self.take(";"):
            if t.k not in ("struct", "enum") or t.k == "struct" and t.tag.name is None:
                self.say("pedantic", "a declaration that declares nothing", first)
            return
        start = True
        while True:
            name, whole = self.declarator(t, True)
            if start and whole.k == "func" and self.sees("{"):
                self.define_function(name, whole, how)
                return
            start = False
            self.declare(name, whole, how)
            if not self.take(","):
                break
        self.need(";")

    def static_assert(self):
        where = self.need("_Static_assert")
        self.need("(")
        test = self.conditional()
        said = ""
        if self.take(","):
            said = self.tok.t
            self.at += 1
        else:
            self.say("extension", "_Static_assert with no text (C23)", where)
        self.need(")")
        self.need(";")
        if test.con != 1:
            self.say("not-constant", "the condition of _Static_assert is not constant", where)
        elif not test.val:
            self.say("static-assert", f"_Static_assert fails: {said}", where)
        self.unit.locals_seen.add("_Static_assert")

    # ---- declarations ----

    def specifiers(self, members=False):
        """The type a declaration starts with, and how: {storage, inline, noreturn, align}"""
        words, t, q, how = [], None, 0, {"storage": None, "inline": False, "noreturn": False, "align": None}
        first = self.tok
        while True:
            tok = self.tok
            text = tok.t
            if tok.k != "id":
                break
            if text in STORAGE:
                if how["storage"] and "_Thread_local" not in (text, how["storage"]):
                    self.say("syntax", f"{how['storage']} and {text} together")
                if words or t:
                    self.say("old-declaration", f"{text} is not at the start of the declaration")
                how["storage"] = text
                self.at += 1
            elif text in QUALIFIERS:
                q |= QUALIFIERS[text]
                self.at += 1
            elif text in ("inline", "__inline", "__forceinline"):
                how["inline"] = True
                self.at += 1
            elif text == "_Noreturn":
                how["noreturn"] = True
                self.at += 1
            elif text == "__declspec":
                if not self.model.msvc:
                    self.say("extension", "__declspec is MSVC's")
                self.at += 1
                self.need("(")
                how["noreturn"] |= self.tok.t == "noreturn"
                self.at += 1
                self.need(")")
            elif text == "__attribute__":
                if self.model.msvc:
                    self.say("extension", "__attribute__ is GCC's")
                self.at += 1
                deep = 0
                while True:
                    if self.sees("("):
                        deep += 1
                    elif self.sees(")"):
                        deep -= 1
                    self.at += 1
                    if not deep:
                        break
            elif text == "_Alignas":
                self.at += 1
                self.need("(")
                if self.is_type_name(self.tok):
                    how["align"] = self.model.align(self.type_name())
                else:
                    how["align"] = self.conditional().val
                self.need(")")
            elif text in TYPE_WORDS:
                if t:
                    self.say("syntax", f"two types in a declaration: {show(t)} and {text}")
                words.append(text)
                self.at += 1
            elif text in ("typeof", "__typeof__"):
                self.say("extension", f"{text}: C11 does not have it; GCC's, and MSVC's only from Visual Studio 2022 17.9 on")
                self.at += 1
                self.need("(")
                t = self.type_name() if self.is_type_name(self.tok) else self.expression().t
                self.need(")")
            elif text in ("struct", "union"):
                if words or t:
                    self.say("syntax", "two types in a declaration")
                t = self.structure()
            elif text == "enum":
                t = self.enumeration()
            elif not words and t is None:
                found = self.find(text)
                if found is None or found.kind != "typedef":
                    break
                t = found.type
                found.used = True
                self.at += 1
            else:
                break
        if words:
            key = tuple(sorted(w for w in words if not (w == "signed" and "char" not in words)
                               and not (w == "int" and len(set(words) - {"signed"}) > 1)))
            key = key or ("int",)
            if key not in WORDS:
                self.say("syntax", f"no such type: {' '.join(words)}", first)
                t = BAD
            else:
                t = BASE[WORDS[key]]
        if t is None:
            if how["storage"] or q or how["inline"]:
                self.say("implicit-int", "a declaration with no type", first)
                t = INT
            else:
                self.say("syntax", f"{first.t!r} starts no declaration: a type nothing declares?", first)
                raise Stop
        return (qualified(t, q) if q else t), how

    def structure(self):
        word = self.tok
        self.at += 1
        kind, name = word.t, None
        if self.tok.k == "id":
            name = self.tok.t
            self.at += 1
        if not self.sees("{"):
            if name is None:
                self.say("syntax", f"{kind} with no name and no fields")
                raise Stop
            tag = self.tags[-1].get(name) if self.sees(";") else self.find_tag(name)
            if tag is None:
                if self.function is None and len(self.scopes) > 1:
                    self.say("scoped-struct", f"{kind} {name} is declared inside a list of parameters: it is another type "
                             "outside it", word)
                tag = Tag(kind, name, word, len(self.scopes))
                self.tags[-1][name] = tag
            elif tag.kind != kind:
                self.say("conflicting-types", f"{name} is not a {kind} but a {tag.kind}", word)
            return T("struct", tag=tag)
        self.at += 1
        tag = self.tags[-1].get(name) if name else None
        if tag is None and name and len(self.tags) == 1:
            tag = self.base_tags.get(name)
        if tag is None:
            tag = Tag(kind, name, word, len(self.scopes))
            if name:
                self.tags[-1][name] = tag
        elif tag.fields is not None:
            self.say("redefinition", f"{kind} {name} is defined twice", word)
            tag = Tag(kind, name, word, len(self.scopes))
        else:
            tag.where = word
        members, names = [], set()
        while not self.take("}"):
            if self.sees("_Static_assert"):
                self.static_assert()
                continue
            if self.tok.k == "pack":
                self.pragma()
                continue
            first = self.tok
            base, how = self.specifiers(True)
            if how["storage"]:
                self.say("syntax", f"{how['storage']} in a {kind}", first)
            if self.take(";"):
                if base.k == "struct" and base.tag.name is None:
                    members.append((None, base, None, how["align"]))
                    for inner in base.tag.by_name or ():
                        if inner in names:
                            self.say("redefinition", f"two fields {inner} in {kind} {name}", first)
                        names.add(inner)
                else:
                    self.say("pedantic", "a field with no name", first)
                continue
            while True:
                bits = None
                if self.sees(":"):
                    field, t = None, base
                else:
                    field, t = self.declarator(base, True)
                if self.take(":"):
                    width = self.conditional()
                    if width.con != 1:
                        self.say("not-constant", "a field's bits are not constant")
                    bits = width.val or 0
                    if not is_int(t) or bits > self.model.bits(t):
                        self.say("syntax", f"a field of {bits} bits in {show(t)}")
                    if t.k not in ("int", "unsigned int", "_Bool"):
                        self.say("pedantic", f"bits of {show(t)}: each compiler says how they go", field)
                if t.k == "func" or t.k == "void":
                    self.say("syntax", f"a field that is {show(t)}", field)
                    t = BAD
                elif self.model.size(t) is None and not (t.k == "array" and self.sees(";")):
                    self.say("incomplete", f"the field {field.t if field else ''} is of a type not complete yet: {show(t)}",
                             field)
                elif t.k == "array" and t.n is None:
                    self.say("pedantic", "an array of any size at the end of a structure", field)
                if field:
                    if field.t in names:
                        self.say("redefinition", f"two fields {field.t} in {kind} {name}", field)
                    names.add(field.t)
                members.append((field.t if field else None, t, bits, how["align"]))
                if not self.take(","):
                    break
            self.need(";")
        if not members:
            self.say("extension", f"{kind} {name} has no field", word)
        self.model.lay_out(tag, members, self.pack)
        return T("struct", tag=tag)

    def enumeration(self):
        word = self.need("enum")
        name = None
        if self.tok.k == "id":
            name = self.tok.t
            self.at += 1
        if not self.take("{"):
            tag = self.find_tag(name)
            if tag is None:
                self.say("incomplete", f"enum {name} is not declared", word)
                tag = Tag("enum", name, word, len(self.scopes))
                self.tags[-1][name] = tag
            return T("enum", tag=tag)
        tag = Tag("enum", name, word, len(self.scopes))
        if name:
            if name in self.tags[-1]:
                self.say("redefinition", f"enum {name} is defined twice", word)
            self.tags[-1][name] = tag
        tag.names, value = {}, 0
        while not self.take("}"):
            one = self.tok
            if one.k != "id":
                self.say("syntax", f"{one.t} in an enumeration")
                raise Stop
            self.at += 1
            if self.take("="):
                said = self.conditional()
                if said.con != 1 or said.val is None:
                    self.say("not-constant", f"the value of {one.t} is not constant", one)
                value = said.val or 0
            if not -(1 << 31) <= value < 1 << 31:
                self.say("pedantic", f"{one.t} = {value}: an enumeration's names are ints", one)
            new = Sym(one.t, INT, "enum", None, one, one.file)
            new.value = value
            self.put(one, new)
            tag.names[one.t] = value
            tag.low, tag.high = min(tag.low, value), max(tag.high, value)
            value += 1
            if not self.take(",") and not self.sees("}"):
                self.need(",")
        tag.fields = ()
        return T("enum", tag=tag)

    def declarator(self, base, named):
        """(the name's token or None, the type): what is declared from a base type. named: True must have a name, None may"""
        while True:
            if self.take("*"):
                base = ptr(base)
                while self.tok.t in QUALIFIERS:
                    base = T("ptr", base.to, q=base.q | QUALIFIERS[self.tok.t])
                    self.at += 1
            elif self.sees("__attribute__") or self.sees("__declspec"):
                self.specifiers()
            else:
                break
        name = None
        if self.sees("(") and self.nested(named):
            self.at += 1
            hole = T("bad")
            name, inner = self.declarator(hole, named)
            self.need(")")
            hole.become(self.suffix(base))
            return name, inner if inner is not hole else hole
        if self.tok.k == "id" and self.tok.t not in KEYWORDS and named is not False:
            name = self.tok
            self.at += 1
        elif named:
            self.say("syntax", f"a name is missing before {self.tok.t}")
            raise Stop
        return name, self.suffix(base)

    def nested(self, named):
        after = self.toks[self.at + 1]
        if after.t in ("*", "(", "["):
            return True
        return after.k == "id" and not self.is_type_name(after) and after.t not in KEYWORDS and named is not False

    def suffix(self, base):
        if self.take("["):
            count, where = None, self.tok
            while self.tok.t in QUALIFIERS or self.tok.t == "static":
                self.at += 1
            if not self.sees("]"):
                size = self.assignment()
                if size.con != 1 or size.val is None:
                    self.say("vla", "an array whose size is not constant", where)
                elif size.val <= 0:
                    self.say("extension", f"an array of {size.val} elements", where)
                count = size.val
            self.need("]")
            to = self.suffix(base)
            if to.k in ("func", "void"):
                self.say("syntax", f"an array of {show(to)}", where)
            elif to.k == "struct" and to.tag.fields is None or to.k == "array" and to.n is None:
                self.say("incomplete", f"an array of what is not complete: {show(to)}", where)
            return T("array", to, count)
        if self.take("("):
            params, more = None, False
            if self.take(")"):
                pass
            else:
                params = []
                self.scopes.append({})
                self.tags.append({})
                while True:
                    if self.take("..."):
                        more = True
                        break
                    first = self.tok
                    if not self.starts_declaration(first):
                        self.say("syntax", f"{first.t!r} is no parameter: a type nothing declares?", first)
                        raise Stop
                    t, how = self.specifiers()
                    if how["storage"] not in (None, "register"):
                        self.say("syntax", f"{how['storage']} on a parameter", first)
                    name, t = self.declarator(t, None)
                    if t.k == "array":
                        t = ptr(t.to)
                    elif t.k == "func":
                        t = ptr(t)
                    if t.k == "void":
                        if name or params or not self.sees(")"):
                            self.say("syntax", "a parameter that is void", first)
                        break
                    params.append((t, name))
                    if not self.take(","):
                        break
                self.scopes.pop()
                self.tags.pop()
                self.need(")")
            to = self.suffix(base)
            if to.k in ("array", "func"):
                self.say("syntax", f"a function that returns {show(to)}")
            return T("func", to, params=params, more=more)
        return base

    def type_name(self):
        t, how = self.specifiers()
        if how["storage"]:
            self.say("syntax", f"{how['storage']} in a type's name")
        return self.declarator(t, False)[1]

    def put(self, tok, sym):
        """A name in the scope it is declared in"""
        scope = self.scopes[-1]
        old = scope.get(sym.name)
        if old is None and len(self.scopes) == 1 and self.base and sym.name in self.base:
            old = self.find(sym.name)
        if old is not None:
            if old.kind != sym.kind and not {old.kind, sym.kind} <= {"var", "func"}:
                self.say("redefinition", f"{sym.name} is already something else here", tok)
            elif sym.kind == "enum" or sym.kind == "typedef" and not self.model.compatible(old.type, sym.type):
                self.say("redefinition", f"{sym.name} is defined twice", tok)
            elif len(self.scopes) > 1 and sym.storage != "extern":
                self.say("redefinition", f"{sym.name} is declared twice in the same block", tok)
        else:
            sym.deep = len(self.scopes)
            if len(self.scopes) > 2:
                for around in self.scopes[1:-1]:
                    if sym.name in around:
                        self.say("shadow", f"{sym.name} hides another of the function", tok)
        scope[sym.name] = sym
        return old

    def declare(self, name, t, how):
        """A declaration that is no function's body"""
        storage, file_level = how["storage"], len(self.scopes) == 1
        if storage == "typedef":
            self.put(name, Sym(name.t, t, "typedef", storage, name, name.file))
            return None
        if t.k == "func":
            if how["noreturn"]:
                t.noreturn = True
            self.declare_function(name, t, how, False)
            return None
        if how["inline"] or how["noreturn"]:
            self.say("syntax", f"{name.t} is no function", name)
        if t.k == "void":
            self.say("syntax", f"{name.t} is void", name)
            t = BAD
        sym = Sym(name.t, t, "var", storage, name, name.file)
        sym.static = file_level or storage in ("static", "extern")
        old = self.put(name, sym)
        if old is not None and file_level and old.kind == "var":
            if not self.model.compatible(old.type, t):
                self.say("conflicting-types", f"{name.t}: {show(t)} here and {show(old.type)} before", name)
            if storage == "static" and old.storage != "static":
                self.say("conflicting-types", f"{name.t} is static here and not before", name)
            elif old.storage == "static" and storage is None:
                self.say("conflicting-types", f"{name.t} is static before and not here", name)
            sym.used, sym.defined, sym.init = old.used, old.defined, old.init
            if t.k == "array" and t.n is None:
                sym.type = old.type
        if storage == "static" and file_level or storage != "extern":
            sym.defined = True
        value = None
        if self.sees("="):
            where = self.need("=")
            if storage == "extern":
                self.say("extern-init", f"{name.t} is extern and has a value", name)
            if sym.init:
                self.say("redefinition", f"{name.t} is given its value twice", name)
            sym.init = sym.defined = True
            value, whole = self.initializer(t, sym.static, where)
            if t.k == "array" and t.n is None:
                sym.type = whole
            if value and not sym.static and t.q & CONST and is_int(t) and value.val is not None:
                sym.constant = value.val
        if storage != "extern" and self.model.size(sym.type) is None and sym.type.k != "bad" and not (
                file_level and t.k == "array"):
            self.say("incomplete", f"{name.t} is of a type that is not complete: {show(sym.type)}", name)
        if file_level:
            self.export(sym)
        elif storage == "extern":
            self.say("nested-extern", f"{name.t} is declared inside a function", name)
        return sym, value

    def export(self, sym):
        if sym.storage == "static" or not sym.defined:
            return
        where = self.unit.defines.setdefault(sym.name, [])
        if sym.init or not where:
            where[:] = [(sym, sym.init)]

    def declare_function(self, name, t, how, body):
        storage, file_level = how["storage"], len(self.scopes) == 1
        sym = Sym(name.t, t, "func", storage, name, name.file)
        sym.static, sym.inline = True, how["inline"]
        if t.params is None and not (body and self.model.msvc):
            self.say("strict-prototypes", f"{name.t}() says nothing of its parameters: (void) is none", name)
        old = self.put(name, sym) if file_level or self.find(name.t) is None else self.find(name.t)
        if old is not None and old.kind == "func":
            if not self.model.compatible(old.type, t):
                self.say("conflicting-types", f"{name.t}: {show(t)} here and {show(old.type)} before", name)
            if storage == "static" and old.storage != "static":
                self.say("conflicting-types", f"{name.t} is static here and not before", name)
            elif old.storage == "static":
                sym.storage = "static"
            sym.used, sym.defined = old.used, old.defined
            sym.inline |= old.inline
            t.noreturn |= old.type.noreturn
        elif body and storage != "static" and name.t != "main" and not how["inline"]:
            self.say("missing-prototypes", f"{name.t} has no prototype before its definition", name)
        if not file_level:
            self.say("nested-extern", f"{name.t} is declared inside a function", name)
        return sym

    def define_function(self, name, t, how):
        if how["noreturn"]:
            t.noreturn = True
        sym = self.declare_function(name, t, how, True)
        if sym.defined:
            self.say("redefinition", f"{name.t} is defined twice", name)
        sym.defined = True
        if how["storage"] == "typedef":
            self.say("syntax", "typedef on a function's body", name)
        if t.to.k != "void" and self.model.size(t.to) is None:
            self.say("incomplete", f"{name.t} returns a type that is not complete", name)
        self.function = Function(name, sym)
        self.scopes.append({})
        self.tags.append({})
        for kind, param in t.params or ():
            if param is None:
                self.say("syntax", f"a parameter of {name.t} with no name", name)
                continue
            new = Sym(param.t, kind, "var", None, param, param.file)
            new.param = new.defined = new.init = True
            self.put(param, new)
            self.function.params.append(new)
            if self.model.size(kind) is None:
                self.say("incomplete", f"the parameter {param.t} is of a type that is not complete", param)
        self.function.body = self.compound(True)
        self.function.end = self.toks[self.at - 1]
        self.scopes.pop()
        self.tags.pop()
        for label, where in self.function.gotos:
            if label not in self.function.labels:
                self.say("undefined-label", f"goto {label}, which is not there", where)
        for label, where in self.function.labels.items():
            if label not in {g for g, _ in self.function.gotos}:
                self.say("unused-label", f"no goto leads to {label}", where)
        self.unit.functions.append(self.function)
        if sym.storage != "static" and not sym.inline:
            self.unit.defines.setdefault(sym.name, []).append((sym, True))
        elif sym.inline and sym.storage != "static":
            self.say("inline-linkage", f"{name.t} is inline and neither static nor extern: no file has its code", name)
        self.function = None

    # ---- what a variable starts with ----

    def initializer(self, t, lasts, where):
        """The value a declaration gives: (its node, the type with an array's size)"""
        if self.sees("{"):
            start = self.need("{")
            return self.listed(t, lasts, start)
        value = self.assignment()
        if t.k == "array":
            if value.op == "str" and self.string_fits(t, value, where):
                return value, T("array", t.to, t.n if t.n is not None else value.t.n)
            self.say("incompatible-pointer", f"an array started with {show(value.t)}", where)
            return value, t
        self.given(t, value, where, "the value it starts with")
        if lasts:
            self.constant_start(value, where)
        return value, t

    def constant_start(self, value, where):
        if value.op == "bad" or self.rvalue(value).con:
            return
        self.say("not-constant", "what lasts starts with a value that is not constant", where)

    def string_fits(self, t, value, where):
        if bare(t.to).k not in ("char", "signed char", "unsigned char"):
            return False
        if t.n is not None and value.t.n - 1 > t.n:
            self.say("init-excess", f"a text of {value.t.n} bytes in an array of {t.n}", where)
        elif t.n is not None and value.t.n - 1 == t.n:
            self.say("unterminated", f"a text that leaves no place for its end in an array of {t.n}", where)
        return True

    def listed(self, t, lasts, start):
        """A list in braces, after its {"""
        items = []
        if self.sees("}"):
            self.say("extension", "an empty list of values: C23's", start)
            self.at += 1
            return N("init", t, start, tuple(items)), t
        if t.k not in ("array", "struct"):
            value = self.initializer(t, lasts, start)[0]
            self.take(",")
            if not self.sees("}"):
                self.say("init-excess", "more values than the variable takes", self.tok)
                while not self.sees("}"):
                    self.assignment()
                    self.take(",")
            self.need("}")
            return value, t
        zero = self.tok.t == "0" and self.toks[self.at + 1].t == "}"
        if t.k == "array" and self.tok.k == "str" and bare(t.to).k in ("char", "signed char", "unsigned char"):
            value = self.assignment()
            self.string_fits(t, value, start)
            self.take(",")
            self.need("}")
            return value, T("array", t.to, t.n if t.n is not None else value.t.n)
        at, most, named, seen = 0, 0, False, set()
        while not self.sees("}"):
            kind, how = None, self.tok
            if self.sees(".") or self.sees("["):
                named = True
                at, kind = self.designated(t)
            if kind is None:
                kind = self.member_at(t, at)
                if kind is None:
                    self.say("init-excess", f"more values than {show(t)} has", how)
                    kind = BAD
            if at in seen and t.k == "array" | (t.k == "struct"):
                self.say("override-init", f"the value {at} is given twice", how)
            seen.add(at)
            items.append((at, self.element(kind, lasts, how, zero)))
            at += 1
            most = max(most, at)
            if not self.take(","):
                break
        self.need("}")
        if t.k == "array" and t.n is None:
            t = T("array", t.to, most)
        elif t.k == "struct" and t.tag.kind == "struct" and not named and not zero and t.tag.fields and most < len(t.tag.fields):
            left = t.tag.fields[most]
            self.say("missing-field", f"{show(t)} is given no {left.name}", start)
        return N("init", t, start, tuple(v for _, v in items), x=items), t

    def member_at(self, t, at):
        if t.k == "array":
            return t.to if t.n is None or at < t.n else None
        fields = t.tag.fields
        if fields is None:
            self.say("incomplete", f"values for {show(t)}, which is not complete")
            return BAD
        if t.tag.kind == "union":
            return fields[0].type if at == 0 and fields else None
        return fields[at].type if at < len(fields) else None

    def designated(self, t):
        """[number] or .field, and what follows them, up to the =: (its number, its type)"""
        first, kind = None, t
        while self.sees(".") or self.sees("["):
            if self.take("["):
                index = self.conditional()
                self.need("]")
                if kind.k != "array":
                    self.say("syntax", "[ ] in the values of what is no array")
                    raise Stop
                if index.con != 1:
                    self.say("not-constant", "the number of a value is not constant")
                number = index.val or 0
                if kind.n is not None and not 0 <= number < kind.n:
                    self.say("init-excess", f"the value {number} of an array of {kind.n}")
                kind = kind.to
            else:
                self.at += 1
                name = self.tok.t
                self.at += 1
                if kind.k != "struct" or not kind.tag.fields or name not in kind.tag.by_name:
                    self.say("no-member", f"{show(kind)} has no field {name}")
                    raise Stop
                number = next((n for n, f in enumerate(kind.tag.fields) if f.name == name), 0)
                kind = kind.tag.by_name[name].type
            if first is None:
                first = number
        self.need("=")
        return first, kind

    def element(self, t, lasts, where, zero=False):
        if self.sees("{"):
            start = self.need("{")
            if is_scalar(t) and not zero:
                self.say("scalar-braces", f"braces around the value of {show(t)}", start)
            return self.listed(t, lasts, start)[0]
        value = self.assignment()
        return self.filled(t, value, lasts, where, zero)

    def filled(self, t, value, lasts, where, zero=False):
        """One element from the values of the list that is open, with no braces of its own"""
        if t.k == "array" and value.op == "str" and self.string_fits(t, value, where):
            return value
        if t.k == "struct" and value.t.k == "struct":
            self.given(t, value, where, "a value of the list")
            if lasts:
                self.constant_start(value, where)
            return value
        if t.k not in ("array", "struct"):
            self.given(t, value, where, "a value of the list")
            if lasts:
                self.constant_start(value, where)
            return value
        if not zero:
            self.say("missing-braces", f"the values of {show(t)} have no braces of their own", where)
        held, at = [self.filled(self.member_at(t, 0) or BAD, value, lasts, where, zero)], 1
        while self.sees(",") and self.toks[self.at + 1].t not in ("}", ".", "[") and self.member_at(t, at) is not None:
            if t.k == "array" and t.n is None:
                break
            self.at += 1
            held.append(self.element(self.member_at(t, at), lasts, self.tok, zero))
            at += 1
        return N("init", t, where, tuple(held), x=list(enumerate(held)))

    # ---- expressions: what they do to types ----

    def rvalue(self, n):
        """What an expression is where its value is asked for: an array is its first element's place, a function its own"""
        if n.t.k == "array":
            new = N("decay", ptr(n.t.to), n.tok, (n,), con=2 if n.place else 0)
            return new
        if n.t.k == "func":
            return N("decay", ptr(n.t), n.tok, (n,), con=2)
        return n

    def value_range(self, n):
        """The least and the most an integer expression can be, or None"""
        if n.val is not None:
            return n.val, n.val
        if not is_int(n.t):
            return None
        whole = self.model.range(n.t)
        if n.op == "cast" or n.op == "assign" and n.x == "=":
            inner = self.value_range(n.a[-1])
            return inner if inner and whole[0] <= inner[0] and inner[1] <= whole[1] else whole
        if n.op == "cond":
            one, two = self.value_range(n.a[1]), self.value_range(n.a[2])
            if one and two:
                return max(whole[0], min(one[0], two[0])), min(whole[1], max(one[1], two[1]))
        if n.op in ("logic", "not") or n.op == "bin" and n.x in COMPARES:
            return 0, 1
        if n.op == "member" and n.bits:
            return (0, (1 << n.bits) - 1) if not self.model.signed(n.t) else (-(1 << n.bits - 1), (1 << n.bits - 1) - 1)
        if n.op == "bin":
            one, two = self.value_range(n.a[0]), self.value_range(n.a[1])
            if one is None or two is None:
                return whole
            found = None
            if n.x == "&":
                tops = [r[1] for r in (one, two) if r[0] >= 0]
                found = (0, min(tops)) if tops else None
            elif n.x in "|^" and one[0] >= 0 and two[0] >= 0:
                found = 0, (1 << max(one[1].bit_length(), two[1].bit_length())) - 1
            elif n.x == ">>" and one[0] >= 0 and two[0] == two[1] and 0 <= two[0] < 64:
                found = one[0] >> two[0], one[1] >> two[0]
            elif n.x == "<<" and one[0] >= 0 and 0 <= two[0] <= two[1] < 64:
                found = one[0] << two[0], one[1] << two[1]
            elif n.x == "+":
                found = one[0] + two[0], one[1] + two[1]
            elif n.x == "-":
                found = one[0] - two[1], one[1] - two[0]
            elif n.x == "*":
                ends = [a * b for a in one for b in two]
                found = min(ends), max(ends)
            elif n.x == "%" and one[0] >= 0 and two[0] > 0:
                found = 0, min(one[1], two[1] - 1)
            elif n.x == "/" and one[0] >= 0 and two[0] > 0:
                found = one[0] // two[1], one[1] // two[0]
            if found and whole[0] <= found[0] and found[1] <= whole[1]:
                return found
        return whole

    def given(self, t, n, where, what):
        """A value put in what is of a type: an assignment, an argument, what a function gives back"""
        n = self.rvalue(n)
        f = n.t
        if "bad" in (t.k, f.k):
            return
        if f.k == "void":
            self.say("void-value", f"{what} is what gives nothing back (void)", where)
        elif t.k == "_Bool" and is_scalar(f):
            pass
        elif is_number(t) and is_number(f):
            self.narrowed(t, n, where, what)
        elif t.k == "ptr" and f.k == "ptr":
            self.pointed(t, n, where, what)
            self.unpacked(t, n, where)
        elif t.k == "ptr" and is_int(f):
            if not n.null:
                self.say("int-conversion", f"{what}: a pointer {show(t)} from an integer, {show(f)}", where)
        elif is_int(t) and f.k == "ptr":
            self.say("int-conversion", f"{what}: an integer {show(t)} from a pointer, {show(f)}", where)
        elif t.k == "struct" and f.k == "struct" and self.model.compatible(bare(t), bare(f)):
            if t.tag.fields is None:
                self.say("incomplete", f"{what} is {show(t)}, which is not complete", where)
        else:
            self.say("incompatible", f"{what}: {show(t)} from {show(f)}", where)

    def pointed(self, t, n, where, what):
        f = n.t
        if n.null:
            return
        one, two = t.to, f.to
        if two.q & ~one.q & (CONST | VOLATILE) and one.k != "func":
            self.say("discarded-qualifiers", f"{what}: {show(t)} from {show(f)} loses the const", where)
        one, two = bare(one) if one.k != "array" else one, bare(two) if two.k != "array" else two
        if self.model.compatible(one, two, False):
            return
        if "void" in (one.k, two.k):
            if "func" in (one.k, two.k):
                self.say("pedantic", f"{what}: a pointer to a function and void *", where)
            return
        if is_int(one) and is_int(two) and one.k in INTS and two.k in INTS and self.model.sizes[one.k] == \
                self.model.sizes[two.k] and (INTS[one.k][0] == INTS[two.k][0]):
            self.say("pointer-sign", f"{what}: {show(t)} from {show(f)}", where)
            return
        self.say("incompatible-pointer", f"{what}: {show(t)} from {show(f)}", where)

    def narrowed(self, t, n, where, what):
        f = n.t
        if t.k in FLOATS or f.k in FLOATS:
            if f.k in FLOATS and t.k not in FLOATS and n.val is None:
                self.say("msvc-narrow", f"{what}: {show(t)} from {show(f)}", where)
            return
        low, high = self.model.range(t)
        if n.val is not None and n.con == 1:
            if low <= n.val <= high:
                return
            bits = self.model.bits(t)
            if (n.val < -(1 << bits - 1)) if low == 0 else (n.val >= 1 << bits or n.val < low):
                self.say("overflow", f"{what}: {n.val} does not fit in {show(t)}", where)
            elif low == 0 and n.val > high:
                self.say("overflow", f"{what}: {n.val} does not fit in {show(t)}", where)
            elif low < 0 and self.model.bits(f) != bits:
                self.say("msvc-truncated", f"{what}: {n.val} does not fit in {show(t)}, and becomes "
                         f"{self.model.wrap(n.val, t)}", where)
            return
        size, had = self.model.sizes[t.k], self.model.sizes[f.k]
        found = self.value_range(n)
        if size < had and found and not (low <= found[0] and found[1] <= high):
            if had == 8:
                self.say("msvc-narrow", f"{what}: {show(t)} from {show(f)}", where)
            else:
                self.say("narrow", f"{what}: {show(t)} from {show(f)}", where)

    def scalar(self, n, where, what):
        n = self.rvalue(n)
        if not is_scalar(n.t) and n.t.k != "bad":
            self.say("incompatible", f"{what} is {show(n.t)}", where)
        return n

    def condition(self, n, where):
        """The test of an if, a loop, ?:, !, && and ||"""
        if n.op == "assign" and n.x == "=" and not n.par:
            self.say("parentheses", "an assignment as a test, with no parentheses of its own", where)
        plain = n
        if plain.op == "addr" or n.t.k == "func" and n.op == "var" or n.t.k == "array" and n.op != "str":
            if not (plain.op == "addr" and plain.a[0].op == "deref"):
                self.say("address", "a test of an address that is never NULL", where)
        if n.op == "bin" and n.x == "<<" and n.val is None:
            self.say("int-in-bool", "a << as a test", where)
        return self.scalar(n, where, "a test")

    def unary(self, op, n, tok):
        raw = n
        if op == "!":
            n = self.condition(n, tok) if n.op != "assign" else self.scalar(n, tok, "what ! asks")
            return N("not", INT, tok, (n,), val=int(not n.val) if n.val is not None else None, con=n.con and 1 if n.val
                     is not None else 0)
        n = self.rvalue(n)
        if n.t.k == "bad":
            return n
        if not is_number(n.t) or op == "~" and n.t.k in FLOATS:
            self.say("incompatible", f"{op} of {show(n.t)}", tok)
            return N("bad", BAD, tok)
        t = self.model.promoted(n.t) if is_int(n.t) else bare(n.t)
        val = None
        if n.val is not None:
            exact = {"-": -n.val, "+": n.val, "~": ~n.val}[op]
            val = self.model.wrap(exact, t)
            if val != exact and self.model.signed(t):
                self.say("overflow", f"{op}{n.val} does not fit in {show(t)}", tok)
        if op == "-" and is_int(t) and not self.model.signed(t):
            self.say("msvc-minus", f"a - before what has no sign, {show(t)}", tok)
        if op == "~" and raw.t.k == "_Bool":
            self.say("bool-operation", "~ of a bool", tok)
        return N("un", t, tok, (n,), x=op, val=val, con=n.con)

    def warn_parentheses(self, op, one, two, tok):
        """GCC's -Wparentheses, as its c-family/c-warn.cc has it"""
        def is_op(n, *ops):
            return n.op in ("bin", "logic") and not n.par and n.x in ops
        for n in (one, two):
            if op == "||" and is_op(n, "&&"):
                self.say("parentheses", "&& inside || with no parentheses", tok)
            elif op in ("<<", ">>") and is_op(n, "+", "-"):
                self.say("parentheses", f"{n.x} inside {op} with no parentheses", tok)
            elif op == "|" and (is_op(n, "&", "^", "+", "-") or is_op(n, *COMPARES)):
                self.say("parentheses", f"{n.x} inside | with no parentheses", tok)
            elif op == "^" and (is_op(n, "&", "+", "-") or is_op(n, *COMPARES)):
                self.say("parentheses", f"{n.x} inside ^ with no parentheses", tok)
            elif op == "&" and (is_op(n, "+", "-") or is_op(n, *COMPARES)):
                self.say("parentheses", f"{n.x} inside & with no parentheses", tok)
            elif op in ("==", "!=") and is_op(n, *COMPARES):
                self.say("parentheses", f"{n.x} inside {op} with no parentheses", tok)
            elif op in ("<", ">", "<=", ">=") and is_op(n, "<", ">", "<=", ">="):
                self.say("parentheses", f"{n.x} inside {op}: not what mathematics means", tok)
        if one.op == "not" and not one.par and op in COMPARES | {"&", "|"} and one.a[0].t.k != "_Bool":
            if op in COMPARES and not (two.t.k == "_Bool" or two.op in ("not", "logic") or two.op == "bin" and
                                       two.x in COMPARES):
                self.say("logical-not", f"! is only of the left side of {op}", tok)
            elif op == "&" and two.op != "not" and not (two.op == "bin" and two.x in COMPARES or two.op == "logic"):
                self.say("parentheses", "! is only of the left side of &", tok)

    def binary(self, op, one, two, tok):
        self.warn_parentheses(op, one, two, tok)
        model = self.model
        if op in ("&&", "||"):
            one, two = self.condition(one, tok), self.condition(two, tok)
            val = None
            if one.val is not None and two.val is not None:
                val = int(bool(one.val) and bool(two.val)) if op == "&&" else int(bool(one.val) or bool(two.val))
            return N("logic", INT, tok, (one, two), x=op, val=val, con=min(one.con, two.con, 1) if val is not None else 0)
        one, two = self.rvalue(one), self.rvalue(two)
        a, b = one.t, two.t
        if "bad" in (a.k, b.k):
            return N("bad", INT if op in COMPARES else BAD, tok, (one, two))
        if op in COMPARES:
            return self.compare(op, one, two, tok)
        if a.k == "ptr" or b.k == "ptr":
            if op == "+" and a.k != "ptr":
                one, two, a, b = two, one, b, a
            if op in "+-" and a.k == "ptr" and is_int(b):
                self.steps(a, tok)
                return N("bin", bare(a), tok, (one, two), x=op, con=2 if one.con and two.con == 1 else 0)
            if op == "-" and b.k == "ptr":
                self.steps(a, tok)
                if not model.compatible(bare(a.to), bare(b.to), False):
                    self.say("incompatible-pointer", f"{show(a)} less {show(b)}", tok)
                return N("bin", model.ptrdiff_t, tok, (one, two), x=op)
            self.say("incompatible", f"{show(a)} {op} {show(b)}", tok)
            return N("bad", BAD, tok)
        if not is_number(a) or not is_number(b) or op in ("%", "&", "|", "^", "<<", ">>") and not (is_int(a) and is_int(b)):
            self.say("incompatible", f"{show(a)} {op} {show(b)}", tok)
            return N("bad", BAD, tok)
        t = model.promoted(a) if op in ("<<", ">>") else model.usual(a, b)
        con, val = min(one.con, two.con), None
        if op in ("<<", ">>") and two.val is not None and not 0 <= two.val < model.bits(t):
            self.say("shift-count", f"{op} by {two.val} of {show(t)}", tok)
            return N("bin", t, tok, (one, two), x=op)
        if op in "/%" and two.val == 0:
            self.say("div-by-zero", "a division by 0", tok)
            return N("bin", t, tok, (one, two), x=op)
        if one.val is not None and two.val is not None and is_int(t):
            x, y = (one.val, two.val) if op in ("<<", ">>") else (model.wrap(one.val, t), model.wrap(two.val, t))
            exact = {"+": lambda: x + y, "-": lambda: x - y, "*": lambda: x * y, "&": lambda: x & y, "|": lambda: x | y,
                     "^": lambda: x ^ y, "<<": lambda: x << y, ">>": lambda: x >> y,
                     "/": lambda: abs(x) // abs(y) * (1 if (x < 0) == (y < 0) else -1),
                     "%": lambda: abs(x) % abs(y) * (-1 if x < 0 else 1)}[op]()
            val = model.wrap(exact, t)
            if val != exact and model.signed(t):
                self.say("overflow", f"{x} {op} {y} does not fit in {show(t)}", tok)
        return N("bin", t, tok, (one, two), x=op, val=val, con=con)

    def steps(self, t, tok):
        if t.to.k in ("void", "func"):
            self.say("pointer-arith", f"arithmetic on {show(t)}", tok)
        elif self.model.size(t.to) is None:
            self.say("incomplete", f"arithmetic on {show(t)}, which is not complete", tok)

    def compare(self, op, one, two, tok):
        model, a, b = self.model, one.t, two.t
        if a.k == "ptr" or b.k == "ptr":
            if a.k == "ptr" and b.k == "ptr":
                if not (one.null or two.null or "void" in (a.to.k, b.to.k) or model.compatible(bare(a.to), bare(b.to), False)):
                    self.say("distinct-pointers", f"{show(a)} {op} {show(b)}", tok)
                for n in (one, two):
                    other = two if n is one else one
                    if other.null and (n.op == "addr" and n.a[0].op != "deref" or n.op == "decay" and n.a[0].op in (
                            "var", "member")) and not (n.op == "addr" and n.a[0].op == "index"):
                        self.say("address", f"an address that is never NULL is compared with it by {op}", tok)
            elif not (one.null or two.null) and is_scalar(a) and is_scalar(b):
                self.say("pointer-integer", f"{show(a)} {op} {show(b)}", tok)
            elif not (is_scalar(a) and is_scalar(b)):
                self.say("incompatible", f"{show(a)} {op} {show(b)}", tok)
            elif op not in ("==", "!="):
                self.say("pointer-integer", f"{show(a)} {op} {show(b)}", tok)
            return N("bin", INT, tok, (one, two), x=op)
        if not is_number(a) or not is_number(b):
            self.say("incompatible", f"{show(a)} {op} {show(b)}", tok)
            return N("bad", INT, tok)
        t = model.usual(a, b)
        val = None
        if is_int(t):
            x, y = self.value_range(one), self.value_range(two)
            if not model.signed(t):
                for n, r in ((one, x), (two, y)):
                    if model.signed(n.t) and r[0] < 0 and model.sizes[n.t.k] <= model.sizes[t.k]:
                        if n.val is not None and n.val < 0 or n.val is None:
                            self.say("sign-compare" if op in ("==", "!=") else "sign-order",
                                     f"{show(a)} {op} {show(b)}: one has a sign and the other has none", tok)
                        x = y = None
                        break
            if one.val is not None and two.val is not None:
                m, n = model.wrap(one.val, t), model.wrap(two.val, t)
                val = int({"==": m == n, "!=": m != n, "<": m < n, ">": m > n, "<=": m <= n, ">=": m >= n}[op])
            elif x and y:
                always = None
                if x[1] < y[0]:
                    always = op in ("!=", "<", "<=")
                elif x[0] > y[1]:
                    always = op in ("!=", ">", ">=")
                elif x[1] == y[0] and op in ("<=", ">"):
                    always = op == "<="
                elif x[0] == y[1] and op in (">=", "<"):
                    always = op == ">="
                if always is not None:
                    self.say("type-limits", f"{show(a)} {op} {show(b)} is always {'true' if always else 'false'}: "
                             f"{x[0]}..{x[1]} {op} {y[0]}..{y[1]}", tok)
        return N("bin", INT, tok, (one, two), x=op, val=val, con=min(one.con, two.con, 1) if val is not None else 0)

    def cast(self, t, n, tok):
        n = self.rvalue(n)
        f = n.t
        if "bad" in (t.k, f.k):
            return N("bad", t, tok, (n,))
        if t.k == "void":
            return N("cast", VOID, tok, (n,))
        if not is_scalar(t) or not is_scalar(f):
            self.say("incompatible", f"({show(t)}) of {show(f)}", tok)
            return N("bad", BAD, tok)
        val, con = None, n.con
        if is_int(t) and is_int(f):
            val = self.model.wrap(n.val, t) if n.val is not None else None
        elif t.k == "ptr" and is_int(f):
            con = 2 if n.con else 0
            if n.val is None and self.model.sizes[f.k] != self.model.pointer:
                self.say("int-to-pointer", f"({show(t)}) of {show(f)}, of another size", tok)
        elif is_int(t) and f.k == "ptr":
            if t.k != "_Bool" and self.model.sizes[t.k] != self.model.pointer:
                self.say("pointer-to-int", f"({show(t)}) of {show(f)}, of another size", tok)
                con = 0
        elif t.k == "ptr" and f.k == "ptr":
            self.unpacked(t, n, tok)
            if f.to.q & ~t.to.q & CONST and f.to.k != "func":
                self.say("cast-qual", f"({show(t)}) of {show(f)} takes the const off", tok)
            if (t.to.k == "func") != (f.to.k == "func"):
                self.say("pedantic", f"({show(t)}) of {show(f)}: a function's pointer and an object's", tok)
            elif t.to.k == "func" and not self.model.compatible(t.to, f.to):
                self.say("cast-function-type", f"({show(t)}) of {show(f)}", tok)
            else:
                here, there = self.model.align(t.to), self.model.align(f.to)
                if here > there and t.to.k not in ("void", "func") and f.to.k != "void" and not n.null:
                    self.say("cast-align", f"({show(t)}) of {show(f)}: {here} bytes of alignment from {there}", tok)
        elif t.k == "ptr" or f.k == "ptr":
            self.say("incompatible", f"({show(t)}) of {show(f)}", tok)
        elif is_int(t):
            con = min(con, 1) if n.op == "num" else 0
        new = N("cast", bare(t), tok, (n,), val=val, con=con)
        if t.k == "ptr" and t.to.k == "void" and not t.to.q and n.con == 1 and n.val == 0:
            new.null = True
        return new

    # ---- expressions: reading them ----

    def expression(self):
        one = self.assignment()
        while self.sees(","):
            tok = self.need(",")
            two = self.rvalue(self.assignment())
            if not effect(one):
                self.say("unused-value", "the left side of a comma does nothing", tok)
            one = N("comma", two.t, tok, (one, two))
        return one

    def assignment(self):
        start = self.tok
        one = self.conditional()
        tok = self.tok
        if tok.k != "op" or tok.t not in ASSIGNS:
            return one
        self.at += 1
        two = self.assignment()
        self.changes(one, tok)
        if tok.t == "=":
            if one.t.k != "bad":
                self.given(one.t, two, tok, "an assignment")
        else:
            op = tok.t[:-1]
            made = self.binary(op, unwarned(one), unwarned(two, op), tok)
            if made.op != "bad" and is_int(one.t) and is_int(made.t):
                model = self.model
                if model.sizes[one.t.k] < model.sizes[made.t.k] and (found := self.value_range(two)) and not (
                        model.range(one.t)[0] <= found[0] and found[1] <= model.range(one.t)[1]) and two.val is None:
                    self.say("msvc-narrow" if model.sizes[made.t.k] == 8 else "narrow",
                             f"{tok.t}: {show(one.t)} from {show(made.t)}", tok)
        new = N("assign", bare(one.t), tok, (one, self.rvalue(two)), x=tok.t)
        del start
        return new

    def changes(self, n, tok):
        if n.t.k == "bad":
            return
        if not n.lv or n.t.k in ("array", "func"):
            self.say("not-lvalue", f"what {tok.t} changes is no variable", tok)
        elif n.t.q & CONST:
            self.say("assign-const", f"{tok.t} on what is const, {show(n.t)}", tok)
        elif n.t.k == "struct" and any(f.type.q & CONST for f in n.t.tag.fields or ()):
            self.say("assign-const", f"{tok.t} on {show(n.t)}, which has a const field", tok)

    def conditional(self):
        test = self.level(1)
        if not self.sees("?"):
            return test
        tok = self.need("?")
        test = self.condition(test, tok)
        if self.sees(":"):
            self.say("extension", "?: with nothing in between is GCC's", tok)
            raise Stop
        one = self.rvalue(self.expression())
        self.need(":")
        two = self.rvalue(self.conditional())
        a, b = one.t, two.t
        if "bad" in (a.k, b.k):
            return N("bad", BAD, tok, (test, one, two))
        if is_number(a) and is_number(b):
            t = self.model.usual(a, b)
            if is_int(t) and not self.model.signed(t):
                for n in (one, two):
                    r = self.value_range(n)
                    if self.model.signed(n.t) and r[0] < 0 and not (n.val is not None and n.val >= 0):
                        self.say("sign-compare", f"?: of {show(a)} and {show(b)}: one has a sign and the other has none", tok)
        elif a.k == "void" and b.k == "void":
            t = VOID
        elif a.k == "struct" and b.k == "struct" and self.model.compatible(bare(a), bare(b)):
            t = bare(a)
        elif a.k == "ptr" and b.k == "ptr":
            q = a.to.q | b.to.q
            if one.null or two.null:
                t = b if one.null else a
            elif "void" in (a.to.k, b.to.k):
                t = ptr(qualified(VOID, q))
            else:
                if not self.model.compatible(bare(a.to), bare(b.to), False):
                    self.say("incompatible-pointer", f"?: of {show(a)} and {show(b)}", tok)
                t = ptr(qualified(a.to, q))
        elif a.k == "ptr" and two.null or b.k == "ptr" and one.null:
            t = a if a.k == "ptr" else b
        elif a.k == "ptr" and is_int(b) or b.k == "ptr" and is_int(a):
            self.say("int-conversion", f"?: of {show(a)} and {show(b)}", tok)
            t = a if a.k == "ptr" else b
        else:
            self.say("incompatible", f"?: of {show(a)} and {show(b)}", tok)
            t = BAD
        val = None
        if test.val is not None and is_int(t):
            val = (one if test.val else two).val
            val = self.model.wrap(val, t) if val is not None else None
        return N("cond", bare(t), tok, (test, one, two), val=val, con=min(test.con, one.con, two.con))

    def level(self, low):
        one = self.unary_expression()
        while True:
            tok = self.toks[self.at]
            high = LEVELS.get(tok.t, 0) if tok.k == "op" else 0
            if high < low or not high:
                return one
            self.at += 1
            two = self.level(high + 1)
            one = self.binary(tok.t, one, two, tok)

    def unary_expression(self):
        tok = self.toks[self.at]
        if tok.k == "op":
            text = tok.t
            if text in ("++", "--"):
                self.at += 1
                return self.stepped(self.unary_expression(), tok, "before")
            if text == "&":
                self.at += 1
                return self.address(self.cast_expression(), tok)
            if text == "*":
                self.at += 1
                return self.pointed_by(self.rvalue(self.cast_expression()), tok)
            if text in "-+~!":
                self.at += 1
                return self.unary(text, self.cast_expression(), tok)
            if text == "(":
                return self.cast_expression()
        elif tok.k == "id":
            if tok.t in ("sizeof", "_Alignof"):
                self.at += 1
                if self.sees("(") and self.is_type_name(self.toks[self.at + 1]):
                    self.at += 1
                    t = self.type_name()
                    self.need(")")
                    if self.sees("{"):
                        self.say("syntax", "sizeof of a list of values")
                        raise Stop
                    of = None
                else:
                    of = self.unary_expression()
                    t = of.t
                if t.k in ("void", "func"):
                    self.say("pointer-arith", f"sizeof of {show(t)}", tok)
                size = self.model.size(t) if tok.t == "sizeof" else self.model.align(t)
                if size is None and t.k != "bad":
                    self.say("incomplete", f"sizeof of {show(t)}, which is not complete", tok)
                if of is not None and of.bits:
                    self.say("incompatible", "sizeof of some bits of a field", tok)
                return N("sizeof", self.model.size_t, tok, (), x=of, val=size, con=1)
            if tok.t == "_Generic":
                self.say("extension", "_Generic is not read here")
                raise Stop
        return self.postfix()

    def cast_expression(self):
        tok = self.toks[self.at]
        if tok.t == "(" and tok.k == "op" and self.is_type_name(self.toks[self.at + 1]):
            self.at += 1
            t = self.type_name()
            self.need(")")
            if self.sees("{"):
                start = self.need("{")
                inside = self.function is not None
                value, t = self.listed(t, not inside, start)
                made = N("compound", t, tok, (value,), lv=True, place=not inside)
                return self.after(made)
            return self.cast(t, self.cast_expression(), tok)
        return self.unary_expression() if not (tok.t == "(" and tok.k == "op") else self.postfix()

    def stepped(self, n, tok, when):
        self.changes(n, tok)
        if n.t.k == "ptr":
            self.steps(n.t, tok)
        elif not is_number(n.t) and n.t.k != "bad":
            self.say("incompatible", f"{tok.t} of {show(n.t)}", tok)
        elif n.t.k == "_Bool":
            self.say("bool-operation", f"{tok.t} of a bool", tok)
        return N("step", bare(n.t), tok, (n,), x=(tok.t, when))

    def address(self, n, tok):
        if n.t.k == "bad":
            return n
        if n.t.k == "func":
            return N("addr", ptr(n.t), tok, (n,), con=2)
        if not n.lv:
            self.say("not-lvalue", "& of what is no variable", tok)
            return N("bad", BAD, tok)
        if n.bits:
            self.say("incompatible", "& of some bits of a field", tok)
        if n.op == "var" and n.x.storage == "register":
            self.say("incompatible", f"& of {n.x.name}, which is register", tok)
        if n.op == "member" and n.x[1] is not None:
            holder = n.a[0].t.tag
            if holder.align < self.model.align(n.t) and not (n.x[2] % self.model.align(n.t) == 0 and holder.align >=
                                                             self.model.align(n.t)):
                return N("addr", ptr(n.t), tok, (n,), x="packed", con=2 if n.place else 0)
        return N("addr", ptr(n.t), tok, (n,), con=2 if n.place else 0)

    def unpacked(self, t, n, tok):
        """The place of a packed structure's field, taken as that of what is always at a whole place"""
        if n.op == "addr" and n.x == "packed" and self.model.align(t.to) > 1 and t.to.k != "void":
            field = n.a[0]
            self.say("packed-address", f"& of the field {field.x[0]} of a packed structure as {show(t)}", tok)

    def pointed_by(self, n, tok):
        if n.t.k == "bad":
            return n
        if n.t.k != "ptr":
            self.say("incompatible", f"* of {show(n.t)}", tok)
            return N("bad", BAD, tok)
        if n.t.to.k == "void":
            self.say("void-value", "* of a void *", tok)
            return N("bad", BAD, tok)
        if n.null or n.op == "cast" and n.a[0].null:
            self.say("null-read", "* of NULL", tok)
        return N("deref", n.t.to, tok, (n,), lv=n.t.to.k != "func", place=n.con == 2)

    def postfix(self):
        return self.after(self.primary())

    def after(self, n):
        while True:
            tok = self.toks[self.at]
            if tok.k != "op":
                return n
            text = tok.t
            if text == "(":
                self.at += 1
                n = self.call(n, tok)
            elif text == "[":
                self.at += 1
                index = self.rvalue(self.expression())
                self.need("]")
                n = self.indexed(n, index, tok)
            elif text in (".", "->"):
                self.at += 1
                name = self.tok
                self.at += 1
                n = self.member(n, name, text == "->", tok)
            elif text in ("++", "--"):
                self.at += 1
                n = self.stepped(n, tok, "after")
            else:
                return n

    def indexed(self, n, index, tok):
        array = n
        n = self.rvalue(n)
        if is_int(n.t) and index.t.k == "ptr":
            n, index = index, n
        if "bad" in (n.t.k, index.t.k):
            return N("bad", BAD, tok, (n, index))
        if n.t.k != "ptr" or not is_int(index.t):
            self.say("incompatible", f"{show(n.t)}[{show(index.t)}]", tok)
            return N("bad", BAD, tok)
        self.steps(n.t, tok)
        if bare(index.t).k == "char":
            self.say("char-subscripts", "an index that is a char, with a sign or not", tok)
        if array.t.k == "array" and array.t.n is not None and index.val is not None and not 0 <= index.val < array.t.n:
            self.say("array-bounds", f"the element {index.val} of an array of {array.t.n}", tok)
        return N("index", n.t.to, tok, (n, index), lv=n.t.to.k != "func", place=n.con == 2 and index.con == 1)

    def member(self, n, name, arrow, tok):
        if arrow:
            n = self.rvalue(n)
            if n.t.k == "bad":
                return n
            if n.t.k != "ptr" or n.t.to.k != "struct":
                self.say("incompatible", f"-> of {show(n.t)}", tok)
                return N("bad", BAD, tok)
            n = N("deref", n.t.to, tok, (n,), lv=True, place=n.con == 2)
        if n.t.k == "bad":
            return n
        if n.t.k != "struct":
            self.say("incompatible", f". of {show(n.t)}", tok)
            return N("bad", BAD, tok)
        if n.t.tag.fields is None:
            self.say("incomplete", f"a field of {show(n.t)}, which is not complete", tok)
            return N("bad", BAD, tok)
        field = n.t.tag.by_name.get(name.t)
        if field is None:
            self.say("no-member", f"{show(n.t)} has no field {name.t}", name)
            return N("bad", BAD, tok)
        t = qualified(field.type, n.t.q & (CONST | VOLATILE)) if n.t.q else field.type
        new = N("member", t, name, (n,), x=(name.t, field, field.at), lv=n.lv, place=n.place)
        new.bits = field.bits
        return new

    def call(self, n, tok):
        args = []
        if not self.take(")"):
            while True:
                args.append(self.assignment())
                if not self.take(","):
                    break
            self.need(")")
        n = self.rvalue(n)
        if n.t.k == "bad":
            return N("bad", BAD, tok, tuple(args))
        if n.t.k != "ptr" or n.t.to.k != "func":
            self.say("incompatible", f"a call of what is no function: {show(n.t)}", tok)
            return N("bad", BAD, tok, tuple(args))
        t = n.t.to
        name = n.a[0].x.name if n.op == "decay" and n.a[0].op == "var" else None
        said = name or "the function"
        if t.params is None:
            if args:
                self.say("strict-prototypes", f"{said} is given arguments and says nothing of them", tok)
        elif len(args) < len(t.params) or len(args) > len(t.params) and not t.more:
            self.say("call-count", f"{said} takes {len(t.params)} arguments and is given {len(args)}", tok)
        else:
            for number, ((kind, _), arg) in enumerate(zip(t.params, args), 1):
                self.given(bare(kind), arg, tok, f"argument {number} of {said}")
            for arg in args[len(t.params):]:
                if self.rvalue(arg).t.k in ("void", "struct"):
                    self.say("incompatible", f"{show(arg.t)} among the arguments of {said} that have no type", tok)
        args = tuple(self.rvalue(a) for a in args)
        new = N("call", bare(t.to) if t.to.k != "void" else VOID, tok, (n, *args), x=name)
        if name in FORMATS and t.more:
            self.format(name, args, tok)
        return new

    def primary(self):
        tok = self.toks[self.at]
        self.at += 1
        if tok.k == "id":
            if tok.t == "__builtin_offsetof":
                return self.offsetof(tok)
            if tok.t in ("__assume", "__builtin_unreachable"):
                if self.model.msvc != (tok.t == "__assume"):
                    self.say("extension", f"{tok.t} is another compiler's", tok)
                self.need("(")
                if not self.sees(")"):
                    self.expression()
                self.need(")")
                return N("unreachable", VOID, tok)
            found = self.find(tok.t)
            if found is None:
                if tok.t in KEYWORDS:
                    self.say("syntax", f"{tok.t} where an expression goes", tok)
                    raise Stop
                if self.sees("("):
                    self.say("implicit-function", f"{tok.t} is called and nothing declares it", tok)
                    self.ask(tok, None)
                else:
                    self.say("undeclared", f"{tok.t} is not declared", tok)
                self.scopes[-1][tok.t] = Sym(tok.t, BAD, "var", "extern", tok, tok.file)
                return N("bad", BAD, tok)
            if found.kind == "typedef":
                self.say("syntax", f"{tok.t} is a type", tok)
                raise Stop
            found.used = True
            if found.kind == "enum":
                return N("num", INT, tok, val=found.value, con=1, x=found)
            if found.kind == "func" or found.static and found.storage != "static":
                self.ask(tok, found)
            return N("var", found.type, tok, x=found, lv=found.kind == "var", place=found.static)
        if tok.k == "num":
            return self.number(tok)
        if tok.k == "chr":
            return N("num", INT, tok, val=character(tok.t), con=1)
        if tok.k == "str":
            size, text = 0, []
            while True:
                size += len(escaped(tok.t))
                text.append(tok.t)
                if self.toks[self.at].k != "str":
                    break
                tok = self.toks[self.at]
                self.at += 1
            if size > 16380 and len(text) == 1 or size > 65535:
                self.say("msvc-string", f"a text of {size} bytes, more than MSVC takes", tok)
            if size > 4095:
                self.say("pedantic", f"a text of {size} bytes, more than C11 says every compiler takes", tok)
            return N("str", T("array", CHAR, size + 1), tok, x=text, lv=True, place=True)
        if tok.t == "(" and tok.k == "op":
            if self.sees("{"):
                self.say("extension", "a block as an expression is GCC's", tok)
                raise Stop
            n = self.expression()
            self.need(")")
            n.par = True
            return n
        self.say("syntax", f"{tok.t or 'the end of the file'!r} where an expression goes", tok)
        raise Stop

    def ask(self, tok, sym):
        by = self.function.sym.name if self.function is not None else None
        self.unit.asks_by.setdefault(by, {}).setdefault(tok.t, (tok, sym))

    def offsetof(self, tok):
        self.need("(")
        t = self.type_name()
        self.need(",")
        at, holder = 0, t
        while True:
            name = self.tok
            self.at += 1
            field = holder.tag.by_name.get(name.t) if holder.k == "struct" and holder.tag.by_name else None
            if field is None:
                self.say("no-member", f"{show(holder)} has no field {name.t}", name)
                raise Stop
            at, holder = at + field.at, field.type
            while self.take("["):
                index = self.expression()
                self.need("]")
                holder = holder.to
                at += (index.val or 0) * (self.model.size(holder) or 0)
            if not self.take("."):
                break
        self.need(")")
        return N("num", self.model.size_t, tok, val=at, con=1)

    def number(self, tok):
        text = tok.t
        if re.fullmatch(r"(0[xX][0-9a-fA-F]+|0[bB][01]+|\d+)([uU]?(?:[lL]|ll|LL)?|(?:[lL]|ll|LL)[uU])", text):
            digits = text.rstrip("uUlL")
            ends = text[len(digits):].lower()
            if digits[:2] in ("0b", "0B"):
                self.say("extension", "a number in base 2: C23's", tok)
            decimal = digits[0] != "0" or digits == "0"
            if re.fullmatch(r"0[0-7]*[89]\d*", digits):
                self.say("syntax", f"{text} is no number in base 8", tok)
                return N("num", INT, tok, val=0, con=1)
            value = int(digits, 0) if decimal or digits[1:2] in "xXbB" else int(digits, 8)
            kinds = ["int", "long", "long long"][ends.count("l"):] if ends.count("l") < 3 else []
            tries = []
            for kind in kinds:
                if "u" not in ends:
                    tries.append(kind)
                if "u" in ends or not decimal:
                    tries.append(UNSIGNED[kind])
            for kind in tries:
                low, high = self.model.range(BASE[kind])
                if value <= high:
                    n = N("num", BASE[kind], tok, val=value, con=1)
                    n.null = value == 0
                    return n
            self.say("overflow", f"{text} fits in no integer", tok)
            return N("num", INT, tok, val=0, con=1)
        if re.fullmatch(r"(\d+\.\d*|\.\d+|\d+)([eE][+-]?\d+)?[fFlL]?", text):
            return N("num", BASE["float" if text[-1] in "fF" else "double"], tok, con=2)
        self.say("syntax", f"{text} is no number", tok)
        return N("num", INT, tok, val=0, con=1)

    # ---- printf and scanf ----

    def format(self, name, args, tok):
        at, scans = FORMATS[name]
        if len(args) <= at:
            return
        text = args[at]
        text = text.a[0] if text.op == "decay" else text
        if text.op != "str":
            if len(args) == at + 1:
                self.say("format-security", f"{name}'s format is not a text written there", tok)
            return
        said = "".join(escaped(t) for t in text.x)
        given, use = list(args[at + 1:]), 0
        if said.endswith("\0") or "\0" in said:
            self.say("format", f"{name}: a 0 inside the format", tok)
        for found in re.finditer(r"%([-+ #0]*)(\*|\d+)?(?:\.(\*|\d*))?(hh|h|ll|l|z|j|t|L|I64|q)?(.)?", said, re.S):
            flags, width, point, size, kind = found.groups()
            if kind == "%":
                continue
            if kind is None:
                self.say("format", f"{name}: a % with nothing after it", tok)
                continue
            for star in (width, point):
                if star == "*" and not scans:
                    if use < len(given) and bare(given[use].t).k != "int":
                        self.say("format", f"{name}: * takes an int and is given {show(given[use].t)}", tok)
                    use += 1
            if scans and width == "*":
                continue
            if kind == "[":
                kind = "s"
            if use >= len(given):
                self.say("format", f"{name}: {found.group()!r} has no argument", tok)
                use += 1
                continue
            arg = given[use]
            use += 1
            t = arg.t
            if scans:
                if t.k != "ptr":
                    self.say("format", f"{name}: {found.group()!r} is given {show(t)}", tok)
                    continue
                t = t.to
            wanted = {"d": "int", "i": "int", "u": "unsigned int", "x": "unsigned int", "X": "unsigned int", "o": "unsigned int",
                      "c": "int", "s": "s", "p": "p", "f": "double", "g": "double", "e": "double", "n": "int"}.get(kind)
            if wanted is None:
                self.say("format", f"{name}: no such conversion, {found.group()!r}", tok)
                continue
            if t.k == "bad":
                continue
            if wanted == "s" or kind == "c" and scans:
                good = (t.k in ("char", "signed char", "unsigned char") if scans else
                        t.k == "ptr" and bare(t.to).k in ("char", "signed char", "unsigned char"))
            elif wanted == "p":
                good = t.k == "ptr"
            elif wanted == "double":
                good = t.k == ("float" if scans and size != "l" else "double") or not scans and t.k in FLOATS
            else:
                sizes = {None: 4, "hh": 1, "h": 2, "l": self.model.long, "ll": 8, "z": self.model.pointer, "j": 8, "t":
                         self.model.pointer, "I64": 8, "q": 8, "L": 8}
                if not is_int(t):
                    good = False
                elif scans:
                    good = self.model.sizes[t.k] == sizes[size] and self.model.signed(t) == (kind in "di")
                else:
                    held = self.model.promoted(t)
                    asks = 4 if size in ("h", "hh") else sizes[size]
                    good = self.model.sizes[held.k] == asks
                    if good and size in ("l", "ll", "z", None):
                        rank = INTS[held.k][0]
                        good = {"l": rank == 4, "ll": rank == 5, None: rank == 3, "z": held.k in (
                            self.model.size_t.k, self.model.ptrdiff_t.k)}[size]
            if not good:
                self.say("format", f"{name}: {found.group()!r} is given {show(arg.t)}", tok)
        if use < len(given):
            self.say("format", f"{name}: {len(given) - use} arguments more than its format takes", tok)

    # ---- statements ----

    def compound(self, whole=False):
        start = self.need("{")
        if not whole:
            self.scopes.append({})
            self.tags.append({})
        self.function.deep += 1
        self.function.deepest = max(self.function.deepest, self.function.deep)
        items = []
        while not self.sees("}"):
            if self.tok.k == "end":
                self.need("}")
            items += self.block_item()
        self.at += 1
        self.function.deep -= 1
        if not whole:
            self.scopes.pop()
            self.tags.pop()
        return S("block", start, items)

    def block_item(self):
        tok = self.tok
        if self.starts_declaration(tok) and self.toks[self.at + 1].t != ":":
            return self.local_declaration()
        return [self.statement()]

    def local_declaration(self):
        if self.sees("_Static_assert"):
            self.static_assert()
            return []
        first = self.tok
        t, how = self.specifiers()
        out = []
        if self.take(";"):
            if t.k not in ("struct", "enum"):
                self.say("pedantic", "a declaration that declares nothing", first)
            return out
        while True:
            name, whole = self.declarator(t, True)
            made = self.declare(name, whole, how)
            if made:
                sym, value = made
                self.function.locals.append(sym)
                out.append(S("decl", name, (sym, value)))
            if not self.take(","):
                break
        self.need(";")
        return out

    def statement(self):
        tok = self.tok
        if tok.k == "op":
            if tok.t == "{":
                return self.compound()
            if tok.t == ";":
                self.at += 1
                return S("empty", tok, None)
        elif tok.k == "id":
            does = STATEMENTS.get(tok.t)
            if does:
                self.at += 1
                return getattr(self, does)(tok)
            if self.toks[self.at + 1].t == ":" and self.toks[self.at + 1].k == "op" and tok.t not in KEYWORDS:
                self.at += 2
                if tok.t in self.function.labels:
                    self.say("redefinition", f"the label {tok.t} is there twice", tok)
                self.function.labels[tok.t] = tok
                return S("label", tok, (tok.t, self.labelled(tok)))
            if self.starts_declaration(tok):
                self.say("syntax", "a declaration where a statement goes: only a block has them", tok)
                raise Stop
        n = self.expression()
        self.need(";")
        if not effect(n):
            self.say("unused-value", "a statement that does nothing", tok)
        return S("expr", tok, n)

    def labelled(self, tok):
        """The statement after a label or a case"""
        if self.sees("}"):
            self.say("label-end", f"nothing after {tok.t}: at the end of a block", tok)
            return S("empty", tok, None)
        if self.starts_declaration(self.tok) and self.toks[self.at + 1].t != ":":
            self.say("label-declaration", f"a declaration right after {tok.t}:", tok)
            return S("block", tok, self.local_declaration())
        return self.statement()

    def body(self):
        """What an if or a loop does"""
        return self.statement()

    def read_if(self, tok):
        self.need("(")
        test = self.condition(self.expression(), tok)
        self.need(")")
        self.function.deep += 1
        self.function.deepest = max(self.function.deepest, self.function.deep)
        yes = self.body()
        if yes.op == "empty":
            self.say("empty-body", "an if with nothing but a ;", tok)
        no = None
        if self.sees("else"):
            where = self.need("else")
            if inner_else(yes) is False:
                self.say("dangling-else", "an else that may be of two ifs", where)
            no = self.body()
            if no.op == "empty":
                self.say("empty-body", "an else with nothing but a ;", where)
        elif inner_else(yes) is True:
            self.say("dangling-else", "an if with no braces around another that has an else", tok)
        self.function.deep -= 1
        return S("if", tok, (test, yes, no))

    def read_while(self, tok):
        self.need("(")
        test = self.condition(self.expression(), tok)
        self.need(")")
        self.function.breaks.append("loop")
        body = self.body()
        self.function.breaks.pop()
        return S("while", tok, (test, body))

    def read_do(self, tok):
        self.function.breaks.append("loop")
        body = self.body()
        self.function.breaks.pop()
        self.need("while")
        self.need("(")
        test = self.condition(self.expression(), tok)
        self.need(")")
        self.need(";")
        return S("do", tok, (test, body))

    def read_for(self, tok):
        self.need("(")
        self.scopes.append({})
        self.tags.append({})
        first = []
        if self.starts_declaration(self.tok):
            first = self.local_declaration()
        elif not self.take(";"):
            n = self.expression()
            if not effect(n):
                self.say("unused-value", "a for that starts with what does nothing", tok)
            first = [S("expr", tok, n)]
            self.need(";")
        test = None if self.sees(";") else self.condition(self.expression(), tok)
        self.need(";")
        step = None if self.sees(")") else self.expression()
        if step is not None and not effect(step):
            self.say("unused-value", "a for whose step does nothing", tok)
        self.need(")")
        self.function.breaks.append("loop")
        body = self.body()
        self.function.breaks.pop()
        self.scopes.pop()
        self.tags.pop()
        return S("for", tok, (first, test, step, body))

    def read_switch(self, tok):
        self.need("(")
        n = self.rvalue(self.expression())
        self.need(")")
        if not is_int(n.t) and n.t.k != "bad":
            self.say("incompatible", f"a switch on {show(n.t)}", tok)
        if n.t.k == "_Bool":
            self.say("switch-bool", "a switch on a bool", tok)
        cases = {}
        self.function.switches.append((n, cases))
        self.function.breaks.append("switch")
        body = self.body()
        self.function.breaks.pop()
        self.function.switches.pop()
        if n.t.k == "enum" and n.t.tag.names and "default" not in cases:
            left = [name for name, value in n.t.tag.names.items() if value not in cases]
            if left:
                self.say("switch-enum", f"a switch on {show(n.t)} with no case for {', '.join(left[:3])}", tok)
        return S("switch", tok, (n, body, cases))

    def read_case(self, tok):
        n = self.conditional()
        if self.sees("..."):
            self.say("extension", "a range of cases is GCC's", tok)
            raise Stop
        self.need(":")
        if not self.function.switches:
            self.say("syntax", "a case outside a switch", tok)
            raise Stop
        on, cases = self.function.switches[-1]
        if n.con != 1 or n.val is None:
            self.say("not-constant", "a case that is not constant", tok)
        else:
            found = self.value_range(on)
            value = self.model.wrap(n.val, self.model.promoted(on.t)) if is_int(on.t) else n.val
            if value in cases:
                self.say("duplicate-case", f"the case {n.val} is there twice", tok)
            cases[value] = tok
            if found and not found[0] <= value <= found[1]:
                self.say("case-range", f"the case {n.val} of what is {found[0]}..{found[1]}", tok)
        return S("case", tok, self.labelled(tok))

    def read_default(self, tok):
        self.need(":")
        if not self.function.switches:
            self.say("syntax", "a default outside a switch", tok)
            raise Stop
        cases = self.function.switches[-1][1]
        if "default" in cases:
            self.say("duplicate-case", "two defaults in a switch", tok)
        cases["default"] = tok
        return S("case", tok, self.labelled(tok))

    def read_goto(self, tok):
        name = self.tok
        self.at += 1
        self.need(";")
        self.function.gotos.append((name.t, name))
        return S("goto", tok, name.t)

    def read_break(self, tok):
        self.need(";")
        if not self.function.breaks:
            self.say("syntax", "a break outside a loop or a switch", tok)
        return S("break", tok, None)

    def read_continue(self, tok):
        self.need(";")
        if "loop" not in self.function.breaks:
            self.say("syntax", "a continue outside a loop", tok)
        return S("continue", tok, None)

    def read_return(self, tok):
        to = self.function.sym.type.to
        if self.take(";"):
            if to.k != "void":
                self.say("return-value", f"a return with no value in a function that gives {show(to)}", tok)
            return S("return", tok, None)
        n = self.expression()
        self.need(";")
        if to.k == "void":
            self.say("return-value", "a return with a value in a function that gives nothing back"
                     if n.t.k != "void" else "a return of a void call: C does not have it", tok)
        else:
            self.given(bare(to), n, tok, "what it gives back")
            n = self.rvalue(n)
            found = n.a[0] if n.op in ("addr", "decay") else None
            while found is not None and found.op in ("member", "index") and found.a[0].op != "deref":
                within = found.a[0]
                if found.op == "index" and within.op != "decay":     # (an element of what a pointer leads to)
                    within = None
                found = within.a[0] if within is not None and within.op == "decay" else within
            if found is not None and found.op == "var" and not found.x.static:
                self.say("return-local", f"it gives back the place of {found.x.name}, which ends with it", tok)
        if self.function.sym.type.noreturn:
            self.say("noreturn-returns", "a return in a function that does not come back", tok)
        return S("return", tok, self.rvalue(n))


class S:
    """A statement: op, where it starts, what it has"""
    __slots__ = ("op", "tok", "a")

    def __init__(self, op, tok, a):
        self.op, self.tok, self.a = op, tok, a


class Function:
    def __init__(self, name, sym):
        self.name, self.sym, self.params, self.locals, self.body, self.end = name, sym, [], [], None, None
        self.labels, self.gotos, self.breaks, self.switches, self.deep, self.deepest = {}, [], [], [], 0, 0


STATEMENTS = {word: "read_" + word for word in
              ("if", "while", "do", "for", "switch", "case", "default", "goto", "break", "continue", "return")}
FORMATS = {"printf": (0, False), "fprintf": (1, False), "sprintf": (1, False), "snprintf": (2, False), "scanf": (0, True),
           "sscanf": (1, True), "fscanf": (1, True)}


def inner_else(s):
    """What an if with no braces has inside: True, another if with its else; False, one with none; None, no other"""
    while s is not None:
        if s.op == "if":
            return True if s.a[2] is not None else False
        if s.op in ("for", "while"):
            s = s.a[-1]
        elif s.op in ("label",):
            s = s.a[1]
        else:
            return None
    return None


def effect(n):
    """Does an expression do anything but give a value?"""
    if n.op in ("assign", "step", "call", "bad", "unreachable"):
        return True
    if n.op == "cast" and n.t.k == "void":
        return True
    if n.op == "comma":
        return effect(n.a[1])
    if n.op == "logic":
        return effect(n.a[1])
    if n.op == "cond":
        return effect(n.a[1]) or effect(n.a[2])
    return False


def unwarned(n, op=None):
    """The two sides of += and the like, whose parentheses are the assignment's"""
    if n.par or op is None and n.op not in ("bin", "logic", "not"):
        return n
    new = N(n.op, n.t, n.tok, n.a, n.x, n.val, n.con, n.lv, n.place)
    new.par, new.null, new.bits = True, n.null, n.bits
    return new


ESCAPES = {"n": "\n", "t": "\t", "r": "\r", "0": "\0", "\\": "\\", '"': '"', "'": "'", "a": "\a", "b": "\b", "f": "\f",
           "v": "\v", "?": "?"}


def escaped(text):
    """A text's characters, with no quotes: one for each byte"""
    body = text[text.index('"') + 1:-1]
    if "\\" not in body and body.isascii():
        return body
    out = re.sub(r"\\(x[0-9a-fA-F]+|[0-7]{1,3}|.)", lambda m: chr(int(m[1][1:], 16) & 255) if m[1][0] == "x" else
                 chr(int(m[1], 8) & 255) if m[1][0] in "01234567" else ESCAPES.get(m[1], m[1]), body, flags=re.S)
    return "".join(c if ord(c) < 256 else c.encode("utf-8").decode("latin-1") for c in out)


def character(text):
    value = ord(escaped('"' + text[text.index("'") + 1:-1].replace('"', '\\"') + '"')[0])
    return value - 256 if value > 127 else value
