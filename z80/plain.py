# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        plain.py
Description: the sound program's C through the passes the game's C takes last, over native.py's
Version:     0.1.0
Created:     31-12-2026
Modified:    31-12-2026
Author:      Sebastian Toyos

Once the sound program's state and data are the computer's (native.py), its C is as the game's is, and what still says it was a
processor's is the same: a cast where C needs none, a number for a yes or a no, a variable set to 0 at the top of the function and
once more where it is used. The game's passes take that out (decompiler/plainer.py), each proving its case in the C it is given:

    casts     the casts that change nothing
    flags     what is only true or false is a bool
    literals  the numbers with no suffix where C gives the same without it
    declared  the variables declared where they are first set, and none for a value used once

They are told what the C names by the game's header and by what its records are; here it is all in sound.h. The rules file
(tools/plain_rules/sound_native.py) says:

    HEADERS   = what the C uses besides sound.h
    KEEP      = {(structure, field)}: what stays unsigned, though the program looks at its top bit (casts.py)
    TURNED, NAMES = flags.py's and declared.py's

The self test as it was, which the game does not build, is left as it is.
"""
import re
from types import SimpleNamespace

from decompiler import casts, declared, flags, literals, loops
from decompiler.leftovers import Unit

FUNCTION = re.compile(r"(?:^/\*(?:(?!\*/).)*\*/\n)?^(?:static )?[a-z][^\n;=]*\([^\n;]*\)\n\{\n(?:.*?\n)??\}\n", re.S | re.M)
PROTOTYPE = re.compile(r"^(?!extern|typedef|static|struct \w+;|return)(?:const )?(?:struct )?\w+ \**\w+\([^\n]*\);$", re.M)


class PlainError(Exception):
    pass


class Header:
    """sound.h as the passes ask for it: what decompile.py's own parts of ram.h give them"""

    def __init__(self, text, handler):
        self.text = text
        plain = re.sub(r"/\*.*?\*/", "", text, flags=re.S)
        # (a pointer to a function is one to anything: the passes only hand it on)
        plain = re.sub(rf"\b(const )?{handler} \*", r"\1void *", plain)
        plain = re.sub(rf"\b{handler} (?=\w+;)", "void *", plain)
        self.prototypes = PROTOTYPE.findall(plain)
        self.known = PROTOTYPE.sub("", plain)
        # (loops.py's sizes, which a bool has none of: it is a byte)
        self.structures = [re.sub(r"\bbool ", "uint8_t ", one)
                           for one in re.findall(r"^struct \w+\n\{\n.*?^\};", self.known, re.S | re.M)]
        for name, value in self.numbers().items():
            self.structures = [re.sub(rf"\[{name}\]", f"[{value}]", one) for one in self.structures]
        self.parts = SimpleNamespace(named=SimpleNamespace(tables={}, declarations=lambda **_: []), numbers=[], records={},
                                     layouts=lambda: "\n".join(self.structures).split("\n"))
        self.opened = SimpleNamespace(structure=SimpleNamespace(fields={}, declarations=lambda: []))

    def numbers(self):
        """The value of each number an enum names"""
        return {name.strip(): at for found in re.findall(r"^enum\n\{\n(.*?)\n\};", self.known, re.S | re.M)
                for at, name in enumerate(one for one in found.split(",") if one.strip())}

    def written(self, prototypes):
        """The header with those prototypes in place of the ones it had"""
        text = self.text
        for old, new in zip(self.prototypes, prototypes, strict=True):
            if old != new:
                if text.count(f"\n{old}\n") != 1:
                    raise PlainError(f"plain: sound.h does not have {old}")
                text = text.replace(f"\n{old}\n", f"\n{new}\n")
        return text


def apart(texts):
    """({(key, its number): a function}, {key: its pieces}): a text may have functions of its file's own before its own"""
    functions, pieces = {}, {}
    for key, text in texts.items():
        at, pieces[key] = 0, []
        for number, found in enumerate(FUNCTION.finditer(text)):
            unit = Unit(found[0])
            if "_ORIGINAL(" in found[0] or not unit.function.body:
                continue
            if not unit.same:
                raise PlainError(f"plain: {unit.name} is not written back as it is\n{found[0]}\n{unit.text()}")
            pieces[key] += [text[at:found.start()], (key, number)]
            functions[key, number] = found[0]
            at = found.end()
        pieces[key].append(text[at:])
    return functions, pieces


def plainer(texts, header, headers, said):
    """({entry: text}, sound.h) after the passes; 'headers', what the C uses besides sound.h, as text"""
    functions, pieces = apart(texts)
    own = [found[1] + ";" for found in (re.search(r"^static ([a-z][^\n;]*\))$", text, re.M) for text in functions.values()) if found]
    given = Header(header, said["HANDLER"][0])
    parts, opened, prototypes = given.parts, given.opened, list(given.prototypes)
    besides = re.sub(r"/\*.*?\*/", "", "\n".join(headers), flags=re.S)

    def declares(prototypes):
        return [besides, given.known, "\n".join([*prototypes, *own])]

    def facts(prototypes):
        return loops.Facts([*prototypes, *own, *PROTOTYPE.findall(besides)], parts, opened)
    rules = {"RANGES": {}, "KEEP": said.get("KEEP", set()), "TURNED": said.get("TURNED", {}), "NAMES": said.get("NAMES", {})}
    kept, casts.headers_of, literals.headers_of = casts.headers_of, None, None
    layouts = parts.layouts
    try:
        casts.headers_of = literals.headers_of = lambda parts, opened, prototypes, said: declares(prototypes)
        functions, prototypes = casts.tidy(functions, prototypes, parts, opened, rules)
        if parts.layouts is not layouts:
            raise PlainError("plain: KEEP: a field would be signed (see casts.py's line)")
        functions, prototypes = flags.flagged(functions, prototypes, declares(prototypes), rules, facts)
        functions, prototypes = literals.tidy(functions, prototypes, parts, opened, rules)
    finally:
        casts.headers_of = literals.headers_of = kept
    functions = declared.tidied(functions, facts(prototypes), rules)
    return ({key: "".join(one if isinstance(one, str) else functions[one] for one in those) for key, those in pieces.items()},
            given.written(prototypes))
