# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        direct.py
Description: a call goes to the function that does the work, not to the jump the original reached it by
Version:     0.1.0
Created:     30-12-2026
Modified:    30-12-2026
Author:      Sebastian Toyos

A program in banks calls from one bank to another through a table of jumps at a fixed place: a function whose body is
only the call of another. The C has no banks, and that function is a second name of the other's: its callers call where
it goes, and it is no function of the C. The profile's rules (tools/plain_rules/direct.py):
  JUMPS     a regular expression, the names of those functions: each has to be only a call of another, or nothing
  INSTEAD   {name: (its C, one line a statement, [(what a caller has, what it is with no jump between, why)])}: those that
            do something of their own besides the call, whose places are written one by one
  UNCALLED  {name: why}: what is only a jump's place, with nothing to do in it and no caller
A jump hands its own arguments over as they come, in any order, and numbers of its own; what it takes cannot be
narrower than what the other takes: a value it cuts would get there whole.
"""
import re
from collections import Counter

from decompiler.leftovers import name_of

FORWARD = re.compile(r"(return )?(\w+)\((.*)\);")
WIDTHS = {"uint8_t": 8, "int8_t": 8, "uint16_t": 16, "int16_t": 16, "uint32_t": 32, "int32_t": 32}


class DirectError(SystemExit):
    pass


def without_comments(text):
    return re.sub(r"/\*.*?\*/", "", text, flags=re.S)


def split_arguments(text):
    """The arguments of a call, as written between its parentheses"""
    found, depth, start = [], 0, 0
    for at, letter in enumerate(text):
        if letter in "([{":
            depth += 1
        elif letter in ")]}":
            depth -= 1
        elif letter == "," and depth == 0:
            found.append(text[start:at].strip())
            start = at + 1
    last = text[start:].strip()
    return [*found, last] if last or found else []


def closing(text, at):
    """Where the parenthesis open at 'at' closes"""
    depth = 0
    for place in range(at, len(text)):
        depth += {"(": 1, ")": -1}.get(text[place], 0)
        if depth == 0:
            return place
    raise DirectError(f"direct: a call that does not close: {text[at:at + 60]}")


class Head:
    """What a function gives and takes, from its prototype"""

    def __init__(self, line):
        found = re.match(r"(?:static )?(.*?)(\w+)\((.*)\)", line)
        self.type, self.name = found.group(1).strip(), found.group(2)
        some = [] if found.group(3).strip() == "void" else split_arguments(found.group(3))
        self.parameters = [(re.sub(r"\w+$", "", one).strip(), re.search(r"\w+$", one).group()) for one in some]


def head_of(text):
    """The head of a function's C"""
    line = next(line for line in without_comments(text).split("\n") if re.match(r"[A-Za-z_].*\)$", line))
    return Head(line)


def body_of(text):
    """The lines of a function's body, with no comment"""
    code = without_comments(text)
    return [line.strip() for line in code[code.index("\n{\n") + 3:code.rindex("}")].split("\n") if line.strip()]


class Jump:
    """A function that only calls another: which, and what it hands it, each a place of its own arguments or a number"""

    def __init__(self, text, heads):
        own, body = head_of(text), body_of(text)
        found = FORWARD.fullmatch(body[0]) if len(body) == 1 else None
        if found is None or found.group(2) not in heads:
            raise DirectError(f"direct: {own.name} is more than a call of another function: {' '.join(body)[:160]}")
        self.name, self.target, gives = own.name, found.group(2), found.group(1) is not None
        target, places = heads[self.target], {name: place for place, (_, name) in enumerate(own.parameters)}
        self.hands = []
        for one, (wanted, _) in zip(split_arguments(found.group(3)), target.parameters, strict=True):
            if one in places:
                kind = own.parameters[places[one]][0]
                if kind != wanted and WIDTHS.get(kind, 0) < WIDTHS.get(wanted, 99):
                    raise DirectError(f"direct: {own.name} takes {one} as {kind}, and {self.target} as {wanted}")
                self.hands.append(places[one])
            elif re.fullmatch(r"\w+|\w+\(\d\w*\)", one):
                self.hands.append(one)
            else:
                raise DirectError(f"direct: {own.name} hands over {one}, neither one of its arguments nor a number")
        if gives and own.type != target.type:
            raise DirectError(f"direct: {own.name} gives {own.type}, and {self.target} {target.type}")
        self.plain = self.hands == list(range(len(own.parameters)))
        if set(range(len(own.parameters))) - set(self.hands):
            raise DirectError(f"direct: {own.name} drops an argument")

    def call(self, arguments, where):
        """The call of the other function, from the arguments of a call of this one"""
        moved = [one for one in self.hands if not isinstance(one, str)]
        if moved != sorted(moved) and sum("(" in one or "++" in one or "--" in one for one in arguments) > 1:
            raise DirectError(f"direct: {where}: the order of the arguments of {self.name} counts: {arguments}")
        return f"{self.target}({', '.join(one if isinstance(one, str) else arguments[one] for one in self.hands)})"


class Direct:
    """The jumps of a program's C, and the C without them"""

    def __init__(self, texts, said):
        self.names = {key: name_of(text) for key, text in texts.items()}
        self.texts, self.count = texts, Counter()
        self.instead, self.uncalled = said.get("INSTEAD", {}), said.get("UNCALLED", {})
        wanted = re.compile(said["JUMPS"]) if said.get("JUMPS") else None
        heads = {name: head_of(texts[key]) for key, name in self.names.items()}
        self.heads, self.jumps = heads, {}
        for key, name in self.names.items():
            if wanted is not None and wanted.fullmatch(name) and name not in self.instead and name not in self.uncalled:
                self.jumps[name] = Jump(texts[key], heads)
        for name in self.jumps:                                 # (a jump to a jump)
            if self.jumps[name].target in self.jumps:
                raise DirectError(f"direct: {name} goes to {self.jumps[name].target}, a jump too")
        self.gone = {*self.jumps, *self.instead, *self.uncalled}

    def check_rules(self):
        """The rules name functions the C has, as it has them"""
        keys = {name: key for key, name in self.names.items()}
        missing = sorted(self.gone - set(keys))
        if missing:
            raise DirectError("direct: no function named " + ", ".join(missing))
        for name in self.uncalled:
            if body_of(self.texts[keys[name]]):
                raise DirectError(f"direct: {name} does something: it is not only a place")
        for name, (body, _) in self.instead.items():
            if body_of(self.texts[keys[name]]) != body.split("\n"):
                raise DirectError(f"direct: {name} is not as the rules have it: {body_of(self.texts[keys[name]])}")

    def text(self, text, where):
        """A function's C with no jump"""
        for name, (_, places) in self.instead.items():
            for old, new, _ in places:
                if old in text:
                    self.count[(name, old)] += text.count(old)
                    text = text.replace(old, new)
        for name, jump in self.jumps.items():
            if name not in text:
                continue
            start = 0
            while (found := re.compile(rf"\b{name}\(").search(text, start)) is not None:
                end = closing(text, found.end() - 1)
                call = jump.call(split_arguments(text[found.end():end]), where)
                text, start = text[:found.start()] + call + text[end + 1:], found.start() + len(jump.target)
                self.count["calls"] += 1
            text = re.sub(rf"\b{name}\b", jump.target, text)       # (where a comment names it)
        return text

    def run(self):
        """{key: C}, with no jump and with none of them left named"""
        done = {key: self.text(text, self.names[key]) for key, text in self.texts.items()
                if self.names[key] not in self.gone}
        for name, (_, places) in self.instead.items():
            for old, _, _ in places:
                if not self.count[(name, old)]:
                    raise DirectError(f"direct: a rule of {name} nothing uses: {old!r}")
        left = re.compile(rf"\b({'|'.join(sorted(self.gone))})\b") if self.gone else None
        for key, text in done.items():
            found = left.search(text) if left is not None else None
            if found:
                raise DirectError(f"direct: {self.names[key]} still has {found.group()}")
        return done


def prototypes_without(prototypes, gone):
    """The prototypes but those of 'gone', and with no file's heading left alone"""
    def named(line):
        found = re.match(r"[A-Za-z_][^(]*?\b(\w+)\(", line)
        return found.group(1) if found else None
    kept = [line for line in prototypes if named(line) not in gone]
    done = []
    for at, line in enumerate(kept):
        if re.match(r"/\* \S+\.c: ", line):
            after = next((one for one in kept[at + 1:] if one.strip()), None)
            if after is None or re.match(r"/\* \S+\.c: ", after):
                continue
        if not line.strip() and (not done or not done[-1].strip()):
            continue
        done.append(line)
    while done and not done[-1].strip():
        done.pop()
    return done


def without_jumps(apart, prototypes, direct, said):
    """The functions apart ({key: C}, what only the arcade's board needs: for reading, as they were before the passes over the
    program's) with no jump of theirs or of the program's"""
    wanted, own = re.compile(said["JUMPS"]), {}
    for text in apart.values():
        name = name_of(text)
        found = FORWARD.fullmatch(" ".join(body_of(text))) if wanted.fullmatch(name) else None
        if found is not None and split_arguments(found.group(3)) == [one for _, one in head_of(text).parameters]:
            own[name] = found.group(2)
    names = {**{name: jump.target for name, jump in direct.jumps.items() if jump.plain}, **own}
    done = {}
    for key, text in apart.items():
        if name_of(text) in own:
            continue
        for name, target in names.items():
            text = re.sub(rf"\b{name}\b", target, text)
        left = wanted.search(without_comments(text))
        if left is not None:
            raise DirectError(f"direct: {name_of(text)}, apart, still has {left.group()}")
        done[key] = text
    return done, prototypes_without(prototypes, own)


def tidy(texts, prototypes, parts, opened, said, report=print):
    """The program's C and prototypes ({entry: text}), changed; see plainer.py"""
    direct = Direct(texts, said)
    direct.check_rules()
    done = direct.run()
    parts.direct = (direct, {"JUMPS": said.get("JUMPS")})         # (for what is apart: write_program)
    places = sum(count for name, count in direct.count.items() if name != "calls")
    report(f"direct:     {direct.count['calls'] + places} calls go where {len(direct.jumps) + len(direct.instead)} jumps went; "
           f"{len(direct.gone)} functions less")
    return done, prototypes_without(prototypes, direct.gone)
