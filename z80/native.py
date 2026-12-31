# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        native.py
Description: the sound program's state and data as C has them: structures and pointers of the computer's, in place of the Z80's
             memory
Version:     0.2.0
Created:     31-12-2026
Modified:    31-12-2026
Author:      Sebastian Toyos

The last step over the sound program's C, once it is written with the names of sound_symbols.txt (decompile_sound.py's; the
one with the Z80's time does not take it: that is the original's, over its memory). Until here a variable is a place of the
Z80's RAM, and a channel's record is one too. From here on they are members of one structure, the functions take a pointer
to a channel, and the places are left to what compares the two (tools/check_native_sound.py). The program's data goes by
pointer as well: each table and instrument is one the game sets when it loads its assets, by its name; and what runs a channel
is a function, not the address of one.

The game's file of rules (the profile's SOUND_NATIVE, in tools/plain_rules/) says:

    STATE     = the structure's name, and the variable's
    CHANNEL   = the records' structure in sound_symbols.txt
    CHANNELS  = what sound.h says above the channels' numbers
    FIELDS    = [(what these are, their names)]: a channel's, in the structure's order. The original keeps several in
                the same bytes, each family of effects its own; here each has its place, and one that several families have
                by the same name is the same field
    TEXTS     = {function: [(what its C says, what to write for it, how many times: 1)]}, before anything else changes; what
                it says may be a pattern
    BODIES    = {function: (the sum of the statements it had, its statements)}: written again whole. With another sum it
                stops: what is here would no longer be what the program does
    ADDED     = {function: the functions of this file's own that go before it, with their comments}
    EVERYWHERE = [(pattern, what to write)] over every function, after those
    NOTHING   = the functions that hand back what nobody reads
    TAKES     = {function: (what it took, what it takes)}
    GONE      = the functions nothing needs any more
    INCLUDES  = what sound.h needs besides
    NUMBERS   = {name: (the number, what it is)}: sound.h's own
    NUMBERED  = what sound.h says above the numbers a switch has by name
    TYPES     = {variable: its type}, where it is not the original's
    HANDLER   = (the type of what runs a channel, what sound.h says above it)
    POINTERS  = {field: the type of what it points at, or the name of a type}: the fields that hold where something is
    RECORDS   = {structure: {member: its type}}: the data's
    DATA      = {table: what it is an array of}: the data the C reads by name, as the assets have it
    OF_RECORD = {structure: what sound.h says above the pointers to one of those by itself}; which there are, the C says
    MADE      = {name: its type}: the data the loader makes, which no asset is as it is
    ROUTINES  = {table: (where the original has it, how many rows or None, how many in each)}: of functions
    IDLE      = the function there where the original has what is none of a channel's
    LOADS     = {structure: the function that is given one}, for a function that takes any
    SAYS      = {function: what the C says above it}, where sound_symbols.txt's words are the board's
    FILES     = {file: what it has}, the same

What each structure, member and table holds is in sound_symbols.txt's "describe" lines (decompiler/data_comments.py), and what the
C goes through after this is in plain.py.
"""
import re
import zlib

from decompiler import c_text
from decompiler.c_text import Expression, Statement
from decompiler.emit import comment_lines
from decompiler.leftovers import Unit

KINDS = {"u8": "uint8_t", "s8": "int8_t", "u16": "uint16_t", "s16": "int16_t"}
SIZES = {"uint8_t": 1, "int8_t": 1, "uint16_t": 2, "int16_t": 2}
# sound.h's parts (tools/core/decompile_sound.py): from here to there what the structures and the pointers take the place of
MEMORY = "/* the sound program's variables and channel records, ", "/* the board's registers on the Z80's bus"
PLACES = "/* data in the program ROM sound_symbols.txt labels */", "/* the numbers of the tables' entries"
PACKED = "/* the sound program's structures in the shared RAM */", "/* chips.c: "
HEAD = re.compile(r"^(?:static )?\w[^\n;(]*?(?:[A-Z]+_ORIGINAL\((\w+)\)|(\w+))\([^\n;]*\)$", re.M)


class NativeError(Exception):
    pass


# ---- a function's text ----

def name_of(text):
    """The function a text is of: what the original was, for one the runtime has its own of (BOARD_ORIGINAL(name))"""
    title = HEAD.search(text)
    return title[1] or title[2]


def rewritten(texts, rules):
    """The texts with what the rules say changed in some of them: each stretch as many times as they say (once)"""
    done, rules, wrong = {}, dict(rules), []
    for key, text in texts.items():
        name = name_of(text)
        for old, new, *many in rules.pop(name, ()):
            pattern = old if isinstance(old, re.Pattern) else re.compile(re.escape(old))
            text, there = pattern.subn(new if isinstance(old, re.Pattern) else lambda _: new, text)
            if there != (many[0] if many else 1):
                wrong.append(f"{name}: {there} times in it: {pattern.pattern}\n{text}")
        done[key] = text
    wrong += [f"no function {name}" for name in rules]
    if wrong:
        raise NativeError("native: TEXTS: " + "\n".join(wrong))
    return done


def written_again(texts, bodies):
    """The texts with other statements in some of them, which the sum of those they had lets in"""
    done, bodies, wrong = {}, dict(bodies), []
    for key, text in texts.items():
        name = name_of(text)
        if name in bodies:
            known, body = bodies.pop(name)
            at = text.index("\n{\n") + 3
            end = text.index("\n}", at - 1)     # (one that does nothing has no line between its braces)
            own = zlib.crc32(text[at:end].encode("ascii"))
            if own != known:
                wrong.append(f"{name}: these are not the statements it had (0x{own:08X})\n{text}")
            text = text[:at] + body.strip("\n") + "\n" + text[end + 1:]
        done[key] = text
    wrong += [f"no function {name}" for name in bodies]
    if wrong:
        raise NativeError("native: BODIES: " + "\n".join(wrong))
    return done


def everywhere(texts, rules):
    """The texts with each pattern's stretches written another way; a pattern that is nowhere is one too many"""
    for pattern, new in rules:
        done, there = {}, 0
        for key, text in texts.items():
            at = text.index("\n{\n")
            body, count = re.subn(pattern, new, text[at:])
            done[key], there = text[:at] + body, there + count
        if not there:
            raise NativeError(f"native: EVERYWHERE: nowhere: {pattern}")
        texts = done
    return texts


# ---- its tree ----

def named(value):
    return Expression("name", value, [], 0, 0)


def member(record, field):
    """A field, by the name of the pointer to its record or of the record itself"""
    return Expression("member", ("->" if record.kind == "name" else ".") + field, [record], 0, 0)


def become(node, other):
    """The expression 'node' is 'other' from here on, wherever it is"""
    node.kind, node.value, node.parts = other.kind, other.value, other.parts


def alone(unit):
    """Every statement of a function, a for's first one too"""
    for statement in unit.statements():
        yield statement
        if statement.kind == "for":
            yield from (inner for inner in statement.other if inner not in statement.body)


def expressions(unit):
    """Every expression of a function, the ones a declaration starts with too"""
    seen = set()
    for statement in alone(unit):
        if id(statement) not in seen:
            seen.add(id(statement))
            for value in statement.expressions:
                yield from value.walk()


def variables(unit):
    """{the names a function gives its parameters and variables: (type, stars)}"""
    found = {name: (kind, stars) for kind, stars, name, _, _ in unit.function.params}
    for statement in alone(unit):
        if statement.kind == "declare":
            found.update({name: (statement.type, stars) for name, stars, _ in statement.names})
    return found


def lists(function):
    """The lists of statements of a function that follow one another, each with whether it has braces around it"""
    waiting = [(function.body, True)]
    while waiting:
        each, braces = waiting.pop()
        yield each, braces
        for statement in each:
            waiting += [(inner, statement.kind == "block") for inner in (statement.body, statement.other) if inner]


def called(node):
    return node.parts[0].value if node.kind == "call" and node.parts[0].kind == "name" else None


class Native:
    """'known': sound_symbols.txt's names; 'records': {structure: (the place of the first, how many)}; 'bases': {a record's place:
    its name}; 'said': the rules; 'word': the word the original has at a place"""

    def __init__(self, known, records, bases, said, word):
        self.said, self.state, self.record, self.word = said, said["STATE"], said["CHANNEL"], word
        self.array = f"{self.record}s"
        self.first, self.count = records[self.record]
        self.size = known.structs[self.record]
        self.numbers = {name: (place - self.first) // self.size for place, name in bases.items()
                        if self.first <= place < self.first + self.count * self.size}
        self.variables = {name: KINDS[kind] for place, (name, kind) in sorted(known.variables.items())
                          if not self.first <= place < self.first + self.count * self.size}
        self.variables.update(said["TYPES"])
        self.before = sum(place < self.first for place in known.variables)
        self.patches = {name: kind for name, kind in known.record_tables.values()}
        self.families = {family for struct, family in known.scoped if struct == self.record}
        self.kinds = {}                         # {field: its types, by the families that have it}
        for (struct, _), (field, kind) in known.fields.items():
            if struct == self.record:
                self.kinds.setdefault(field, set()).add(KINDS[kind])
        for (struct, _), fields in known.scoped.items():
            if struct == self.record:
                for field, kind in fields.values():
                    self.kinds.setdefault(field, set()).add(KINDS[kind])
        c_text.TYPES.add(said["HANDLER"][0])
        for field, kind in said["POINTERS"].items():
            self.kinds[field] = {kind}
        self.used = set()                       # the fields the C has
        self.given = {}                         # {structure: the data by itself the C reads, in its order}
        self.heads = {}                         # {a function's line as it was: as it is}
        self.replaced = set()                   # the functions the runtime has its own of
        self.ports = ""                         # the board's registers, which only those have

    # ---- the functions ----

    def texts(self, texts):
        gone = {key for key, text in texts.items() if name_of(text) in self.said["GONE"]}
        if len(gone) != len(self.said["GONE"]):
            raise NativeError("native: GONE: a function that is not there")
        texts = {key: text for key, text in texts.items() if key not in gone}
        before, self.entries = texts, {key: name_of(text) for key, text in texts.items()}
        texts = written_again(rewritten(texts, self.said["TEXTS"]), self.said["BODIES"])
        texts = {key: self.taking(text) for key, text in texts.items()}
        texts = everywhere(texts, self.said["EVERYWHERE"])
        units = {key: Unit(text) for key, text in texts.items()}
        for key, unit in units.items():
            if not unit.same and unit.function.body:
                raise NativeError(f"native: {name_of(texts[key])} is not written back as it is\n{texts[key]}\n{unit.text()}")
        self.units = {name_of(texts[key]): unit for key, unit in units.items()}
        self.replaced = {name_of(text) for text in texts.values() if "_ORIGINAL(" in HEAD.search(text)[0]}
        self.pointers = self.channels()
        done = {}
        for key, unit in units.items():
            name = name_of(texts[key])
            self.in_function(name, unit)
            done[key] = unit.text() if unit.function.body else unit.head + "{\n}" + unit.ending + unit.tail
            old, new = HEAD.search(before[key])[0], HEAD.search(done[key])[0]
            if old != new:
                self.heads[old] = new
            done[key] = self.said["ADDED"].get(name, "") + self.saying(name, done[key])
        if set(self.said["SAYS"]) - set(self.units):
            raise NativeError("native: SAYS: " + ", ".join(sorted(set(self.said["SAYS"]) - set(self.units))))
        said = {field for _, fields in self.said["FIELDS"] for field in fields.split()}
        if said != self.used:
            raise NativeError("native: FIELDS: " + ", ".join(sorted(said ^ self.used)))
        return done

    def saying(self, name, text):
        """The text with what the rules say above the function (SAYS)"""
        if name not in self.said["SAYS"]:
            return text
        text, found = re.subn(r"\A(\s*)/\*.*?\*/\n", lambda old: old[1] + "\n".join(comment_lines(self.said["SAYS"][name])) + "\n",
                              text, count=1, flags=re.S)
        if not found:
            raise NativeError(f"native: SAYS: nothing is said above {name}")
        return text

    def files(self, files):
        """The files with what the rules say they have (FILES)"""
        if set(self.said["FILES"]) - {file for file, _, _ in files}:
            raise NativeError("native: FILES: a file that is not there")
        return [(file, self.said["FILES"].get(file, about), entries) for file, about, entries in files]

    def taking(self, text):
        """The text with what the function takes said another way (TAKES)"""
        old, new = self.said["TAKES"].get(name_of(text), ("", ""))
        if f"({old})\n{{" not in text and old:
            raise NativeError(f"native: TAKES: {name_of(text)} does not take {old}")
        return text.replace(f"({old})\n{{", f"({new})\n{{", 1) if old else text

    def channels(self):
        """{function: its variables that are a channel}: what CHANNEL() is given, what is given to a parameter that is one,
        and what is set to one of those or from it"""
        found = {name: set() for name in self.units}
        params = {name: [param[2] for param in unit.function.params] for name, unit in self.units.items()}
        nodes = {name: [node for node in expressions(unit) if node.kind in ("call", "assign")]
                 for name, unit in self.units.items()}

        def is_channel(name, node):
            return node.kind == "name" and (node.value in found[name] or node.value in self.numbers)
        while True:
            total = sum(map(len, found.values()))
            for name, own in found.items():
                for node in nodes[name]:
                    if node.kind == "assign":
                        left, right = node.parts
                        if node.value == "=" and left.kind == right.kind == "name" and (
                                is_channel(name, left) or is_channel(name, right)):
                            own.update({left.value, right.value} - set(self.numbers))
                    elif called(node) == "CHANNEL":
                        own.update({node.parts[1].value} - set(self.numbers))
                    elif called(node) in params:
                        for param, given in zip(params[called(node)], node.parts[1:]):
                            if is_channel(name, given):
                                found[called(node)].add(param)
                            elif param in found[called(node)] and given.kind == "name":
                                own.add(given.value)
            if sum(map(len, found.values())) == total:
                return found

    def in_function(self, name, unit):
        own = variables(unit)
        channels = {each for each in self.pointers[name] if own[each] == ("uint16_t", 0)}
        self.hand_back(name, unit)
        for statement in alone(unit):
            for value in statement.expressions:
                self.in_expression(name, value, own)
        self.by_name(name, unit)
        for param in unit.function.params:
            if param[2] in channels:
                self.head(unit, f"uint16_t {param[2]}", f"struct {self.record} *{param[2]}")
        self.declared(unit, channels)
        self.left(name, unit)

    def in_expression(self, name, node, own):
        if node.kind == "member":
            chain, record = [node.value], node.parts[0]
            while record.kind == "member":
                chain.insert(0, record.value)
                record = record.parts[0]
            if called(record) == "CHANNEL":
                fields = [each.lstrip("->.") for each in chain]
                if len(fields) == 2 and fields[0] in self.families:
                    del fields[0]
                if len(fields) != 1 or fields[0] not in self.kinds:
                    raise NativeError(f"native: {name}: a channel has no field {'.'.join(fields)}")
                become(node, member(self.channel(record.parts[1]), fields[0]))
        if node.kind == "member" and node.parts[0].kind in ("name", "index") and node.value.lstrip("->.") in self.kinds \
                and (node.parts[0].kind == "index" or node.parts[0].value in self.pointers[name]):
            self.used.add(node.value.lstrip("->."))
            return
        if node.kind == "name" and node.value in self.variables and node.value not in own:
            become(node, self.of_state(node.value))
            return
        if node.kind == "assign" and node.parts[0].kind == "name" and node.parts[0].value in self.pointers[name] \
                and own[node.parts[0].value][0] == "uint16_t":
            left, right = node.parts
            if node.value == "+=" and right.kind == "number" and int(right.value.rstrip("u"), 0) == self.size:
                become(node, Expression("postfix", "++", [left], 0, 0))
            elif node.value == "=" and right.kind == "name" and right.value in self.numbers:
                node.parts[1] = Expression("unary", "&", [self.channel(right)], 0, 0)
            elif node.value != "=" or right.kind not in ("name", "unary") or right.kind == "unary" and right.value != "&":
                raise NativeError(f"native: {name}: what is done to the channel {left.value}")
            return
        function = called(node)
        if function in self.pointers:
            for at, param in enumerate(self.units[function].function.params):
                given = node.parts[at + 1]
                if param[2] in self.pointers[function] and given.kind == "name" and given.value in self.numbers:
                    node.parts[at + 1] = Expression("unary", "&", [self.channel(given)], 0, 0)
        for part in node.parts:
            self.in_expression(name, part, own)

    def by_name(self, name, unit):
        """What the function has by the address the original knows it by: a function, or some data"""
        functions, loads = set(self.entries.values()), self.said["LOADS"]
        for node in list(expressions(unit)):
            if node.kind == "assign" and node.value == "=" and node.parts[0].kind == "member" \
                    and node.parts[0].value.lstrip("->.") in self.said["POINTERS"] \
                    and node.parts[1].kind == "number" and int(node.parts[1].value.rstrip("u"), 0) == 0:
                node.parts[1] = named("NULL")
            if node.kind == "call":
                for given in node.parts[1:]:
                    kind = self.patches.get(given.value[:-8]) if given.kind == "name" and given.value.endswith("_ADDRESS") else None
                    if kind and called(node) in loads.values():
                        node.parts[0] = named(loads[kind])
        for node in expressions(unit):
            if node.kind == "name" and node.value.endswith("_ADDRESS"):
                own = node.value[:-8]
                if own in self.patches:
                    self.given.setdefault(self.patches[own], {})[own] = None
                elif own not in functions and own not in self.said["DATA"]:
                    raise NativeError(f"native: {name} has the address of {own}\n{unit.text()}")
                node.value = own

    def channel(self, node):
        """A channel by what names it: a variable, or its number"""
        if node.kind != "name":
            raise NativeError("native: a channel that is no name")
        if node.value not in self.numbers:
            return node
        return Expression("index", None, [self.of_state(self.array), node], 0, 0)

    def of_state(self, name):
        return Expression("member", f".{name}", [named(self.state)], 0, 0)

    def hand_back(self, name, unit):
        """Nothing, for a function whose result nobody reads; and nobody is given it"""
        nothing = self.said["NOTHING"]
        if name in nothing:
            self.head(unit, re.compile(r"^\w+ (?=[^\n]*\([^\n]*\)$)", re.M), "void ")
        for each, braces in lists(unit.function):
            at = 0
            while at < len(each):
                statement = each[at]
                value = statement.expressions[0] if statement.expressions else None
                if name in nothing and statement.kind == "return" and value:
                    statement.expressions = []
                    if value.kind == "call":
                        before = Statement("expression", 0)
                        before.expressions = [value]
                        if braces:
                            each.insert(at, before)
                            at += 1
                        else:
                            each[at] = Statement("block", 0)
                            each[at].body = [before, statement]
                elif statement.kind == "expression" and value.kind == "assign" and called(value.parts[1]) in nothing:
                    statement.expressions = [value.parts[1]]
                at += 1
        body = unit.function.body
        if name in nothing and body and body[-1].kind == "return":
            body.pop()

    def declared(self, unit, channels):
        """The variables that are a channel as pointers to one; the ones nothing uses any more, gone"""
        there = [node.value for node in expressions(unit) if node.kind == "name"]
        for each, _ in lists(unit.function):
            for statement in [one for one in each if one.kind == "declare"]:
                pointers = [(name, 1, named("NULL")) for name, _, value in statement.names if name in channels and name in there]
                names = [one for one in statement.names if one[0] not in channels and one[0] in there]
                at, new = each.index(statement), []
                for kind, found in ((statement.type, names), (f"struct {self.record}", pointers)):
                    if found:
                        one = Statement("declare", 0)
                        one.type, one.names = kind, found
                        one.expressions = [value for _, _, value in found if value is not None]
                        new.append(one)
                each[at:at + 1] = new

    def left(self, name, unit):
        """No channel by its place, nor by one that is no pointer"""
        for node in expressions(unit):
            if node.kind == "name" and node.value in ("CHANNEL", "CHANNEL_ADDRESS"):
                raise NativeError(f"native: {name} still has {node.value}\n{unit.text()}")

    @staticmethod
    def head(unit, old, new):
        """The function's own line, with something in it written another way"""
        at = HEAD.search(unit.head).start()
        line = re.sub(old if isinstance(old, re.Pattern) else rf"\b{re.escape(old)}\b", lambda _: new, unit.head[at:])
        if line == unit.head[at:]:
            raise NativeError(f"native: not in {unit.head[at:]!r}: {old}")
        unit.head = unit.head[:at] + line

    # ---- the files beside them ----

    @staticmethod
    def structure(tag, groups):
        """A structure's lines; 'groups': [(what its members are or None, the members)]"""
        lines = [f"struct {tag}", "{"]
        for number, (what, members) in enumerate(groups):
            lines += [""] * bool(number) + ([f"\t/* {what} */"] if what else []) + [f"\t{each};" for each in members]
        return "\n".join([*lines, "};", ""])

    def field(self, name):
        kinds = self.kinds[name]
        if len(kinds) != 1:
            raise NativeError(f"native: the field {name} is of {len(kinds)} types")
        return declared(next(iter(kinds)), name)

    def structures(self):
        names = sorted(self.numbers, key=self.numbers.get)
        # (the state's, in the order the original had them)
        kinds = [f"{kind} {name}" for name, kind in self.variables.items()]
        kinds.insert(self.before, f"struct {self.record} {self.array}[{self.array.upper()}]")
        handler, what = self.said["HANDLER"]
        wide = max(map(len, self.said["NUMBERS"])) + 1
        return "\n".join([
            f"/* {self.said['CHANNELS']} */", "enum", "{", *(f"\t{name}," for name in names), f"\t{self.array.upper()}", "};", "",
            *(f"#define {name:<{wide}}{number} /* {said} */" for name, (number, said) in self.said["NUMBERS"].items()), "",
            *(self.structure(tag, [(None, [declared(kind, name) for name, kind in members.items()])])
              for tag, members in self.said["RECORDS"].items()),
            f"/* {what} */", f"struct {self.record};", f"typedef void (*{handler})(struct {self.record} *{self.record});", "",
            self.structure(self.record, [(what, [self.field(name) for name in fields.split()])
                                         for what, fields in self.said["FIELDS"]]),
            self.structure(self.state, [(None, kinds)]),
            f"extern struct {self.state} {self.state};", "",
            "/* the data, which the game loads from its assets by these names (runtime/src/sound_program.c) */", "",
            *self.data(), "/* the functions a number stands for */", "",
            *(f"extern const {handler} {name}{self.rows(rows, many)};\n"
              for name, (_, rows, many) in self.said["ROUTINES"].items())]) + "\n"

    @staticmethod
    def rows(rows, many):
        return (f"[{rows}]" if rows else "") + f"[{many}]"

    def data(self):
        """The pointers to the data: each table's, and those of one kind together with what they are"""
        for name, kind in {**self.said["DATA"], **self.said["MADE"]}.items():
            yield f"extern const void *{name}_data;\n#define {name} ((const {kind} *){name}_data)\n"
        for kind, names in self.given.items():
            yield "\n".join([f"/* {self.said['OF_RECORD'][kind]} */", *(
                f"extern const void *{name}_data;\n#define {name} ((const struct {kind} *){name}_data)" for name in names), ""])

    def header(self, text):
        """sound.h with the structures and the pointers in place of the places"""
        def without(text, ends, new=""):
            at, end = (text.find(each) for each in ends)
            if not 0 < at < end:
                raise NativeError(f"native: sound.h has no part {ends}")
            return text[:at] + new + text[end:]
        text = without(without(without(text, PACKED), PLACES), MEMORY, self.structures())
        for old, new in self.heads.items():
            if text.count(f"\n{old};\n") != 1:
                raise NativeError(f"native: sound.h does not have {old}")
            text = text.replace(f"\n{old};\n", f"\n{new};\n")
        for name in self.said["NOTHING"]:       # (one the game has its own of is declared as the original too)
            text = re.sub(rf"^\w+ {name}\(", f"void {name}(", text, flags=re.M)
        for name in self.said["GONE"]:
            text = re.sub(rf"^\w+ {name}\([^\n]*\);\n", "", text, flags=re.M)
        # (the board's registers are the self test's, which nothing builds: they go with it)
        ports = re.search(r"/\* the board's registers on the Z80's bus.*?\*/\n(?:#define \w+ 0x\w+\n)+", text, re.S)
        kept = "\n".join(self.said["ADDED"].get(name, "") + unit.text() for name, unit in self.units.items()
                         if name in self.replaced)
        self.ports = "".join(line for line in ports[0].splitlines(True)
                             if not line.startswith("#define") or re.search(rf"\b{line.split()[1]}\b", kept))
        text = text.replace(ports[0] + "\n", "", 1)
        # (the numbers no function has any more)
        own = "\n".join(unit.text() for unit in self.units.values())
        for line in re.findall(r"^#define (?:PCM|SOUND|[A-Z]+)_\w+ 0x\w+\n", text, re.M):
            if not re.search(rf"\b{line.split()[1]}\b", own):
                text = text.replace(line, "", 1)
        text = re.sub(r"^/\* numbers the code uses, by name [^\n]*\n\n", "", text, flags=re.M)
        text = re.sub(r"^/\* the numbers of the tables' entries[^\n]*", f"/* {self.said['NUMBERED']} */", text, count=1, flags=re.M)
        return text.replace("#include \"sound/layer.h\"\n", "#include \"sound/layer.h\"\n" + "".join(
            f"\n#include {name}\n" for name in self.said["INCLUDES"]), 1)

    def values(self, kind):
        """How many bytes each of a value's or a record's parts has"""
        members = self.said["RECORDS"].get(kind.replace("struct ", ""))
        found = "".join(str(SIZES[each]) for each in members.values()) if members else str(SIZES[kind])
        return "1" if set(found) == {"1"} else found

    def tables(self, text):
        """tables.c: the program's state, the tables of functions, and the pointers to the data"""
        handler = self.said["HANDLER"][0]
        lines = [f"/* the program's state */\nstruct {self.state} {self.state};", ""]
        for name, (place, rows, many) in self.said["ROUTINES"].items():
            entries = [self.entries.get(self.word(place + 2 * at)) for at in range((rows or 1) * many)]
            if None in entries:
                raise NativeError(f"native: ROUTINES: {name} has an entry that is no function")
            # (a kit's first is no drum)
            entries = [self.said["IDLE"] if each in self.said["NOTHING"] else each for each in entries]
            lines += [f"const {handler} {name}{self.rows(rows, many)} =", "{"]
            for row in range(rows or 1):
                own = entries[row * many:row * many + many]
                lines += ["\t{"] * bool(rows) + wrapped(own, "\t\t" if rows else "\t") + ["\t},"] * bool(rows)
            lines += ["};", ""]
        every = {**self.said["DATA"],
                 **{name: f"struct {kind}" for kind, names in self.given.items() for name in names}}
        lines += [f"const void *{name}_data;" for name in (*every, *self.said["MADE"])]
        lines += ["", "/* the data by its names in the assets, each with where its pointer is and what it is made of */",
                  "const sound_table sound_tables[] =", "{"]
        lines += [f'\t{{ "{name}", &{name}_data, {256 if name in self.said["DATA"] else 1}, sizeof({kind}), "{self.values(kind)}" }},'
                  for name, kind in every.items()]
        lines += ["};", "", "const size_t sound_table_count = sizeof(sound_tables) / sizeof(sound_tables[0]);", ""]
        head, registers = re.match(r'(.*?#include "sound\.h"\n\n)(/\* registers .*?\n\n)', text, re.S).groups()
        return head + registers + "\n".join(lines)


def declared(kind, name):
    """A type, which may be a pointer's or an array's, with the name of what is of it"""
    kind, _, many = kind.partition("[")
    return kind.strip() + ("" if kind.endswith("*") else " ") + name + (f"[{many}" if many else "")


def wrapped(names, indent, wide=112):
    """Names with commas, as many as fit a line"""
    lines = [indent]
    for name in names:
        if len(lines[-1]) + len(name) + 2 > wide:
            lines.append(indent)
        lines[-1] += ("" if lines[-1] == indent else " ") + name + ","
    return lines
