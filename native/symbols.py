"""
Name:        symbols.py
Description: what the names of a decompiled program are: its variables, its tables, the structures and the ways to them
Version:     0.1.0
Created:     24-12-2026
Modified:    24-12-2026
Author:      Sebastian Toyos

Reads the ram.h and the game.h the decompiler writes. A structure is declared there from its last byte to its first
(the memory is kept the other way round); here a field's place is the program's own.
"""
import re
from dataclasses import dataclass, field

DEFINE = re.compile(r"#define (\w+)(\(\w+\))? (.*)")
WIDTH = re.compile(r"(u?)int(8|16|32)_t")


@dataclass
class Field:
    name: str
    offset: int
    bits: int
    signed: bool
    count: int = 1


@dataclass
class Struct:
    name: str
    size: int = 0
    fields: dict = field(default_factory=dict)
    note: str = ""


@dataclass
class Symbol:
    name: str
    kind: str                   # variable, array, record, element, table, datum, number, code
    bits: int = 32
    signed: bool = False
    address: int = None
    struct: str = None
    constant: bool = False      # of the program's data
    step: int = 0               # of an array: how far apart its elements are
    area: str = "variables"     # the part of ram.h it is in


def _scalar(text):
    match = WIDTH.search(text)
    return int(match.group(2)), not match.group(1)


def _struct_size(lines, at, fields, base):
    """Reads the members from lines[at] to the closing brace: (the line after it, their size). Offsets grow as declared"""
    offset, union = base, 0
    while True:
        line = lines[at].strip()
        if line.startswith("}"):
            return at + 1, offset - base
        if line in ("union", "struct"):
            inner = {}
            end = at + 2
            if line == "struct":
                end, size = _struct_size(lines, end, inner, offset)
            else:
                size, inner = 0, {}
                while not lines[end].strip().startswith("}"):
                    part = {}
                    if lines[end].strip() == "struct":
                        end, own = _struct_size(lines, end + 2, part, offset)
                    elif lines[end].strip() == "union":
                        end, own = _union_size(lines, end + 2, part, offset)
                    else:
                        own = _member(lines[end], part, offset)
                        end += 1
                    inner.update(part)
                    size = max(size, own)
                end += 1
            fields.update(inner)
            offset += size
            at = end
            continue
        offset += _member(line, fields, offset)
        at += 1


def _union_size(lines, at, fields, base):
    size = 0
    while not lines[at].strip().startswith("}"):
        if lines[at].strip() == "struct":
            at, own = _struct_size(lines, at + 2, fields, base)
        elif lines[at].strip() == "union":
            at, own = _union_size(lines, at + 2, fields, base)
        else:
            own = _member(lines[at], fields, base)
            at += 1
        size = max(size, own)
    return at + 1, size


def _member(line, fields, offset):
    match = re.match(r"\s*(?:const )?(\w+) (\w+)(?:\[(\w+)\])?;", line)
    bits, signed = _scalar(match[1])
    count = int(match[3], 0) if match[3] else 1
    if not match[2].startswith("pad_"):
        fields[match[2]] = Field(match[2], offset, bits, signed, count)
    return bits // 8 * count


class Symbols:
    def __init__(self, ram, game):
        self.names, self.structs, self.functions = {}, {}, {}
        self.addresses = {}             # NAME_ADDRESS -> its number
        self.code = {}                  # a routine's name -> its address, for the ones kept as values
        self.sections = []
        text = ram.read_text(encoding="utf-8")
        self._read_structs(text)
        area = "variables"
        for line in text.splitlines():
            if line.startswith("/*"):
                area = line.strip("/* ")
                self.sections.append(area)
            match = DEFINE.match(line)
            if match:
                self._define(match[1], match[2], match[3], area)
        for line in game.read_text(encoding="utf-8").splitlines():
            match = DEFINE.match(line)
            if match and match[1].endswith("_ADDRESS"):
                self.addresses[match[1]] = int(match[3].split()[0].rstrip("u"), 0)
                self.code[match[1][:-8]] = self.addresses[match[1]]
            match = re.match(r"extern (\w+) (\w+);", line)
            if match and WIDTH.match(match[1]):
                bits, signed = _scalar(match[1])
                self.names[match[2]] = Symbol(match[2], "variable", bits, signed, None, area="registers")

    def _read_structs(self, text):
        lines = text.splitlines()
        at = 0
        while at < len(lines):
            match = re.match(r"struct (\w+)$", lines[at])
            if not match:
                at += 1
                continue
            found = Struct(match[1])
            fields = {}
            at, found.size = _struct_size(lines, at + 2, fields, 0)
            for one in fields.values():
                one.offset = found.size - one.offset - one.bits // 8 * one.count
            found.fields = dict(sorted(fields.items(), key=lambda pair: (pair[1].offset, -pair[1].bits)))
            self.structs[found.name] = found

    def _define(self, name, argument, value, area):
        value = value.split("    /*")[0].strip()
        if re.fullmatch(r"-?(0x[0-9A-Fa-f]+|\d+)u?", value):
            number = int(value.rstrip("u"), 0)
            if name.endswith("_ADDRESS"):
                self.addresses[name] = number
            else:
                self.names[name] = Symbol(name, "number", address=number, area=area)
            return
        match = re.match(r"(?:RAM|BOARD)(8|16|32)(S?)\((\w+)_ADDRESS(?: \+ \(index\)(?: \* (\d+)u)?)?\)$", value)
        if match:
            self.names[name] = Symbol(name, "array" if argument else "variable", int(match[1]), bool(match[2]),
                                      self.addresses[match[3] + "_ADDRESS"], step=int(match[4] or 1) if argument else 0, area=area)
            return
        match = re.match(r"\(\((const )?struct (\w+) \*\)(ram|board|data_record)\(", value)
        if match:
            self.names[name] = Symbol(name, "record", struct=match[2], constant=bool(match[1]), area=match[3])
            return
        match = re.match(r"\(\*\((const )?(\w+) \*\)(ram|board|data_record)\(\(address\), \d\)\)", value)
        if match:
            bits, signed = _scalar(match[2])
            self.names[name] = Symbol(name, "element", bits, signed, constant=bool(match[1]), area=match[3])
            return
        match = re.match(r"\((\*?)\(const (\w+) \*\)(\w+)_data\)", value)
        if match:
            bits, signed = _scalar(match[2])
            self.names[name] = Symbol(name, "datum" if match[1] else "table", bits, signed, self.addresses.get(name + "_ADDRESS"),
                                      constant=True, area=area)
            return
        if value:
            raise SyntaxError(f"ram.h: {name} is {value!r}")
