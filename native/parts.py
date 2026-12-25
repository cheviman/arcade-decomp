"""
Name:        parts.py
Description: what is read or written wider or narrower than the variables it has, by those variables
Version:     0.1.0
Created:     24-12-2026
Modified:    24-12-2026
Author:      Sebastian Toyos

The 68000 clears two words with one long write, and reads the first byte of a word to look at half of it. Here the write
is two, and the read is of the part, where the part has a name of its own.
"""
from . import tree, value as v
from .program import inner_blocks, statements, change_values
from .symbols import Symbol

MEMORY = ("field", "global", "array", "element", "part", "inside", "deref")


class Parts:
    def __init__(self, program, extra=None):
        """'extra': the names ram.h lacks, name -> (address, bits, signed)"""
        self.program, self.symbols, self.extra = program, program.symbols, extra or {}
        for name, (address, bits, signed) in self.extra.items():
            self.symbols.names[name] = Symbol(name, "variable", bits, signed, address)
        self.by_place = {}
        for name, symbol in self.symbols.names.items():
            if symbol.kind == "variable" and symbol.address is not None and symbol.area != "registers":
                self.by_place.setdefault((symbol.address, symbol.bits), name)
        self.count = 0

    # ---- which variables are in some bytes ----

    def where(self, leaf):
        """(what finds the variable at a number of bytes from the leaf's start and with so many bits, the leaf's bytes from
        there, its bits) for a leaf of the memory, or None"""
        key = leaf[3]
        if key[0] == "part" and key[1].startswith("AT"):
            inner = leaf[4][0]
            found = self.where(inner) if inner[0] == "leaf" else None
            if found is None:
                return None
            get, start, bits = found
            wide = int(key[1][2:])
            return get, start + bits // 8 - signed32(key[2]) - wide // 8, wide
        if key[0] == "field":
            structure = self.symbols.structs[self.symbols.names[key[1]].struct]
            at = structure.fields[key[2]].offset

            def field(offset, bits):
                for name, one in structure.fields.items():
                    if one.offset == at + offset and one.bits == bits and one.count == 1:
                        return v.leaf(bits, one.signed, ("field", key[1], name), *leaf[4])
                return None
            return field, 0, leaf[1]
        if key[0] == "global":
            symbol = self.symbols.names.get(key[1])
            if symbol is None or symbol.kind != "variable" or symbol.address is None or symbol.area == "registers":
                return None

            def variable(offset, bits):
                name = self.by_place.get((symbol.address + offset, bits))
                return v.leaf(bits, self.symbols.names[name].signed, ("global", name)) if name else None
            return variable, 0, leaf[1]
        if key[0] == "array" and leaf[4][0][0] == "c":
            symbol, index = self.symbols.names[key[1]], leaf[4][0][2]
            if symbol.step != symbol.bits // 8:
                return None

            def element(offset, bits):
                if bits != symbol.bits or offset % symbol.step:
                    return None
                return v.leaf(bits, symbol.signed, key, v.number(index + offset // symbol.step, 32))
            return element, 0, leaf[1]
        return None

    def tiles(self, leaf):
        """The variables a leaf's bytes are, from the first: one if there is one as wide, or None"""
        found = self.where(leaf)
        if found is None:
            return None
        get, start, bits = found
        out, at = [], 0
        while at < bits:
            for wide in (32, 16, 8):
                if wide <= bits - at and (wide < bits or leaf[3][0] == "part"):
                    one = get(start + at // 8, wide)
                    if one is not None:
                        out.append(one)
                        at += wide
                        break
            else:
                return None
        return out

    # ---- the change ----

    def read(self, value):
        def change(part):
            kind = part[0]
            if kind == "leaf" and part[3][0] == "part" and part[3][1].startswith("AT"):
                found = self.tiles(part)
                if not found:
                    return None
                total = None
                for one in found:
                    wide = v.zext(one, part[1])
                    total = wide if total is None else v.make("or", v.shift("shl", total, one[1]), wide)
                self.count += 1
                return total
            if kind in ("trunc", "shr", "sar", "and"):
                return self.narrow(part)
            return None
        new = v.replace(value, change)
        return value if new is value else v.simple(new)

    def narrow(self, part):
        """A part of a variable that has a name of its own"""
        kind, bits, inner = part[:3]
        low, wide = 0, None
        if kind == "trunc":
            wide = bits
            if inner[0] in ("shr", "sar"):
                inner, low = inner[2], inner[3]
        elif kind in ("shr", "sar"):
            low, wide = part[3], inner[1] - part[3]
        elif part[3][0] == "c" and part[3][2] in (0xFF, 0xFFFF):
            wide = part[3][2].bit_length()
        if wide not in (8, 16) or inner[0] != "leaf" or inner[3][0] not in ("field", "global") or wide >= inner[1] or low % 8 \
                or low + wide > inner[1]:
            return None
        found = self.where(inner)
        one = found and found[0]((inner[1] - low - wide) // 8, wide)
        if not one:
            return None
        self.count += 1
        return one if kind == "trunc" else (v.sext if kind == "sar" else v.zext)(one, bits)

    def run(self):
        for function in self.program.functions.values():
            # (the writes that keep a part first: what they read is not a read)
            function.body[:] = self.body(function.body)
            for statement in statements(function.body):
                change_values(statement, self.read)
            function.body[:] = self.body(function.body)
        return self.count

    def body(self, body):
        out = []
        for statement in body:
            for inner in inner_blocks(statement):
                inner[:] = self.body(inner)
            out += self.written(statement) if type(statement) is tree.Set else [statement]
        return out

    def written(self, statement):
        place, value = statement.place, statement.value
        half = self.kept(place, value)
        if half is not None:
            return [half]
        part = place[3][0] == "part" and place[3][1].startswith("AT")
        if not part and not (place[3][0] in ("field", "global") and self.apart(value, place)):
            return [statement]
        found = self.tiles(place)
        if not found or not part and len(found) != 2:
            return [statement]
        if len(found) == 1:
            self.count += 1
            return [tree.Set("=", found[0], value)]
        at, made = place[1], []
        if not v.pure(value):
            return [statement]
        for one in found:
            at -= one[1]
            made.append(tree.Set("=", one, v.cut(value, at, one[1])))
        # what is written first cannot be what is read after it
        reads = [[leaf for leaf in v.walk(one.value) if leaf[0] == "leaf" and leaf[3][0] in MEMORY] for one in made]
        for index, one in enumerate(made[:-1]):
            for later in reads[index + 1:]:
                if any(self.may_be(one.place, leaf) for leaf in later):
                    return [statement]
        self.count += 1
        return made

    def kept(self, place, value):
        """What writes a variable with a part of it as it was: the write of the other part, or None"""
        if place[3][0] not in ("field", "global", "array") or value[0] != "or":
            return None
        bits = place[1]
        for old, new in ((value[2], value[3]), (value[3], value[2])):
            for low in (8, 16):
                if low >= bits:
                    continue
                if old == v.make("and", place, v.number(v.full(bits) ^ v.full(low), bits)) and v.bits_set(new) <= v.full(low):
                    offset, wide, number = (bits - low) // 8, low, v.trunc(new, low)
                elif low * 2 == bits and old == v.zext(v.trunc(place, low), bits) and new[0] == "shl" and new[3] == low:
                    offset, wide, number = 0, low, v.trunc(new[2], low)
                elif low * 2 == bits and old == v.zext(v.trunc(place, low), bits) and new[0] == "c" and not new[2] & v.full(low):
                    offset, wide, number = 0, low, v.number(new[2] >> low, low)
                else:
                    continue
                found = self.where(place)
                one = found and found[0](offset, wide)
                if one:
                    self.count += 1
                    return tree.Set("=", one, number)
        return None

    @staticmethod
    def apart(value, place):
        """Whether two variables get two numbers: a constant, or two put together"""
        if value[0] == "c":
            return True
        return value[0] == "or" and value[2][0] == "shl" and value[2][3] == value[1] // 2 and value[3][0] == "zext" \
            and value[3][2][1] == value[1] // 2

    @staticmethod
    def may_be(place, leaf):
        """Whether what is read may be the place: not another field of the same record, nor another variable"""
        a, b = place[3], leaf[3]
        if a[0] == "field" and b[0] == "field" and a[1] == b[1] and place[4] == leaf[4]:
            return a[2] == b[2]
        if a[0] == "global" and b[0] == "global":
            return a[1] == b[1]
        return True

    def header(self, text):
        """ram.h with the extra names"""
        for name, (address, bits, signed) in sorted(self.extra.items(), key=lambda pair: pair[1][0]):
            lines = f"#define {name}_ADDRESS 0x{address:06X}u\n#define {name} BOARD{bits}{'S' * signed}({name}_ADDRESS)\n"
            wide = min((symbol.address, one) for one, symbol in self.symbols.names.items()
                       if symbol.kind == "variable" and symbol.address is not None and symbol.address <= address < symbol.address + symbol.bits // 8
                       and one != name and one not in self.extra)[1]
            at = text.index("\n", text.index(f"#define {wide} ")) + 1
            text = text[:at] + lines + text[at:]
        return text


def signed32(number):
    return number - (1 << 32) if number >> 31 else number
