"""
Name:        sound.py
Description: the native stage for a sound program: the Z80's C read, taken through the passes and written as C for no board
Version:     0.1.0
Created:     24-12-2026
Modified:    24-12-2026
Author:      Sebastian Toyos

Usage: python tools/core/native/sound.py DECOMPILED OUT WORK [--own-names]   (with the game's tools folder in the path)
DECOMPILED is what decompile_sound.py wrote, OUT gets the same files, WORK is a folder for what is only read here: the same C
with its header as the other programs' (ram.h, game.h). An address of 16 bits is one of 32 here once each variable has one use,
as a pointer; what the program reads by a computed address is said by where it falls: a record's field, a byte of its RAM, a
byte of its data. The game's profile says, all of it optional:
  SOUND_NATIVE_CHIP        {"record", "array", "first", "size", "count", "from"}: the sample chip's voices on the bus, a record each
  SOUND_NATIVE_ARRAYS      {record's macro: the name of the array of them}
  SOUND_NATIVE_ARITHMETIC  {function: "times" or "over"}: the program's own multiplications and divisions, said as * and /
  SOUND_NATIVE_WHOLE       (functions whose 16-bit values are one number each, not a pair of bytes)
  SOUND_NATIVE_POINTERS    (the 16-bit fields that hold an address)
  SOUND_NATIVE_HEADER      ((pattern, what it becomes)...), in the header; what no file says goes away from it afterwards
  SOUND_NATIVE_FILL, _COPY the runtime's functions a block move is said with
  SOUND_NATIVE_HELPERS     ((pattern, what it becomes)...)
  SOUND_NATIVE_MEMORY      a file with the program's variables and tables: the C has none of the original's addresses then
                           (sound_memory.py), and data.c in place of tables.c
  SOUND_NATIVE_HAND        a file with the functions a person wrote (hand.py); it goes with SOUND_NATIVE_MEMORY
  SOUND_NATIVE_NAMES       a file of better names for the variables: FUNCTION OLD NEW, a line each
"""
import re
import sys
from pathlib import Path

if __name__ == "__main__":
    sys.path[0] = str(Path(__file__).resolve().parent.parent)

from native import tree, value as v
from native.program import change_values, inner_blocks, statements, values
from native import tidy
from native.sound_memory import Memory
from native.stage import Stage, own as stage_own, write
from native.webs import coalesce, forward, own_names

RECORD = re.compile(r"^#define (\w+)\(address\) \(\((const )?struct (\w+) \*\)sound_(ram|rom)_at\(address\)\)", re.M)
BYTES = re.compile(r"^#define (\w+)\(address\) \(\(const uint8_t \*\)sound_rom_at\(address\)\)", re.M)
MOVES = ("z80_read8", "z80_read16", "z80_write8", "z80_write16")


class Settings:
    """The profile's SOUND_NATIVE_ settings, as stage.Stage asks for them"""

    def __init__(self, profile):
        for name in dir(profile):
            if name.startswith("SOUND_NATIVE_"):
                setattr(self, name[len("SOUND_"):], getattr(profile, name))


# ======== the C as the other programs' ========

class Header:
    """sound.h, and what of it the passes read as ram.h and game.h"""

    def __init__(self, text, chip):
        self.text, self.chip = text, chip
        self.arrays = {macro: (int(first, 16), int(size, 16)) for macro, first, size in re.findall(
            r"#define (\w+)_ADDRESS\(n\) \(0x(\w+)u \+ \(n\) \* 0x(\w+)u\)", text)}
        self.records = {match[1]: match[3] for match in RECORD.finditer(text)}
        self.bytes = BYTES.findall(text)
        self.lists = re.findall(r"^#define (\w+) \(\(uint8_t \*\)sound_ram_at\(\1_ADDRESS\)\)", text, re.M)
        self.chips = dict(re.findall(r"^#define (\w+) (0xF0\w\wu)$", text, re.M))
        self.numbers = {}

    def structs(self):
        """The structures from their last member to the first: ram.h's are laid the other way round"""
        for match in re.finditer(r"^struct (\w+)\n\{\n(.*?)\n\};", self.text, re.M | re.S):
            lines = []
            for line in match[2].split("\n"):
                found = re.match(r"\tuint8_t (\w+)\[(0x\w+)\];", line)
                if found and not found[1].startswith("pad_"):
                    lines += [f"\tuint8_t {found[1]}_{index};" for index in range(int(found[2], 0))]
                else:
                    lines.append(line)
            yield match[1], lines[::-1]

    def ram(self):
        out = ["/* variables */"]
        for name, lines in self.structs():
            out += [f"struct {name}", "{", *lines, "};", ""]
        for match in re.finditer(r"^#define (\w+)_ADDRESS 0x(\w+)u", self.text, re.M):
            self.numbers[match[1] + "_ADDRESS"] = int(match[2], 16)
            out.append(match[0])
        for name in re.findall(r"^#define (\w+) SOUND_RAM8\(\1_ADDRESS\)", self.text, re.M):
            out.append(f"#define {name} RAM8({name}_ADDRESS)")
        for name in self.lists:
            out.append(f"#define {name}(index) RAM8({name}_ADDRESS + (index))")
        for name, star in re.findall(r"^#define (\w+) \((\*?)\(const uint8_t \*\)\1_data\)", self.text, re.M):
            out.append(f"#define {name} ({star}(const uint8_t *){name}_data)")
        for match in RECORD.finditer(self.text):
            area = "ram" if match[4] == "ram" else "data_record"
            out.append(f"#define {match[1]}(address) (({match[2] or ''}struct {match[3]} *){area}((address), 1))")
        for name in [*self.bytes, "SOUND_DATA8"]:
            out.append(f"#define {name}(address) (*(const uint8_t *)data_record((address), 1))")
        out.append("#define SOUND_DATA16(address) (*(const uint16_t *)data_record((address), 2))")
        out.append("#define SOUND_RAM8(address) (*(uint8_t *)ram((address), 1))")
        out.append("#define SOUND_RAM16(address) (*(uint16_t *)ram((address), 2))")
        return "\n".join(out) + "\n"

    def source(self, text):
        """The C with what sound.h says in its own way as the others say it"""
        text = re.sub(r"\b(" + "|".join(self.arrays) + r")_ADDRESS\((\d+)\)",
                      lambda m: f"0x{self.arrays[m[1]][0] + int(m[2]) * self.arrays[m[1]][1]:04X}u", text)
        for name in self.lists:
            text = re.sub(rf"\b{name}\[([^\]]*)\]", rf"{name}(\1)", text)
        for name in self.bytes:
            text = re.sub(rf"\b{name}\(([^()]*)\)\[0\]", rf"{name}(\1)", text)
        for name, number in self.chips.items():
            text = re.sub(rf"\b{name}\b", number, text)
        text = re.sub(r"->(\w+)\[(\d+)u?\]", r"->\1_\2", text)
        return re.sub(r"^(\t*)AS16\((\w+\(\w+\)->)(\w+)\) = (\w+);", self.two, text, flags=re.M)

    def two(self, match):
        """A word over two fields of a byte: each by its name"""
        for _, lines in self.structs():
            names = [line.split()[1].rstrip(";") for line in lines[::-1]]
            if match[3] in names:
                other = names[names.index(match[3]) + 1]
        tabs, record, value = match[1], match[2], match[4]
        return f"{tabs}{record}{match[3]} = (uint8_t){value};\n{tabs}{record}{other} = (uint8_t)({value} >> 8);"


# ======== the passes of its own ========

def uses(value, name):
    return any(part[0] == "leaf" and part[3] in (("local", name), ("ref", name)) for part in v.walk(value))


def leaves(body):
    """Whether something in a body goes elsewhere than past its end"""
    return any(type(one) in (tree.Return, tree.Break, tree.Continue) for one in statements(body))


def mentions(statement, name):
    for one in statements([statement]):
        if any(uses(value, name) for value in values(one)) or type(one) is tree.Set and one.place[3] == ("local", name):
            return True
    return False


def gather_steps(body):
    """x++ goes past what comes after it in the block, which says x + 1 instead: the steps of an address end in one"""
    count = 0
    for statement in body:
        for block in inner_blocks(statement):
            count += gather_steps(block)
    index = 0
    while index < len(body) - 1:
        step, after = body[index], body[index + 1]
        by = step_of(step)
        if by is None or type(after) not in (tree.Set, tree.Do) and (mentions(after, step.place[3][1]) or leaves([after])):
            index += 1
            continue
        name, place = step.place[3][1], step.place
        if type(after) in (tree.Set, tree.Do):
            if any(part[0] == "leaf" and part[3] == ("ref", name) for value in values(after) for part in v.walk(value)):
                index += 1
                continue
            moved = v.make("add", place, by)
            change_values(after, lambda value: v.simple(v.replace(value, lambda part: moved if part == place else None)))
            if type(after) is tree.Set and after.place == place:
                del body[index]
                index = max(index - 1, 0)
                count += 1
                continue
        body[index], body[index + 1] = after, step
        count += 1
        index += 1
    return count


def step_of(statement):
    """The number a statement adds to a variable of 16 bits, if that is what it does"""
    if type(statement) is tree.Set and statement.place[3][0] == "local" and statement.place[1] in (16, 32):
        value = statement.value
        if value[0] == "add" and value[2] == statement.place and value[3][0] == "c":
            return value[3]
    return None


def arithmetic(program, kinds):
    """The program's own multiplications and divisions as * and /: the calls, and the functions go"""
    for function in program.functions.values():
        def change(part):
            if part[0] != "leaf" or part[3][0] != "call" or part[3][1] not in kinds:
                return None
            called = program.functions[part[3][1]]
            by_name = {name: v.zext(v.replace(kid, change), 32) for (_, name), kid in zip(called.params, part[4])}
            kind, first, second = kinds[part[3][1]]
            a = by_name[first]
            if kind == "minus":
                made = v.make("neg", a)
            elif kind == "times":
                made = v.make("mul", a, by_name[second])
            else:
                b = by_name[second]
                made = ("select", 32, v.make("eq", b, v.number(0, 32)), v.number(0, 32), ("uquo", 32, a, b))
            return v.trunc(made, part[1])
        for statement in statements(function.body):
            change_values(statement, lambda value: v.simple(v.replace(value, change)))
    drop(program, kinds)


def drop(program, names):
    for name in names:
        program.functions.pop(name, None)
    program._reads_first.clear()
    program.sign()


def loops_of(body, function):
    """for (;;) with its way out first or last, as while and do; and a count down from a number as a loop that counts"""
    count = 0
    for statement in body:
        for block in inner_blocks(statement):
            count += loops_of(block, function)
    index = 0
    while index < len(body):
        loop = body[index]
        if type(loop) is tree.Forever and loop.body:
            if len(loop.body) > 1 and type(loop.body[-1]) is tree.Break and type(loop.body[-2]) is tree.If and not loop.body[-2].no \
                    and len(loop.body[-2].yes) == 1 and type(loop.body[-2].yes[0]) is tree.Continue:
                loop.body[-2:] = [tree.If(v.negated(loop.body[-2].test), [tree.Break()], None)]
            first, last = loop.body[0], loop.body[-1]
            rest = loop.body[:-1]
            if way_out(last) and not own(rest, tree.Continue):
                body[index] = loop = tree.DoWhile(rest, v.negated(last.test))
                count += 1
            elif way_out(first) and len(loop.body) > 1:
                body[index] = loop = tree.While(v.negated(first.test), loop.body[1:])
                count += 1
        if type(loop) is tree.DoWhile and count_down(body, index, loop, function):
            count += 1
        index += 1
    return count


def way_out(statement):
    return type(statement) is tree.If and not statement.no and len(statement.yes) == 1 and type(statement.yes[0]) is tree.Break


def own(body, kind):
    """Whether a break or a continue of this loop is in its body"""
    for statement in body:
        if type(statement) is kind:
            return True
        if type(statement) in (tree.While, tree.DoWhile, tree.Forever, tree.For) or kind is tree.Break and type(statement) is tree.Switch:
            continue
        if any(own(block, kind) for block in inner_blocks(statement)):
            return True
    return False


def count_down(body, index, loop, function):
    """n = 16; do { ...; n--; } while (n != 0) as for (n = 0; n < 16; n++), or down where the loop looks at n"""
    test = loop.test
    if test[0] != "ne" or test[3][0] != "c" or test[3][2] or test[2][0] != "leaf" or test[2][3][0] != "local":
        return False
    count, name = test[2], test[2][3][1]
    if name in {param for _, param in function.params} or own(loop.body, tree.Continue):
        return False
    steps = [at for at, one in enumerate(loop.body) if type(one) is tree.Set and one.place[3] == ("local", name)]
    if len(steps) != 1 or loop.body[steps[0]].value != v.make("add", loop.body[steps[0]].place, v.number(-1, count[1])):
        return False
    before, after = loop.body[:steps[0]], loop.body[steps[0] + 1:]
    if any(mentions(one, name) for one in after):
        return False
    start = next((at for at in range(index - 1, -1, -1) if mentions(body[at], name)), None)
    if start is None or type(body[start]) is not tree.Set or body[start].place[3] != ("local", name) or body[start].value[0] != "c":
        return False
    times = body[start].value[2]
    inside = before + after
    zero, one = v.number(0, count[1]), v.number(1, count[1])
    if not times:
        return False
    if any(mentions(statement, name) for statement in before):
        body[index] = tree.For(tree.Set("=", count, v.number(times, count[1])), v.make("ne", count, zero),
                               tree.Set("=", count, v.make("add", count, v.number(-1, count[1]))), inside)
    else:
        body[index] = tree.For(tree.Set("=", count, zero), v.make("ult", count, v.number(times, count[1])),
                               tree.Set("=", count, v.make("add", count, one)), inside)
    del body[start]
    return True


# ======== what an address is ========

class Addresses:
    """Where each variable of 16 bits points: ("ram", macro, offset in the record), ("ram",), ("chip", macro, offset),
    ("data",), or None when nothing says it or two things do"""

    def __init__(self, program, header, pointers=()):
        self.program, self.header, self.symbols = program, header, program.symbols
        self.kinds, self.no, self.pointers = {}, set(), pointers

    def node(self, function, leaf):
        return function.name, ("*" if leaf[3][0] == "deref" else "") + leaf[3][1]

    def by_number(self, number):
        for macro, (first, size) in self.header.arrays.items():
            if first <= number < first + size * 64 and number < self.limit(macro):
                return "ram", macro, (number - first) % size
        chip = self.header.chip
        if chip and chip["first"] <= number < chip["first"] + 0x100:
            return "chip", chip["record"], number - chip["first"] & 0x87
        if number >= 0xF800:
            return ("ram",)
        return ("data",) if 0x100 <= number < 0xF000 else None

    def limit(self, macro):
        first = self.header.arrays[macro][0]
        return min([other for other, _ in self.header.arrays.values() if other > first] + [0x10000])

    @staticmethod
    def split(value):
        """(the terms of a sum but its number, the number)"""
        while value[0] in ("zext", "trunc") and (value[0] == "trunc" or value[2][1] >= 16):
            value = value[2]
        if value[0] == "add":
            left, a = Addresses.split(value[2])
            right, b = Addresses.split(value[3])
            return left + right, a + b
        if value[0] == "c":
            return [], value[2] - (1 << value[1]) if value[2] >> (value[1] - 1) and value[1] == 32 else value[2]
        return [value], 0

    def base(self, function, value):
        """(the variable an address starts from or None, its kind, the number added, whether something else is)"""
        terms, count = self.split(value)
        for index, term in enumerate(terms):
            rest = terms[:index] + terms[index + 1:]
            if term[0] != "leaf":
                continue
            key = term[3]
            if key[0] in ("local", "deref") and term[1] >= 16:
                node = self.node(function, term)
                if node in self.kinds or not rest and not count & ~0xFFFF:
                    return term, self.kinds.get(node), signed(count), bool(rest)
            if key[0] == "number":
                return None, self.by_number(self.header.numbers[key[1]] + signed(count)), 0, bool(rest)
            if key[0] == "field" and key[2] == (self.header.chip or {}).get("from"):
                return None, ("chip", self.header.chip["record"], self.header.chip["at"] + signed(count) & 0x87), 0, bool(rest)
            if key[0] == "field" and key[2] in self.pointers:
                return None, ("data",), 0, bool(rest)
            if key[0] in ("element", "call", "read") and key[1] in ("SOUND_DATA16", "z80_read16"):
                return None, ("data",), 0, bool(rest)
            if key[0] == "call" and key[1] in self.program.functions:
                return None, self.kinds.get((key[1], "return")), signed(count), bool(rest)
        if not terms:
            found = self.by_number(count & 0xFFFF)
            return None, found if found and found[0] != "data" else None, 0, False
        return None, None, 0, True

    def of(self, function, value):
        """What the address 'value' is"""
        _, kind, count, rest = self.base(function, value)
        if kind is None:
            return None
        if rest:
            return kind[:1]
        return kind if len(kind) == 1 else self.inside(kind[0], kind[1], kind[2] + count)

    def inside(self, area, macro, offset):
        """An address so far into a record, whichever it is: the chip's are 8 apart, with fields 80 further on"""
        return area, macro, offset & 0x87 if area == "chip" else offset % self.size(macro)

    def note(self, node, kind):
        if kind is None or node in self.no:
            return False
        old = self.kinds.get(node)
        if old is None:
            self.kinds[node] = kind
            return True
        if old == kind:
            return False
        new = old[:1] if old[0] == kind[0] else None
        if new is None:
            self.no.add(node)
            del self.kinds[node]
            return True
        if new == old:
            return False
        self.kinds[node] = new
        return True

    def size(self, macro):
        return self.symbols.structs[self.symbols.names[macro].struct].size

    def used(self, function, value):
        """What the records 'value' reads say of the variables they start from"""
        changed = False
        for part in v.walk(value):
            if part[0] == "leaf" and part[3][0] == "field":
                symbol = self.symbols.names[part[3][1]]
                terms, count = self.split(part[4][0])
                if len(terms) == 1 and terms[0][0] == "leaf" and terms[0][3][0] in ("local", "deref"):
                    kind = ("data",) if symbol.constant else self.inside("ram", part[3][1], -signed(count))
                    changed |= self.note(self.node(function, terms[0]), kind)
        return changed

    def run(self):
        program = self.program
        for function in program.functions.values():
            for statement in statements(function.body):
                for value in values(statement) + ([statement.place] if type(statement) is tree.Set else []):
                    self.used(function, value)
        changed, times = True, 0
        while changed and times < 40:
            changed, times = False, times + 1
            for function in program.functions.values():
                for statement in statements(function.body):
                    if type(statement) is tree.Set and statement.place[3][0] in ("local", "deref") and statement.place[1] == 16:
                        changed |= self.note(self.node(function, statement.place), self.of(function, statement.value))
                    if type(statement) is tree.Return and statement.value is not None and statement.value[1] == 16:
                        changed |= self.note((function.name, "return"), self.of(function, statement.value))
                    for value in values(statement):
                        for part in v.walk(value):
                            if part[0] == "leaf" and part[3][0] == "call" and part[3][1] in program.functions:
                                called = program.functions[part[3][1]]
                                for (kind, param), kid in zip(called.params, part[4]):
                                    if kind.stars:
                                        node = function.name, ("" if kid[3][0] == "ref" else "*") + kid[3][1]
                                        other = called.name, "*" + param
                                        changed |= self.note(other, self.kinds.get(node))
                                        changed |= self.note(node, self.kinds.get(other))
                                    elif v.WIDTHS[kind.name][0] == 16:
                                        changed |= self.note((called.name, param), self.of(function, kid))
        return len(self.kinds)

    # ---- said ----

    def place(self, function, value, bits):
        """What is at an address, as the leaf that reads or writes it"""
        kind = self.of(function, value)
        if kind is None:
            return None
        value = v.zext(value, 32)
        if len(kind) == 3:
            field = self.field(kind[1], kind[2], bits)
            if field:
                return v.leaf(bits, field.signed, ("field", kind[1], field.name), v.make("add", value, v.number(-field.offset, 32)))
        name = {"ram": "SOUND_RAM", "data": "SOUND_DATA"}.get(kind[0])
        return name and v.leaf(bits, False, ("element", f"{name}{bits}"), value)

    def half(self, function, value):
        """(the field of 16 bits that has the byte at an address, the bit it starts from), or None"""
        kind = self.of(function, value)
        if kind and len(kind) == 3:
            for low in (0, 8):
                field = self.field(kind[1], kind[2] - low // 8, 16)
                if field:
                    return v.leaf(16, field.signed, ("field", kind[1], field.name),
                                  v.make("add", v.zext(value, 32), v.number(-kind[2], 32))), low
        return None

    def field(self, macro, offset, bits):
        fields = self.symbols.structs[self.symbols.names[macro].struct].fields
        for one in fields.values():
            if one.offset == offset and one.bits == bits:
                return one
        return None

    def say(self):
        """The bus's reads and writes said by what is there"""
        count, left = 0, []
        for function in self.program.functions.values():
            def change(part):
                if part[0] != "leaf" or part[3][0] != "call" or part[3][1] not in MOVES[:2]:
                    return None
                bits = int(part[3][1][8:])
                half = bits == 8 and self.half(function, part[4][0])
                if half:
                    return v.fitted(v.cut(half[0], half[1], 8), part[1])
                made = self.place(function, v.replace(part[4][0], change), bits)
                if made is None:
                    left.append(f"{function.name}: {part}")
                return made and v.fitted(made, part[1])

            def walk(body):
                nonlocal count
                for at, statement in enumerate(body):
                    for block in inner_blocks(statement):
                        walk(block)
                    change_values(statement, lambda value: v.replace(value, change))
                    if type(statement) is tree.Do and statement.value[3][0] == "call" and statement.value[3][1] in MOVES[2:]:
                        bits = int(statement.value[3][1][9:])
                        address, value = statement.value[4]
                        half = bits == 8 and self.half(function, address)
                        if half:
                            field, low = half
                            kept = v.make("and", field, v.number(0xFF00 >> low, 16))
                            body[at] = tree.Set("=", field, v.make("or", kept, v.shift("shl", v.zext(v.trunc(value, 8), 16), low)))
                            count += 1
                            continue
                        made = self.place(function, address, bits)
                        if made is None:
                            left.append(f"{function.name}: {statement.value}")
                        else:
                            body[at] = tree.Set("=", made, v.trunc(value, bits))
                            count += 1
            walk(function.body)
        if left:
            for function in self.program.functions.values():
                for statement in statements(function.body):
                    if type(statement) is tree.Set and any(function.name + ":" in one and f"'{statement.place[3][1]}'" in one for one in left):
                        left.append(f"{function.name}: {statement.place[3]} = {statement.value} {self.kinds.get(self.node(function, statement.place))}")
            raise SystemExit("addresses nothing says where they fall:\n" + "\n".join(left[-24:]))
        return count


def signed(number):
    number &= 0xFFFF
    return number - 0x10000 if number >> 15 else number


def widen(program, kinds):
    """The variables that have an address, in 32 bits: a pointer's, that never goes past the end of the 64 KB"""
    wide = {node for node in kinds}
    count = 0
    for function in program.functions.values():
        mine = {name for name, (bits, _) in function.locals.items() if bits == 16 and (function.name, name) in wide}
        count += len(mine)

        def leaf(part):
            return v.leaf(32, False, part[3])

        def is_wide(part):
            return part[0] == "leaf" and part[1] == 16 and (
                part[3][0] == "local" and part[3][1] in mine or part[3][0] == "deref" and "*" + part[3][1] in mine
                or part[3][0] == "call" and (part[3][1], "return") in wide)

        def whole(value):
            """A value of 16 bits that is an address, in 32"""
            if is_wide(value):
                return one(value)[2] if value[3][0] == "call" else v.leaf(32, False, value[3], *[change(kid) for kid in value[4]])
            if value[0] in ("add", "sub"):
                a, b = whole(value[2]), None
                if value[3][0] == "c":
                    b = v.number(signed(value[3][2]), 32)
                return v.make(value[0], a, b if b is not None else whole(value[3]))
            if value[0] == "select":
                return v.make("select", change(value[2]), whole(value[3]), whole(value[4]))
            if value[0] == "trunc" and value[2][1] == 32:
                return whole32(value[2])
            return v.zext(change(value), 32)

        def whole32(value):
            if value[0] == "add":
                return v.make("add", whole32(value[2]), whole32(value[3]))
            if value[0] == "c":
                return v.number(signed(value[2]), 32) if value[2] > 0xFFFF else value
            return change(value)

        def has(value):
            return any(is_wide(part) for part in v.walk(value))

        def one(part):
            if part[0] == "zext" and part[1] == 32 and part[2][1] == 16 and has(part[2]):
                return whole(part[2])
            if part[0] == "leaf" and part[3][0] == "call" and part[3][1] in program.functions:
                called = program.functions[part[3][1]]
                kids = []
                for (kind, param), kid in zip(called.params, part[4]):
                    if not kind.stars and (called.name, param) in wide:
                        kids.append(whole(kid))
                    else:
                        kids.append(change(kid))
                bits = 32 if (called.name, "return") in wide else part[1]
                made = part[:1] + (bits,) + part[2:4] + (tuple(kids),)
                return v.trunc(made, 16) if bits != part[1] else made
            if is_wide(part):
                return v.trunc(leaf(part), 16)
            return None

        def change(value):
            return v.replace(value, one)
        for statement in statements(function.body):
            if type(statement) is tree.Set:
                place = statement.place
                if is_wide(place):
                    statement.value = v.simple(whole(statement.value))
                    statement.place = leaf(place)
                    continue
                statement.place = place[:4] + (tuple(v.simple(change(kid)) for kid in place[4]),)
                statement.value = v.simple(change(statement.value))
                continue
            if type(statement) is tree.Return and statement.value is not None and (function.name, "return") in wide:
                statement.value = v.simple(whole(statement.value))
                continue
            if type(statement) is tree.Do and statement.value[1] == 16 and is_wide(statement.value):
                statement.value = whole(statement.value)
                continue
            change_values(statement, lambda value: v.simple(change(value)))
    for function in program.functions.values():
        for name in list(function.locals):
            if function.locals[name][0] == 16 and (function.name, name) in wide:
                function.locals[name] = 32, False
        function.params = [(tree.Type("uint32_t", kind.stars) if (function.name, "*" * kind.stars + name) in wide else kind, name)
                           for kind, name in function.params]
        for kind, name in function.params:
            if not kind.stars:
                function.locals[name] = v.WIDTHS[kind.name]
        if (function.name, "return") in wide:
            function.type = tree.Type("uint32_t", 0)
    program._reads_first.clear()
    program.sign()
    return count


def next_to(a, b):
    """Whether the address b is the one after a"""
    (one, count), (other, more) = Addresses.split(a), Addresses.split(b)
    return one == other and signed(more - count) == 1


def bare(value):
    while value[0] == "zext":
        value = value[2]
    return value


BYTE_READS = {"SOUND_DATA8": "SOUND_DATA16", "SOUND_RAM8": "SOUND_RAM16"}


def words(program):
    """Two bytes read one after the other and put together, as the word they are; two halves of a field written one after
    the other, as one write"""
    symbols = program.symbols

    def byte(value):
        value = bare(value)
        if value[0] == "leaf" and value[1] == 8 and value[3][0] == "element":
            name = value[3][1]
            if BYTE_READS.get(name):
                return BYTE_READS[name], value[4][0]
            if symbols.names[name].constant:
                return "SOUND_DATA16", value[4][0]
        return None

    def one(part):
        if part[0] != "or":
            return None
        for low, high in ((part[2], part[3]), (part[3], part[2])):
            if high[0] == "shl" and high[3] == 8:
                up, down = bare(high[2]), bare(low)
                if up == ("trunc", 8, ("shr", 16, down[2], 8)) if down[0] == "trunc" else False:
                    return v.fitted(v.replace(down[2], one), part[1])
                a, b = byte(low), byte(high[2])
                if a and b and a[0] == b[0] and next_to(a[1], b[1]):
                    return v.fitted(v.leaf(16, False, ("element", a[0]), v.replace(a[1], one)), part[1])
        return None

    def join(body):
        for statement in body:
            for block in inner_blocks(statement):
                join(block)
        index = 0
        while index < len(body):
            first = body[index]
            if type(first) is tree.Set and first.place[3][0] == "field" and first.place[1] == 16 and v.contains(first.value, first.place):
                for after in range(index + 1, len(body)):
                    second = body[after]
                    if type(second) is not tree.Set:
                        break
                    if second.place == first.place:
                        made = v.simple(v.replace(second.value, lambda part: first.value if part == first.place else None))
                        if not v.contains(made, first.place):
                            second.value = made
                            del body[index]
                            index -= 1
                        break
                    if any(part == first.place for part in v.walk(second.value)) or uses_local(first, second):
                        break
            index += 1

    def pushed(body):
        """A word's two halves written to two bytes of the RAM, one after the other, as the word"""
        for statement in body:
            for block in inner_blocks(statement):
                pushed(block)
        index = 0
        while index < len(body) - 1:
            pair = body[index:index + 2]
            if all(type(one) is tree.Set and one.place[3] == ("element", "SOUND_RAM8") for one in pair):
                for low, high in (pair, pair[::-1]):
                    up = low_first(high.value)
                    if up and v.simple(v.trunc(up, 8)) == v.simple(low.value) \
                            and next_to(low.place[4][0], high.place[4][0]):
                        body[index:index + 2] = [tree.Set("=", v.leaf(16, False, ("element", "SOUND_RAM16"), low.place[4][0]), up)]
                        break
            index += 1

    def low_first(value):
        """The word whose high half a value is"""
        value = value[2] if value[0] == "trunc" else value
        return value[2] if value[0] == "shr" and value[1] == 16 and value[3] == 8 else None
    for function in program.functions.values():
        join(function.body)
        pushed(function.body)
        for statement in statements(function.body):
            change_values(statement, lambda value: v.replace(value, one))


def uses_local(first, second):
    """Whether what 'second' writes is in what 'first' works out"""
    whole = (first.value, *first.place[4])
    return any(part == second.place for value in whole for part in v.walk(value)) or not all(v.pure(value) for value in (first.value, second.value))


def blocks_moved(program, fill, copy):
    """A block move over itself, a byte further on, as the fill it is; another as a copy"""
    def walk(body):
        out = []
        for statement in body:
            for block in inner_blocks(statement):
                walk(block)
            if type(statement) is tree.Do and statement.value[0] == "leaf" and statement.value[3][:2] == ("call", "move_block"):
                source, to, count, _ = statement.value[4]
                away = v.make("sub", v.zext(to, 32), v.zext(source, 32))
                if (number_of(away, program) == 1 or next_to(source, to)) and out and type(out[-1]) is tree.Set and out[-1].place[1] == 8 and out[-1].value[0] == "c":
                    value = out.pop().value
                    times = v.make("add", v.zext(count, 32), v.number(1, 32))
                    statement = tree.Do(v.leaf(32, False, ("call", fill), v.zext(source, 32), v.zext(value, 32), times))
                else:
                    statement = tree.Do(v.leaf(32, False, ("call", copy), v.zext(to, 32), v.zext(source, 32), v.zext(count, 32)))
            out.append(statement)
        body[:] = out
    for function in program.functions.values():
        walk(function.body)


def number_of(value, program):
    """A value that is a number, with the names' numbers in it"""
    known = v.simple(v.replace(value, lambda part: v.number(program.symbols.addresses[part[3][1]], part[1])
                               if part[0] == "leaf" and part[3][0] == "number" and part[3][1] in program.symbols.addresses else None))
    return known[2] if known[0] == "c" else None


# ======== the stage ========

class SoundStage(Stage):
    def __init__(self, profile, source, work):
        settings, source, work = Settings(profile), Path(source), Path(work)
        self.chip = getattr(settings, "NATIVE_CHIP", None)
        self.header = Header((source / "sound.h").read_text(encoding="utf-8"), self.chip)
        work.mkdir(parents=True, exist_ok=True)
        write(work / "ram.h", self.header.ram())
        write(work / "game.h", "")
        for path in source.glob("*.c"):
            if path.name != "tables.c":
                write(work / path.name, self.header.source(path.read_text(encoding="utf-8")))
        super().__init__(settings, work)
        self.out_header, self.tables = self.header.text, (source / "tables.c").read_text(encoding="utf-8")
        if self.chip:
            self.program.symbols.structs[self.program.symbols.names[self.chip["record"]].struct].size = self.chip["size"]

    def own(self):
        program = self.program
        arithmetic(program, self.profile("ARITHMETIC", {}))
        self.steps()
        self.values()
        for _ in range(2):
            for function in program.functions.values():
                own_names(function)
                forward(function, stage_own(function), always=self.near)
            self.leave()
            words(program)
            self.halve_but(self.profile("WHOLE", ()))
        self.note("results always the same", tidy.results_always(program))
        self.back()
        self.steps()
        for function in program.functions.values():
            own_names(function)
            forward(function, stage_own(function), always=self.near)
        self.leave()
        words(program)
        fill = self.profile("FILL", "fill_bytes")
        self.note("loops said as they are", sum(loops_of(function.body, function) for function in program.functions.values()))
        self.note("fills", tidy.cleared(program, "z80_write8", fill))
        for function in program.functions.values():
            own_names(function)
            forward(function, stage_own(function), always=self.near)
        self.leave()
        self.note("loops that multiply", tidy.products(program))
        addresses = Addresses(program, self.header, self.profile("POINTERS", ()))
        self.note("variables with an address", addresses.run())
        self.addresses = addresses
        self.note("writes by what is there", addresses.say())
        self.note("addresses in 32 bits", widen(program, addresses.kinds))
        self.note("functions that gave back what they were given", tidy.gives_back_its_own(program))
        blocks_moved(program, fill, self.profile("COPY", "copy_bytes"))
        words(program)
        for function in program.functions.values():
            own_names(function)
        pairs = tidy.byte_pairs(program, self.of_the_data)
        for function in program.functions.values():
            forward(function, stage_own(function), always=self.near)
            forward(function, pairs[function.name], always=lambda value: True)
        words(program)
        for function in program.functions.values():
            forward(function, stage_own(function), always=self.near)
        tidy.filled_from(program, fill)
        self.halve(16, narrow=True)
        self.steps()
        self.leave()

    def halve_but(self, whole):
        """The variables of 16 bits that hold two of 8, apart; none of the functions 'whole'"""
        functions = self.program.functions
        kept = {name: functions[name] for name in whole}
        order = list(functions)
        for name in kept:
            del functions[name]
        self.halve(16)
        self.halve(16, narrow=True)
        functions.update(kept)
        for name in order:
            if name in functions:
                functions[name] = functions.pop(name)

    def of_the_data(self, value):
        """Whether a value is a byte of the program's data, that is always the same"""
        if value[0] != "leaf" or value[3][0] not in ("element", "field"):
            return False
        return value[3][1] in ("SOUND_DATA8", "SOUND_DATA16") or self.program.symbols.names[value[3][1]].constant

    @staticmethod
    def near(value):
        """A variable, or a number away from one"""
        if value[0] == "add" and value[3][0] == "c":
            return value[2][0] == "leaf" and value[1] == 32 and value[2][3][0] in ("local", "number")
        return value[0] == "c" or value[0] == "leaf" and value[3][0] in ("local", "number")

    def steps(self):
        self.note("steps gathered", sum(gather_steps(function.body) for function in self.program.functions.values()))

    def shown(self):
        program = self.program
        self.note("ends said once", tidy.same_ends(program))
        self.note("loops said as they are", sum(loops_of(function.body, function) for function in program.functions.values()))
        self.note("searches", tidy.searches(program))
        self.note("loops that count to a variable", tidy.known_counts(program))
        self.note("pointers through a record that are an index", tidy.own_index(program))
        for function in program.functions.values():
            own_names(function)
        self.leave()
        for function in program.functions.values():
            forward(function, stage_own(function), always=self.near)
            coalesce(function, lambda one, other: other)
        self.note("halves joined", tidy.halves_joined(program))
        for function in program.functions.values():
            own_names(function)
            forward(function, stage_own(function), always=lambda value: self.near(value) or tidy.is_piece(value))
        self.leave()
        self.note("variables that are a high half", tidy.high_halves(program))
        self.note("pieces of one variable", tidy.pieces(program))
        words(program)
        tidy.filled_from(program, self.profile("FILL", "fill_bytes"))
        self.note("two counts as one", tidy.one_count(program))
        tidy.bit_tests(program)
        self.note("pieces of one variable", tidy.pieces(program))
        self.note("loops that multiply", tidy.products(program))
        tidy.whole_sums(program)
        self.note("steps joined", tidy.steps_joined(program))
        self.note("ends said once", tidy.same_ends(program))
        self.note("loops said as they are", sum(loops_of(function.body, function) for function in program.functions.values()))
        tidy.empty_loops(program)
        super().shown()
        # (the lists by their index now: a loop that counts and moves one needs one of the two)
        self.note("two counts as one", tidy.one_count(program))
        self.leave()

    # ---- the files ----

    def write(self, out):
        out, program = Path(out), self.program
        out.mkdir(parents=True, exist_ok=True)
        program.write(out)
        self.texts = []
        for path in [out / source.path.name for source in program.sources]:
            text = self.said(path.read_text(encoding="utf-8"))
            for pattern, new in self.profile("HELPERS", ()):
                text = re.sub(pattern, new, text, flags=re.M)
            self.texts.append(text)
        header, memory = self.write_header(), self.memory()
        if memory:
            self.texts = memory.texts(self.texts)
            header = memory.header(header)
            write(out / "data.c", memory.data(self.tables))
        else:
            write(out / "tables.c", self.tables)
        for source, text in zip(program.sources, self.texts):
            write(out / source.path.name, text)
        write(out / "sound.h", header)
        self.note("written", len(program.functions))

    def memory(self):
        """What sound_memory.py does, if the game asks for it"""
        files = [self.profile(name, None) for name in ("MEMORY", "HAND")]
        if not files[0]:
            return None
        return Memory(*(Path(name).read_text(encoding="utf-8") if name else "" for name in files))

    def said(self, text):
        """The records by the arrays they are in, and the pointers as C moves them"""
        for macro, array in self.profile("ARRAYS", {}).items():
            if self.chip and macro == self.chip["record"]:
                first, size = self.chip["first"], self.chip["size"]
            else:
                first, size = self.header.arrays[macro]

            def by_index(match):
                index, over = divmod(int(match[1], 16) - first, size)
                if over:
                    return match[0]
                return f"{array}[{index}]." if match[2] else f"&{array}[{index}]"
            text = re.sub(rf"\b{macro}\(0x(\w+)\)(->)?", by_index, text)

            def whole(match):
                index, over = divmod(int(match[1], 16) - first, size)
                if over or index < 0 or int(match[3], 16) != size:
                    return match[0]
                return f"memset(&{array}[{index}], {match[2]}, sizeof {array}[{index}])"
            text = re.sub(rf"\b{self.profile('FILL', 'fill_bytes')}\(0x(\w+), (\w+), 0x(\w+)\)", whole, text)
        text = re.sub(r"\b(\w+) = AFTER\(\1, 1\)", r"\1++", text)
        text = re.sub(r"\b(\w+) = AFTER\(\1, (\w+)\)", r"\1 += \2", text)
        text = re.sub(r"\bAFTER\((\w+), (-?\w+)\)->", lambda m: f"{m[1]}[{int(m[2], 0)}]." if int(m[2], 0) else f"{m[1]}->", text)
        text = re.sub(r"\bAFTER\((\w+), (-?)(\w+)\)", lambda m: f"{m[1]} {m[2] or '+'} {int(m[3], 0)}", text)
        text = re.sub(r"->(\w+)_(\d)\b", lambda m: f"->{m[1]}[{m[2]}]" if re.search(rf"\b{m[1]}\[", self.header.text) else m[0], text)
        text = re.sub(r"&= 0x([4-9A-F][0-9A-F]);", lambda m: f"&= ~0x{0xFF ^ int(m[1], 16):X};" if bin(int(m[1], 16)).count("1") > 4 else m[0], text)
        text = re.sub(r"(?ms)^[a-z][^\n]*\)\n\{\n.*?^\}\n", self.members, text)
        for name in self.header.lists:
            text = re.sub(rf"\b{name}\(([^()]*)\)", rf"{name}[\1]", text)
        return text

    def members(self, function):
        """A record's bytes by an index, as the member they are; another by the record: RECORD_BYTE(channel, i)"""
        text = function[0]

        def member(match):
            name, index, offset = match[1], match[2], int(match[3] or "0", 0)
            found = re.search(rf"struct (\w+) \*(?:\w+, \*)*{name}\b", text)
            for one, lines in self.header.structs() if found else ():
                fields = self.program.symbols.structs[one].fields
                at = [field for field in fields.values() if field.offset == offset and field.name.endswith("_0")]
                if one == found[1] and at:
                    return f"{name}->{at[0].name[:-2]}[{index}]"
            return f"RECORD_BYTE({name}, {index}{' + ' + match[3] if match[3] else ''})"
        return re.sub(r"SOUND_RAM8\(ADDRESS\((\w+)\) \+ (\w+(?:->\w+)?)(?: \+ (\w+))?\)", member, text)

    def write_header(self):
        text, program = self.header.text, self.program
        structs = program.symbols.structs

        def struct(match):
            fields = structs[match[1]].fields

            def member(line):
                one = fields.get(line[2]) or fields.get(line[2] + "_0")
                return f"\t{'' if one.signed else 'u'}int{one.bits}_t {line[2]}" if one else line[0]
            return re.sub(r"\tu?int(?:8|16)_t (\w*?)(\w+)", lambda line: member((line[0], "", line[1] + line[2])), match[0])
        text = re.sub(r"^struct (\w+)\n\{\n.*?\n\};", struct, text, flags=re.M | re.S)
        for name, symbol in program.symbols.names.items():
            if symbol.signed and symbol.kind in ("variable", "array"):
                text = re.sub(rf"^(#define {name} )SOUND_RAM8\(", r"\1SOUND_RAM8S(", text, flags=re.M)
                text = re.sub(rf"^(#define {name} \(\()uint8_t", r"\1int8_t", text, flags=re.M)
            if symbol.signed and symbol.kind in ("table", "datum"):
                text = re.sub(rf"^(#define {name} \(\*?\(const )uint8_t", r"\1int8_t", text, flags=re.M)
            if symbol.kind == "element" and name in self.header.bytes:
                kind = "int8_t" if symbol.signed else "uint8_t"
                text = re.sub(rf"^#define {name}\(address\).*", f"#define {name}(address) (*(const {kind} *)sound_rom_at(address))", text, flags=re.M)
        lines, functions = [], program.functions
        for line in text.split("\n"):
            found = re.match(r"[\w ]*?\b(\w+)\([^;]*\);$", line)
            if found and not line.startswith(("_Static", "#", "\t")):
                if found[1] not in functions:
                    continue
                source = next(one for one in program.sources for f in one.functions if f.name == found[1])
                line = tree.prototype(next(f for f in source.functions if f.name == found[1])) + ";"
            lines.append(line)
        text = "\n".join(lines)
        for pattern, new in self.profile("HEADER", ()):
            text = re.sub(pattern, new, text, flags=re.M | re.S)
        return self.asked_for(text)

    def asked_for(self, text):
        """The header without the names the C does not say"""
        said = self.tables + "".join(self.texts)
        while True:
            for match in re.finditer(r"^#define (\w+)(?:\([^)\n]*\))? [^\n]*\n", text, re.M):
                if match[1] != "GFORCE2_MAIN_SOUND_H" and not re.search(rf"\b{match[1]}\b", said + text[:match.start()] + text[match.end():]):
                    text = text[:match.start()] + text[match.end():]
                    break
            else:
                return text


def main():
    if len(sys.argv) < 4 or set(sys.argv[4:]) - {"--own-names"}:
        raise SystemExit("usage: sound.py DECOMPILED OUT WORK [--own-names]")
    import game_profile
    sys.setrecursionlimit(10000)
    stage = SoundStage(game_profile, sys.argv[1], sys.argv[3])
    stage.own()
    stage.shown()
    stage.write(sys.argv[2])


if __name__ == "__main__":
    main()
