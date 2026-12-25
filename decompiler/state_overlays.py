"""
Name:        state_overlays.py
Description: what the C lays over the state by another structure or by address, checked against the big-endian
             declarations (memory.STATE_OVERLAYS)
Version:     0.1.0
Created:     22-12-2026
Modified:    22-12-2026
Author:      Sebastian Toyos

host_order.py turns the state's windows, and every name of the state agrees with the others. What reaches the same
bytes another way must find each one at the same place: a record of another structure laid over the state (its values
in the host's order where the little-endian host has them), an access by a V60 address, a structure's pointer made
from a constant. For a byte at k of the work RAM, a value of w bytes at a that is not turned holds it at
a + (a + w - 1 - k); the state holds it at start + end - 1 - k in a turned window, and as its own name's value says
outside one. Any difference stops the decompile.

The C's text is searched for every such place; each must be an entry of memory.STATE_OVERLAYS, by the address as the C
writes it: {expression: where}. where is a str (why it is nothing to compare: the program's data, another memory, object
memory used only as that), or a list of places:
    (offset, count, stride)              records, or the structure's values, at these offsets of the work RAM
    (offset, count, stride, width)       accesses of 'width' bytes by address
    ("object" | "player", offset)        in every object or player, 'offset' bytes into it
    ("link", offset, struct, member...)  a structure's pointer made from a constant so that only these members
                                         fall on the state (a list's head, a still sprite block): nothing else
                                         the C reads through the same variable is laid over it
"function()" with a list of links: the structure pointers that function hands out, over the state. With a str it lets that function's accesses by address into current_object or current_player differ.
An expression the C does not have, or one it has that is not listed, stops the decompile."""
import re
from collections import defaultdict

from . import host_order

ADDRESS = re.compile(r"\b\w+_ADDRESS\b|\b0x2[0-9A-F]{5}u\b|\bGAME_VARIABLES\b(?: \+ \w+(?:\[\w+\]|\([^()]*\)->\w+)?)?")
# the C's pointers that are not declared in the functions that use them
GLOBALS = {"current_object": "object", "current_player": "player", "object_cursor": "object", "last_object": "object"}
RECORD_MACRO = re.compile(r"#define (\w+)\(address\) \(\(struct (\w+) \*\)ram\(address\)\)")


def stop(reason):
    raise SystemExit(f"STATE_OVERLAYS: {reason}")


def argument(text, at):
    """What is between the parenthesis at 'at' and its pair, and where that ends."""
    depth = 0
    for end in range(at, len(text)):
        depth += {"(": 1, ")": -1}.get(text[end], 0)
        if not depth:
            return text[at + 1:end], end + 1
    stop("a parenthesis with no pair")


class State:
    """The state's values by the byte, from its structure's names."""

    def __init__(self, header, used, state):
        self.header, self.used = header, used    # (a name the C never says is no way to reach its bytes)
        self.at = defaultdict(set)    # byte -> {(offset, width)} of the values that hold it
        self.walk(*header.bodies[state], 0)

    def walk(self, kind, found, base):
        place = base
        for member in found:
            at = base if kind == "union" else place
            size = self.header.member_size(member)
            padding = member[0] == "leaf" and member[2].startswith(("pad_", "be_"))
            if not padding and (member[0] != "leaf" or member[1].startswith(("struct ", "union "))
                                or member[2] in self.used):
                count = self.header.count(member[3])
                for index in range(count):
                    start = at + index * (size // max(count, 1))
                    if member[0] != "leaf":
                        self.walk(member[0], member[1], start)
                    elif member[1].startswith(("struct ", "union ")):
                        self.walk(*self.header.bodies[member[1].split()[-1]], start)
                    else:
                        width = size // max(count, 1)
                        for byte in range(start, start + width):
                            self.at[byte].add((start, width))
            place += size


def records(header, tag):
    """{path: (offset, width)} of a structure's values."""
    atoms, found = [], {}
    header.atoms(*header.bodies[tag], 0, (), atoms)
    for atom in atoms:
        width = atom["size"]
        if atom["type"] and atom["dims"]:
            width = header.type_size(atom["type"])
        if atom["type"] and atom["type"].split()[-1] not in host_order.SIZES:
            continue
        for index in range(atom["size"] // width):
            found.setdefault(".".join(atom["scope"] + (atom["name"],)), []).append((atom["at"] + index * width, width))
    return found


def record_unions(header, macros, unions):
    """A structure laid over the work or backup RAM is declared as on the little-endian host: a wide name over
    narrower ones reads other bytes there. Each such structure must be listed with what the C does about it."""
    found = set()
    for tag in macros.values():
        if tag in ("object", "player"):
            continue
        atoms = []
        header.atoms(*header.bodies[tag], 0, (), atoms)
        atoms = [atom for atom in atoms if not atom["name"].startswith("pad_") and not atom["dims"]]
        if any(wide["size"] > narrow["size"] and wide["at"] < narrow["at"] + narrow["size"]
               and narrow["at"] < wide["at"] + wide["size"] for wide in atoms for narrow in atoms):
            found.add(tag)
    if found != set(unions):
        stop(f"STATE_RECORD_UNIONS: not listed {sorted(found - set(unions))}, not so {sorted(set(unions) - found)}")


def check(texts, ram_header, overlays, split, reports_dir=None, unions=(), accessors="", gone=frozenset()):
    header, ranges, state = host_order.LAST["header"], host_order.LAST["ranges"], host_order.LAST["state"]
    for struct, members in split.items():
        for name in members:
            if struct not in header.bodies:
                stop(f"{struct}: no such structure")
    # (and the names the header's accessors reach for the C: field_accessors.py, object_links.py)
    values = State(header, {name for text in [*texts.values(), accessors]
                            for name in re.findall(r"(?:->|\.)(\w+)", text)}, state)
    turned = {}
    for offset, size in ranges:
        for byte in range(offset, offset + size):
            turned[byte] = (offset, offset + size)
    # (the split names are read by their parts: they are no values of their own)
    for struct, members in split.items():
        atoms = []
        header.atoms(*header.bodies[struct], 0, (), atoms)
        bases = [0]
        if struct != state:
            top = []
            header.atoms(*header.bodies[state], 0, (), top)
            bases = [atom["at"] + index * header.type_size(atom["type"]) for atom in top
                     if atom["type"] == f"struct {struct}" for index in range(header.count(atom["dims"]))]
        for atom in atoms:
            if atom["name"] in members:
                for base in bases:
                    for byte in range(base + atom["at"], base + atom["at"] + atom["size"]):
                        values.at[byte].discard((base + atom["at"], atom["size"]))

    def differs(start, width):
        for byte in range(start, start + width):
            mine = start + (start + width - 1 - byte)
            if byte in turned:
                first, end = turned[byte]
                if first + end - 1 - byte != mine:
                    return f"+{byte:X} turned ({first:X}..{end:X})"
                continue
            for at, size in values.at.get(byte, ()):
                if at + (at + size - 1 - byte) != mine:
                    return f"+{byte:X} is in a value of {size} at {at:X}"
        return None

    macros = dict(RECORD_MACRO.findall(ram_header))
    record_types = {tag for tag in macros.values() if tag not in ("object", "player")}
    record_unions(header, macros, unions)
    bases = {}
    for struct in ("object", "player"):
        top = []
        header.atoms(*header.bodies[state], 0, (), top)
        bases[struct] = [atom["at"] + index * header.type_size(atom["type"]) for atom in top
                         if atom["type"] == f"struct {struct}" for index in range(header.count(atom["dims"]))]
    uses = defaultdict(set)    # expression -> {(structure or None, member path or None, function)}
    computed = []
    for entry, text in sorted(texts.items()):
        code = re.sub(r"/\*.*?\*/|//[^\n]*", " ", text, flags=re.S)
        name = re.search(r"(\w+)\([^;{]*\)\s*\{", code)
        name = name[1] if name else str(entry)
        types = dict(GLOBALS, **{variable: tag for tag, variable in re.findall(r"\bstruct (\w+) \*(\w+)\b", code)})
        taken = []
        for macro, tag in macros.items():
            for match in re.finditer(rf"\b{macro}\(", code):
                expression, end = argument(code, match.end() - 1)
                taken.append((match.start(), end))
                member = re.match(r"->([\w.]+)", code[end:])
                if tag in record_types or ADDRESS.search(expression):
                    uses[expression].add((tag, member[1] if member else None, name))
        for match in re.finditer(r"\b(\w+) = (?:\(struct \w+ \*\))?pointer_to\(", code):
            tag = types.get(match[1])
            if tag is None:
                continue
            expression, end = argument(code, match.end() - 1)
            if tag in record_types or (tag in ("object", "player") and (ADDRESS.search(expression)
                                                        or expression.startswith("address_of(current_player) +"))):
                taken.append((match.start(), end))
                members = set(re.findall(rf"\b{match[1]}->([\w.]+)", code))
                uses[expression] |= {(tag, member, name) for member in members or {None}}
        for match in ADDRESS.finditer(code):
            if any(start <= match.start() < end for start, end in taken):
                continue
            number = match[0]
            if number.startswith("GAME_VARIABLES"):
                uses[number].add((None, None, name))
                continue
            if not number.startswith("0x"):
                value = re.search(rf"#define {number}\s+0x(\w+?)u\b", ram_header)
                if not value or not 0x200000 <= int(value[1], 16) < 0x210000:
                    continue
            elif not 0x200000 <= int(number[:-1], 16) < 0x210000:
                continue
            uses[number].add((None, None, name))
        for match in re.finditer(r"\b(RAM|mem_read|mem_write)(8|16|32)S?\(address_of\(current_(object|player)\)"
                                 r"(?: ([-+]) (0x[0-9A-F]+|\d+)u?)?[,)]", code):
            struct, width = match[3], int(match[2]) // 8
            offset = int(match[5] or "0", 0) * (-1 if match[4] == "-" else 1)
            for base in bases[struct]:
                why = differs(base + offset, width)
                if why and f"{name}()" in overlays:    # (a function left as it is: the entry says why)
                    uses[f"{name}()"].add((None, None, name))
                    break
                if why:
                    computed.append(f"{name}: current_{struct} + {offset:#x}, {width} bytes: {why}")
                    break
    for expression, where in overlays.items():    # (a structure's pointer a function hands out)
        if expression.endswith("()") and not isinstance(where, str):
            if any(re.search(rf"\b{expression[:-2]}\(", text) for text in texts.values()):
                uses[expression].add((None, None, expression[:-2]))
    missing = sorted(set(uses) - set(overlays))
    if missing:
        stop("not listed:\n" + "\n".join(f"  {expression!r}: {sorted({(tag, function) for tag, _, function in uses[expression]}, key=str)[:4]}"
                                         for expression in missing))
    # (those of a name the C now reaches by its member, state_cursors.py: listed for the layout's windows)
    stale = sorted(expression for expression in set(overlays) - set(uses)
                   if expression not in gone
                   and not any(found in gone for found in re.findall(r"(\w+)_ADDRESS\b", expression)))
    if stale:
        stop(f"listed but not in the C: {stale}")
    wrong, compared = list(computed), 0
    for expression, where in sorted(overlays.items()):
        if isinstance(where, str):
            continue
        for place in where:
            if place[0] == "link":
                base, tag = place[1:3]
                top = []
                header.atoms(*header.bodies[state], 0, (), top)
                first = next(atom["at"] for atom in top if atom["type"] == f"struct {tag}")
                size = header.type_size(f"struct {tag}")
                inside = [(start - first, start + length - first) for start, length in ranges
                          if first <= start and start + length <= first + size]
                fields = records(header, tag)
                for member in place[3:]:
                    if member in split.get(tag, {}):    # (read by its parts)
                        continue
                    for at, width in fields[member]:
                        compared += 1
                        turn = next(((start, end) for start, end in inside if start <= at < end), None)
                        for byte in range(at, at + width):
                            mine = base + (turn[0] + turn[1] - 1 - byte if turn else at + (at + width - 1 - byte))
                            found = base + byte
                            theirs = (sum(turned[found]) - 1 - found if found in turned else
                                      next((a + (a + w - 1 - found) for a, w in values.at.get(found, ())), mine))
                            if mine != theirs:
                                wrong.append(f"{expression} {tag}.{member} at {base + at:X}, {width} bytes: "
                                             f"+{found:X} is not at its place")
                                break
                continue
            if isinstance(place[0], str):
                into = place[1]
                if isinstance(into, str):    # (a member of the structure, by its name)
                    into = records(header, place[0])[into][0][0]
                offsets = [base + into for base in bases[place[0]]]
                width = None
            else:
                offset, count, stride = place[:3]
                offsets = [offset + index * stride for index in range(count)]
                width = place[3] if len(place) > 3 else None
            for tag, member, function in sorted(uses[expression], key=str):
                if tag == "object" and any(other[0] == "link" for other in where):    # (by the link's members)
                    continue
                if width:
                    found = [(0, width)]
                else:
                    if tag is None:
                        # (beside a use as a structure's pointer, the address kept or compared)
                        if isinstance(place[0], str) or any(other for other, _, _ in uses[expression]):
                            continue
                        stop(f"{expression!r}: used as an address: a place with a width")
                    fields = records(header, tag)
                    if member is None:
                        found = [value for places in fields.values() for value in places]
                    else:
                        parts = member.split(".")
                        found = fields.get(member)
                        while found is None and len(parts) > 1:
                            parts.pop()
                            found = fields.get(".".join(parts))
                        if found is None:    # (a scope: all it holds)
                            found = [value for path, places in fields.items() if path.startswith(member + ".")
                                     for value in places]
                        if not found or (struct_split := split.get(tag, {})) and member in struct_split:
                            continue
                for start in offsets:
                    for at, size in found:
                        compared += 1
                        why = differs(start + at, size)
                        if why:
                            wrong.append(f"{function}: {expression} {tag or ''}.{member or ''} at {start + at:X}, "
                                         f"{size} bytes: {why}")
    wrong = sorted(set(wrong))
    if reports_dir is not None:
        (reports_dir / "state_overlays.txt").write_text("\n".join(
            [f"{expression}: {where}; " + ", ".join(sorted({f'{tag or chr(45)} {function}' for tag, _, function
                                                            in uses[expression]})) for expression, where
             in sorted(overlays.items())] + ["", f"{compared} places compared, {len(wrong)} differ"] + wrong) + "\n",
            encoding="ascii")
    print(f"overlays:   {len(overlays)} expressions, {compared} places compared, {len(wrong)} differ")
    if wrong:
        stop(f"{len(wrong)} places differ:\n" + "\n".join(wrong[:60]))
