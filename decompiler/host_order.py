"""
Name:        host_order.py
Description: the state's structures as a big-endian host declares them (memory.STATE_HOST_ORDER)
Version:     0.1.0
Created:     22-12-2026
Modified:    22-12-2026
Author:      Sebastian Toyos

The structures of the state have names that share bytes at more than one width or place: a long and its halves, a
family's own values over another's. The C is written for the original's order, the low byte first. A big-endian host
keeps the meaning of every such name when the whole range they share (a window) is held back to front: each name at
the mirrored place (window start + window end - offset - width), its value in the host's order, so the window's bytes
are the original's read backwards, whichever name wrote them. The windows are the ranges of bytes joined by
overlapping names of different places, over every family's view, so no two of them cross.

This reads each named structure of ram.h as written, and puts before it, under the preprocessor's test of the byte
order, a declaration with every name at its place on a big-endian host; the little-endian one stays as it was. A
window that holds an array or a structure cannot be turned (its elements are walked up): it stays, and is reported.
It gives the table of the windows in the work RAM (s32_order_mirrored), for the runtime's accesses by address and its
comparison. What is laid over the state by another structure or by address is checked by state_overlays.py."""
import re
from collections import defaultdict

LAST = {}    # (what apply() found, for state_overlays.py)
BIG_ENDIAN_TEST = "#if defined(__BYTE_ORDER__) && __BYTE_ORDER__ == __ORDER_BIG_ENDIAN__"
SIZES = {"uint8_t": 1, "int8_t": 1, "char": 1, "uint16_t": 2, "int16_t": 2, "uint32_t": 4, "int32_t": 4}


def stop(reason):
    raise SystemExit(f"STATE_HOST_ORDER: {reason}")


def closing(text, at):
    depth = 0
    while True:
        if text[at] == "{":
            depth += 1
        elif text[at] == "}":
            depth -= 1
            if not depth:
                return at
        at += 1


def members(body):
    """[("leaf", type, name, dims)] and [("struct"|"union", members, name or "", dims)] of a structure's body."""
    found, at = [], 0
    opening = re.compile(r"\s*(struct|union)\s*\{")
    while True:
        match = opening.match(body, at)
        if match:
            start = match.end() - 1
            end = closing(body, start)
            semi = body.index(";", end)
            declarator = body[end + 1:semi].strip()
            found.append((match[1], members(body[start + 1:end]), declarator.split("[")[0],
                          re.findall(r"\[(\w+)\]", declarator)))
            at = semi + 1
            continue
        semi = body.find(";", at)
        if semi < 0:
            return found
        text = body[at:semi].strip()
        at = semi + 1
        if text:
            match = re.fullmatch(r"((?:const )?(?:(?:struct|union) )?\w+(?: ?\*)*) ?(\w+)((?:\[\w*\])*)", text)
            if not match:
                stop(f"a declaration this does not read: {text}")
            found.append(("leaf", match[1], match[2], re.findall(r"\[(\w*)\]", match[3])))


class Header:
    def __init__(self, text):
        self.text = re.sub(r"/\*.*?\*/|//[^\n]*", "", text, flags=re.S)
        self.bodies = {}
        for match in re.finditer(r"^(struct|union) (\w+)\s*\n\{", self.text, re.M):
            start = match.end() - 1
            self.bodies[match[2]] = (match[1], members(self.text[start + 1:closing(self.text, start)]))
        self.sizes = {}

    def number(self, text):
        return int(text, 0) if text else 0

    def type_size(self, name):
        if name in SIZES:
            return SIZES[name]
        if name.endswith("*"):
            stop(f"a pointer in the state: {name}")
        tag = name.split()[-1]
        if tag not in self.sizes:
            kind, found = self.bodies[tag]
            self.sizes[tag] = self.size(kind, found)
        return self.sizes[tag]

    def count(self, dims):
        count = 1
        for dim in dims:
            count *= self.number(dim)
        return count

    def member_size(self, member):
        if member[0] == "leaf":
            return self.type_size(member[1]) * self.count(member[3])
        return self.size(member[0], member[1]) * self.count(member[3])

    def size(self, kind, found):
        sizes = [self.member_size(member) for member in found]
        return max(sizes, default=0) if kind == "union" else sum(sizes)

    def atoms(self, kind, found, base, scope, out):
        """The named places of a structure: anonymous structures and unions taken apart, a named one a scope."""
        place = base
        for member in found:
            at = base if kind == "union" else place
            size = self.member_size(member)
            if member[0] == "leaf":
                if not member[2].startswith("pad_"):
                    plain = member[1] in SIZES
                    dims = "".join(f"[{dim}]" for dim in member[3])
                    out.append(dict(at=at, size=size, scope=scope, name=member[2], opaque=not plain or bool(member[3]),
                                    text=f"{member[1]} {member[2]}{dims};", type=member[1], dims=member[3]))
            elif member[3]:    # (an array of a structure of its own: as it is)
                if not member[2]:
                    stop("an array of structures with no name")
                out.append(dict(at=at, size=size, scope=scope, name=member[2], opaque=True, text=None, node=member,
                                type=None, dims=member[3]))
            else:
                self.atoms(member[0], member[1], at, scope + ((member[2],) if member[2] else ()), out)
            place += size


def windows(atoms):
    """([(start, end)] of the ranges to turn, [(start, end, names)] of the ones that cannot be)."""
    groups = []
    for atom in sorted(atoms, key=lambda atom: atom["at"]):
        if groups and atom["at"] < groups[-1][1]:
            groups[-1][1] = max(groups[-1][1], atom["at"] + atom["size"])
            groups[-1][2].append(atom)
        else:
            groups.append([atom["at"], atom["at"] + atom["size"], [atom]])
    turned, left = [], []
    for start, end, found in groups:
        if len({(atom["at"], atom["size"]) for atom in found}) == 1:
            continue
        if any(atom["opaque"] for atom in found):
            left.append((start, end, sorted({".".join(atom["scope"] + (atom["name"],)) for atom in found})))
        else:
            turned.append((start, end))
    return turned, left


def mirrored(at, size, turned):
    for start, end in turned:
        if start <= at < end:
            return start + end - at - size
    return at


def plain_text(member, pad):
    """A structure of its own, as it was."""
    if member[0] == "leaf":
        return [f"{pad}{member[1]} {member[2]}" + "".join(f"[{dim}]" for dim in member[3]) + ";"]
    lines = [f"{pad}{member[0]}", f"{pad}{{"]
    for inner in member[1]:
        lines += plain_text(inner, pad + "\t")
    return lines + [f"{pad}}}" + (f" {member[2]}" + "".join(f"[{dim}]" for dim in member[3]) if member[2] else "") + ";"]


def declaration(struct, atoms, size, align=1):
    """The structure with every atom at its "be" place, whatever their order: a union of each one after its pad."""
    pads = [0]

    def scope_lines(path, base, pad):
        inside = [atom for atom in atoms if atom["scope"][:len(path)] == path]
        items = [(atom["be"], atom) for atom in inside if atom["scope"] == path]
        for name in dict.fromkeys(atom["scope"][len(path)] for atom in inside if len(atom["scope"]) > len(path)):
            first = min(atom["be"] for atom in inside if atom["scope"][:len(path) + 1] == path + (name,))
            items.append((first - (first - base) % align, name))
        lines, seen = [], set()
        for at, item in sorted(items, key=lambda item: item[0]):
            skip = at - base
            inner = pad + "\t" if skip else pad
            if isinstance(item, str):
                body = [f"{inner}struct", f"{inner}{{", f"{inner}\tunion", f"{inner}\t{{"] + \
                    scope_lines(path + (item,), at, inner + "\t\t") + [f"{inner}\t}};", f"{inner}}} {item};"]
                key = item
            else:
                body = [inner + item["text"]] if item["text"] else plain_text(item["node"], inner)
                key = item["name"]
            if key in seen:
                continue    # (a name declared twice at one place: an alias of the structure's and of a family's)
            seen.add(key)
            if skip:
                body = [f"{pad}struct", f"{pad}{{", f"{pad}\tuint8_t be_pad_{pads[0]}[0x{skip:X}];"] + body + \
                    [f"{pad}}};"]
                pads[0] += 1
            lines += body
        return lines

    return [f"struct {struct}", "{", "\tunion", "\t{", f"\t\tuint8_t be_bytes[0x{size:X}];"] + \
        scope_lines((), 0, "\t\t") + ["\t};", "};"]


def apply(path, structs, state, work_ram, split=None, reports_dir=None, blocks=(), pieces=None):
    """Writes the big-endian declarations into ram.h and gives the C lines of the table of the turned ranges."""
    text = path.read_text(encoding="ascii")
    header = Header(text)
    atoms, sizes = {}, {}
    for struct in structs:
        kind, found = header.bodies[struct]
        atoms[struct] = []
        header.atoms(kind, found, 0, (), atoms[struct])
        # (a name state_split.py reads by halves or bytes stays where it is and makes no window)
        for atom in atoms[struct]:
            atom["split"] = atom["name"] in (split or {}).get(struct, ())
        sizes[struct] = header.size(kind, found)
    # the state's arrays of the other named structures, and its names inside one of their elements
    arrays = {}
    for atom in atoms[state]:
        element = atom["type"].split()[-1] if atom["type"] else None
        if element in structs and element != state:
            arrays[atom["name"]] = (atom, element, header.type_size(atom["type"]), header.count(atom["dims"]))
    aliases = []
    for atom in list(atoms[state]):
        if atom["name"] in arrays and arrays[atom["name"]][0] is atom:
            continue
        for array, element, width, _count in arrays.values():
            if array["at"] <= atom["at"] < array["at"] + array["size"]:
                number, at = divmod(atom["at"] - array["at"], width)
                if at + atom["size"] > width:
                    stop(f"{atom['name']} runs over two elements of {array['name']}")
                atoms[state].remove(atom)
                aliases.append((atom, element, array["at"] + number * width, at))
                break
    turned, report = {}, []
    for struct in sorted(structs, key=lambda struct: struct == state):
        extra = [dict(atom, at=at) for atom, element, _base, at in aliases if element == struct]
        own = [atom for atom in atoms[struct] if not atom["split"] and not (struct == state and atom["name"] in arrays)]
        turned[struct], left = windows(own + extra)
        for atom in atoms[struct]:
            atom["be"] = atom["at"] if atom["split"] else mirrored(atom["at"], atom["size"], turned[struct])
        report += [f"{struct} +{start:X}..{end:X} stays: {', '.join(names)}" for start, end, names in left]
        report += [f"{struct} +{start:X}..{end:X} turned" for start, end in turned[struct]]
    for atom, element, base, at in aliases:
        atoms[state].append(dict(atom, be=base + mirrored(at, atom["size"], turned[element])))
    for struct in structs:
        match = re.search(rf"^struct {struct}\s*\n\{{", text, re.M)
        end = text.index(";", closing(text, match.end() - 1)) + 1
        big = declaration(struct, atoms[struct], sizes[struct])
        text = text[:match.start()] + "\n".join([BIG_ENDIAN_TEST] + big + ["#else", text[match.start():end],
                                                                          "#endif"]) + text[end:]
    # a record that is the first bytes of a structure (named_state.py): each name where that structure has it
    for record, of in (pieces or {}).items():
        match = re.search(rf"^struct {record}\s*\n\{{", text, re.M)
        end = text.index(";", closing(text, match.end() - 1)) + 1
        size = header.type_size(f"struct {record}")
        own = [atom for atom in atoms[of] if not atom["scope"] and atom["at"] + atom["size"] <= size]
        big = [line.replace("be_pad_", f"{record}_be_pad_") for line in declaration(record, own, size)]
        text = text[:match.start()] + "\n".join([BIG_ENDIAN_TEST] + big + ["#else", text[match.start():end],
                                                                          "#endif"]) + text[end:]
    path.write_text(text, encoding="ascii")
    ranges = [(start, end - start) for start, end in turned[state]]
    # blocks of memory the state does not declare, used as the first bytes of a structure: turned as it is
    for struct, base, stride, count in blocks:
        for start, end in turned[struct]:
            if start < stride < end:
                stop(f"{struct}: the window +{start:X}..{end:X} runs past a block of 0x{stride:X} bytes")
        ranges += [(base + number * stride + start, end - start) for number in range(count)
                   for start, end in turned[struct] if end <= stride]
    for array, element, width, count in arrays.values():
        ranges += [(array["at"] + number * width + start, end - start)
                   for number in range(count) for start, end in turned[element]]
    ranges.sort()
    LAST.update(header=header, ranges=ranges, state=state)
    if reports_dir is not None:
        reports_dir.mkdir(parents=True, exist_ok=True)
        (reports_dir / "host_order.txt").write_text("\n".join(report) + "\n", encoding="ascii")
    print(f"host order: {len(ranges)} ranges turned, " + ", ".join(
        f"{struct} {len(turned[struct])}" for struct in sorted(structs)) +
        f"; {sum(' stays: ' in line for line in report)} stay")
    return ["", "/* the ranges of the work RAM a big-endian host holds back to front (memory.STATE_HOST_ORDER): {offset,",
            "   size} */", "const uint32_t s32_order_mirrored[][2] =", "{"] + \
        [f"\t{{ 0x{offset:X}u, {size}u }}," for offset, size in ranges] + \
        ["};", f"const uint32_t s32_order_mirrored_count = {len(ranges)}u;", ""]
