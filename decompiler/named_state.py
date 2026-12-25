"""
Name:        named_state.py
Description: the work RAM's memory with places turned into named state: an array of records declared over a hole of
             the state's structure (memory.STATE_PIECE_ARRAYS), lists kept as an array of heads
             (memory.STATE_HEAD_ARRAYS), and the links between objects through one typed pair
             (memory.OBJECT_LINK_PAIR)
Version:     0.1.0
Created:     22-12-2026
Modified:    22-12-2026
Author:      Sebastian Toyos

A piece record is the first bytes of another structure of ram.h, its members of no family's own at their places
there; host_order.py declares it mirrored as it does that structure. The bytes of the state are the same.
"""
import re

from . import host_order


def stop(reason):
    raise SystemExit(f"named state: {reason}")


def declare(path, state, base, arrays):
    """Declares each (member, record, of, offset, size, count) in ram.h: struct record, and in the state's structure,
    where a pad was, 'struct record member[count]'."""
    text = path.read_text(encoding="ascii")
    for member, record, of, offset, size, count in arrays:
        header = host_order.Header(text)
        atoms = []
        header.atoms(*header.bodies[of], 0, (), atoms)
        own = [dict(atom, be=atom["at"]) for atom in atoms if not atom["scope"] and atom["at"] + atom["size"] <= size]
        lines = [line.replace("be_bytes", "bytes").replace("be_pad_", f"{record}_pad_")
                 for line in host_order.declaration(record, own, size)]
        found = re.search(rf"^struct {of}\s*\n\{{", text, re.M)
        end = text.index(";", host_order.closing(text, found.end() - 1)) + 1
        text = text[:end] + "\n" + "\n".join(lines) + text[end:]
        text = place(text, state, member, record, base + offset, size * count, count)
    path.write_text(text, encoding="ascii")


def declare_blocks(path, state, base, arrays):
    """Declares each (member, record, ((part, structure, count), ...), offset, stride, count) in ram.h: struct record,
    after the last of its structures, and in the state's structure, where a pad was, 'struct record member[count]'."""
    text = path.read_text(encoding="ascii")
    for member, record, parts, offset, stride, count in arrays:
        header = host_order.Header(text)
        size = sum(header.type_size(f"struct {struct}") * number for _part, struct, number in parts)
        if size != stride:
            stop(f"{member}: its parts are 0x{size:X} bytes, not 0x{stride:X}")
        lines = [f"struct {record}", "{"]
        lines += [f"\tstruct {struct} {part}" + (f"[0x{number:X}]" if number > 1 else "") + ";"
                  for part, struct, number in parts]
        lines += ["};", f'_Static_assert(sizeof(struct {record}) == 0x{size:X}, "struct {record}");']
        end = 0
        for _part, struct, _number in parts:
            found = re.search(rf"^struct {struct}\s*\n\{{", text, re.M)
            end = max(end, text.index(";", host_order.closing(text, found.end() - 1)) + 1)
        text = text[:end] + "\n" + "\n".join(lines) + text[end:]
        text = place(text, state, member, record, base + offset, stride * count, count)
    path.write_text(text, encoding="ascii")


def place(text, state, member, record, start, length_of, count):
    """'struct record member[count]' in the state's structure, where a pad was."""
    last = start + length_of
    opening = re.search(rf"^struct {state}\s*\n\{{", text, re.M)
    close = host_order.closing(text, opening.end() - 1)
    for pad in re.finditer(r"^\tuint8_t pad_([0-9A-F]+)\[0x([0-9A-F]+)\];\n", text[:close], re.M):
        first, length = int(pad[1], 16), int(pad[2], 16)
        if pad.start() > opening.start() and first <= start and last <= first + length:
            break
    else:
        stop(f"{member}: no pad of struct {state} holds it")
    new = ""
    if start > first:
        new += f"\tuint8_t pad_{first:06X}[0x{start - first:X}];\n"
    new += f"\tstruct {record} {member}[0x{count:X}];\n"
    if first + length > last:
        new += f"\tuint8_t pad_{last:06X}[0x{first + length - last:X}];\n"
    return text[:pad.start()] + new + text[pad.end():]


def rewrite(texts, heads, pair):
    """The functions' texts, changed in place: a push onto a list's head by its index, and the links' conversions
    through the pair. Returns {what: how many}."""
    counts = {"head": 0, "from_link": 0, "link_of": 0}
    for key, text in texts.items():
        for member, address in heads:
            def push(match):
                counts["head"] += 1
                tab, head, index = match.group(1), match.group(2), match.group(3)
                return (f"{tab}current_object->draw_next = {STATE}->{member}[{index}];\n"
                        f"{tab}{STATE}->{member}[{index}] = link_of_object(current_object);")

            pattern = (rf"^(\t+)(\w+) = pointer_to\({address} \+ (.+) \* 2u\);\n\t+current_object->draw_next = \2->draw_next;\n"
                       rf"\t+object_set_draw_next\(\2, current_object\);")
            text, found = re.subn(pattern, push, text, flags=re.M)
            if found:
                text = re.sub(r"^\tstruct object \*bucket_head = NULL;\n", "", text, flags=re.M)
        if pair:
            text = links(text, counts)
        texts[key] = text
    return counts


def links(text, counts):
    """pointer_to(LINKED(object's place, link)) of a struct object * is object_from_link(link), and the low half of
    a struct object *'s address is link_of_object(it)."""
    objects = {"current_object", "object_cursor", "first_object", "last_object"}
    for declared in re.finditer(r"\bstruct object \*(\w+)", text):
        objects.add(declared[1])
    for declared in re.finditer(r"^\tstruct object (\*[^;]*);", text, re.M):
        objects.update(re.findall(r"\*(\w+)", declared[1]))
    position = 0
    pattern = re.compile(r"(?:\b(\w+) = pointer_to|\bOBJECT)\(LINKED\((?:WORK_RAM|address_of\(\w+\)|block|first), ")
    while True:
        match = pattern.search(text, position)
        if match is None:
            break
        position = match.start() + 1
        if match[1] is not None and match[1] not in objects:
            continue
        opened = text.index("LINKED", match.start()) + len("LINKED")
        depth = 0
        for end in range(opened, len(text)):
            depth += (text[end] == "(") - (text[end] == ")")
            if not depth:
                break
        if text[end + 1] != ")":
            continue
        read = f"object_from_link({text[match.end():end]})"
        head = f"{match[1]} = " if match[1] is not None else ""
        text = text[:match.start()] + head + read + text[end + 2:]
        counts["from_link"] += 1

    def low(match):
        if match[1] not in objects:
            return match[0]
        counts["link_of"] += 1
        return f"link_of_object({match[1]})"

    return re.sub(r"\(uint16_t\)address_of\((\w+)\)", low, text)


STATE = "game"    # (the state's structure, memory.STATE)
