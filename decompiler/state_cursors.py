"""
Name:        state_cursors.py
Description: memory.STATE_CURSORS: the variables that walk an array of the state, as pointers to its elements, and
             pointer_to() of a member of the state as the member's address (memory.STATE_PLACES)
Version:     0.1.0
Created:     22-12-2026
Modified:    22-12-2026
Author:      Sebastian Toyos

memory.STATE_CURSORS is {name of the state: (the elements' type, the C of its first element's address)}. A uint32_t
local turns into a pointer when every assignment is NAME_ADDRESS (with a count of bytes added, whole elements) of a
name of one type and every other mention reads or writes one element of that width through it, or steps it by
whole elements. Any other mention leaves it a number. An array of halfwords the function only reaches a byte at a
time is walked as bytes; a clear of two halfwords at once by a zero writes the two.

memory.STATE_OBJECTS is {name: (struct type, the C of its address)}: a uint32_t local that only holds such addresses
and is only handed on by pointer_if_any() is a pointer to that struct.

memory.STATE_RECORDS is {name: (struct type, bytes, the C of its address)}: a pointer made from an index times the
record's size plus the address is the record of that index.

memory.STATE_COPIES is the names of the variables of the state that a string move copies to or from as a block: with
both sides in the state (their offsets those of the original) it is a copy of bytes from one to the other.
"""
import re

FUNCTION = re.compile(r"^[^\n]*\)\n\{\n.*?^\}", re.M | re.S)
WIDTHS = {"uint8_t": 1, "uint16_t": 2}
DECL = re.compile(r"^\tuint32_t ([^;(]*);\n", re.M)


def elements(bytes_text, size):
    """The C of the elements 'bytes_text' bytes are, or None."""
    if re.fullmatch(r"(0x[0-9A-Fa-f]+|\d+)u?", bytes_text):
        value = int(bytes_text.rstrip("u"), 0)
        return None if value % size else str(value // size)
    if size == 1:
        return bytes_text
    made = re.fullmatch(rf"(.+) \* {size}u", bytes_text)
    return made.group(1) if made else None


def turned(body, name, cursors):
    """'body' with 'name' a pointer, or None."""
    assigned = re.findall(rf"(?<![\w.>]){name} = (\w+)_ADDRESS(?: \+ ([^;]+))?;", body)
    types = {cursors[found][0] for found, _ in assigned if found in cursors}
    if not assigned or len(types) != 1 or any(found not in cursors for found, _ in assigned):
        return None
    kind = types.pop()
    code = re.sub(r"/\*.*?\*/", "", body, flags=re.S)
    if kind == "uint16_t":
        # (an array of halfwords that this function only reaches a byte at a time: as bytes)
        used = set(re.findall(rf"\bmem_(?:read|write)(\d+)\({name}\b", code))
        if used - {"32"} == {"8"}:
            kind = "uint8_t"
            cursors = {what: ("uint8_t", "(uint8_t *)" + base) if found == "uint16_t" else (found, base)
                       for what, (found, base) in cursors.items()}
    size, bits = WIDTHS[kind], WIDTHS[kind] * 8

    def put(found):
        base, added = cursors[found.group(1)][1], found.group(2)
        if added is None:
            return f"{name} = {base};"
        count = elements(added, size)
        return found.group(0) if count is None else f"{name} = {base} + {count};"

    body = re.sub(rf"(?<![\w.>]){name} = (\w+)_ADDRESS(?: \+ ([^;]+))?;", put, body)

    def element(offset):
        if offset is None:
            return f"*{name}"
        sign, value = offset.split(None, 1)
        count = elements(value, size)
        if count is None or sign == "-" and not count.isdigit():    # (an unsigned index does not go back)
            return None
        return f"{name}[{'-' if sign == '-' else ''}{count}]"

    def read(found):
        made = element(found.group(1))
        return found.group(0) if made is None else made

    body = re.sub(rf"\bmem_read{bits}\({name}( [-+] \w+(?: \* \d+u)?)?\)", read, body)

    # (four bytes cleared at once, by a value that is only ever 0)
    def clear(found):
        made = found.group(2)
        if set(re.findall(rf"(?<![\w.>]){made} = ([^;,]+)[;,]", code)) - {"0", "0u"}:
            return found.group(0)
        return f"{found.group(1)}memset({name}, 0, 4u);"

    body = re.sub(rf"^(\t+)mem_write32\({name}, (\w+)\);$", clear, body, flags=re.M)

    def write(found):
        made = element(found.group(2))
        return found.group(0) if made is None else f"{found.group(1)}{made} = {found.group(3)};"

    body = re.sub(rf"^(\t+)mem_write{bits}\({name}( [-+] \w+(?: \* \d+u)?)?, ([^\n]+)\);$", write, body, flags=re.M)

    def step(found):
        count = elements(found.group(2), size)
        if count is None:
            return found.group(0)
        return f"{name}{found.group(1)}{found.group(1)};" if count == "1" else f"{name} {found.group(1)}= {count};"

    body = re.sub(rf"(?<![\w.>]){name} ([-+])= (\w+);", step, body)
    # (a value alone is no array: nothing may step past it)
    if any(cursors[found][1].startswith("&") for found, _ in assigned) \
            and re.search(rf"(?<![\w.>]){name}(\+\+|--| [-+]=|\[)", body):
        return None
    # every mention left has to be one of the pointer's
    code = re.sub(r"/\*.*?\*/", lambda found: " " * len(found.group(0)), body, flags=re.S)
    for found in re.finditer(rf"(?<![\w.>]){name}\b", code):
        before, after = code[:found.start()], code[found.end():]
        line = before[before.rfind("\n") + 1:]
        if line.startswith("\tuint32_t ") and after.startswith(" = 0"):
            continue
        if before.endswith("memset("):
            continue
        if before.endswith("*") and not re.search(r"[\w)\]] \*$", before):
            continue
        if after.startswith("["):
            continue
        if re.match(r"\s*", line) and re.match(r"(\+\+|--);|( = (game->|\(uint(8|16)_t \*\)&?game|&game->))|( [-+]= )", after):
            continue
        return None
    for line in DECL.finditer(body):
        items = line.group(1).split(", ")
        if f"{name} = 0" in items:
            items.remove(f"{name} = 0")
            rest = f"\tuint32_t {', '.join(items)};\n" if items else ""
            return body[:line.start()] + rest + f"\t{kind} *{name} = NULL;\n" + body[line.end():]
    return None


def objects(body, known):
    """'body' with the locals that only hand on the address of a structure of the state as pointers to it."""
    for name in sorted(set(re.findall(r"(?<![\w.>])(\w+) = \w+_ADDRESS;", body))):
        code = re.sub(r"/\*.*?\*/", "", body, flags=re.S)
        assigned = re.findall(rf"(?<![\w.>]){name} = ([^;,]+)[;,]", code)
        found = [known.get(value[:-len("_ADDRESS")]) for value in assigned if value.endswith("_ADDRESS")]
        if not found or None in found or set(assigned) - {"0"} != {value for value in assigned if value.endswith("_ADDRESS")}:
            continue
        kinds = {kind for kind, _ in found}
        rest = re.sub(rf"pointer_if_any\({name}\)|(?<![\w.>]){name} = \w+;", "", code)
        rest = re.sub(rf"^\tuint32_t [^;(]*;\n", "", rest, flags=re.M)
        if len(kinds) != 1 or re.search(rf"(?<![\w.>]){name}\b", rest):
            continue
        for line in DECL.finditer(body):
            items = line.group(1).split(", ")
            if f"{name} = 0" not in items:
                continue
            items.remove(f"{name} = 0")
            left = f"\tuint32_t {', '.join(items)};\n" if items else ""
            body = body[:line.start()] + left + f"\t{kinds.pop()} *{name} = NULL;\n" + body[line.end():]
            body = re.sub(rf"(?<![\w.>]){name} = (\w+)_ADDRESS;",
                          lambda made: f"{name} = {known[made.group(1)][1]};", body)
            body = body.replace(f"pointer_if_any({name})", name)
            break
    return body


def records(body, known):
    """'body' with the pointers made from a record's index and the records' address as that record's."""
    for what, (kind, size, base) in known.items():
        bytes_text = f"0x{size:X}u" if size > 9 else f"{size}u"
        body = re.sub(rf"\bpointer_(?:to|if_any)\(((?:\(u?int(?:8|16)_t\))?[\w.>-]+) \* {bytes_text} \+ {what}_ADDRESS\)",
                      lambda found: f"({kind} *){base} + {found.group(1)}", body)
    return body


def copies(body, known):
    """'body' with the string moves between two variables of the state as copies of their bytes."""
    def one(found):
        dest, source, count = found.group(3), found.group(4), int(found.group(5).rstrip("u"), 0)
        if dest not in known or source not in known:
            return found.group(0)
        size = count * (2 if found.group(2) == "halfwords" else 1)
        if abs(known[dest] - known[source]) < size:
            return found.group(0)    # (they overlap: the order of the moves matters)
        at = "(uint8_t *)game + offsetof(struct game, {})"
        return f"{found.group(1)}memcpy({at.format(dest)}, {at.format(source)}, {size:#x}u);"

    return re.sub(r"^(\t+)move_(halfwords|bytes)(?:_backward)?\((\w+)_ADDRESS, (\w+)_ADDRESS, (\w+)\);$", one, body,
                  flags=re.M)


def direct(body, cursors):
    """'body' with a value of the state written or read by its address, at its own width, by its member."""
    for what, (kind, base) in cursors.items():
        if not base.startswith("&game->"):
            continue
        bits, member = WIDTHS[kind] * 8, base[1:]
        body = re.sub(rf"\bmem_read{bits}\({what}_ADDRESS\)", member, body)
        body = re.sub(rf"^(\t+)mem_write{bits}\({what}_ADDRESS, ([^\n]+)\);$", rf"\g<1>{member} = \2;", body,
                      flags=re.M)
    for what, (kind, base) in cursors.items():
        # (a byte of one of its arrays, by the array's address and the byte's place)
        if not base.startswith("&"):
            byte = base if kind == "uint8_t" else "(uint8_t *)" + base
            body = re.sub(rf"\bRAM8\({what}_ADDRESS \+ ([\w.>-]+(?: \* \d+u)?)\)",
                          lambda found: f"({byte})[{found.group(1)}]", body)
    return body


def written(body, writers):
    """'body' with a value whose write does something else (memory.STATE_WRITERS) set through its function."""
    for what, (function, member, _definition) in writers.items():
        def value(found):
            made = found.group(3)
            if found.group(2) == "8":    # (the low byte: the high one stays)
                made = f"({member} & 0xFF00u) | {made}"
            elif re.search(r" [-+*|&^] | << | >> ", made):
                made = f"(uint16_t)({made})"
            return f"{found.group(1)}{function}({made});"

        body = re.sub(rf"^(\t+)mem_write(8|16)\({what}_ADDRESS, ([^\n]+)\);$", value, body, flags=re.M)
    return body


def definitions(texts, files, writers):
    """Each writer's function at the head of the files of the game that call it; files: [[entry]]."""
    for part in files:
        made = [definition for function, _member, definition in writers.values()
                if any(re.search(rf"\b{function}\(", texts[entry]) for entry in part)]
        if made:
            texts[part[0]] = "".join(made) + texts[part[0]]


def rewrite(texts, cursors, places, moved=frozenset(), writers={}, structures={}, arrays={}, blocks={}):
    """texts changed in place; places: {name: the C of its address in the state}. Returns {count}."""
    counts = {"variables": 0, "places": 0}
    for entry, text in texts.items():
        def one(found):
            body = direct(written(found.group(0), writers), cursors)
            body = copies(records(objects(body, structures), arrays), blocks)
            names = sorted(set(re.findall(r"(?<![\w.>])(\w+) = (\w+)_ADDRESS\b", body)))
            for name in sorted({name for name, what in names if what in cursors}):
                made = turned(body, name, cursors)
                if made is not None:
                    body, counts["variables"] = made, counts["variables"] + 1

            def place(found):
                what, added = found.group(1), found.group(2)
                if what not in places or added is not None and what not in moved:
                    return found.group(0)
                counts["places"] += 1
                if added is None:
                    return f"(void *){places[what]}"
                return f"(void *)((uint8_t *){places[what]} + {added})"

            return re.sub(r"\bpointer_to\((\w+)_ADDRESS(?: \+ ([^;()]*(?:\([^()]*\))?[^;()]*))?\)", place, body)

        texts[entry] = FUNCTION.sub(one, text)
    return counts
