"""Records of the game's state copied whole, and filled from the bytes the V70 keeps of them.

memory.STATE_RECORD_COPIES: in the functions it names, a loop that copies the values of a walk of the state's records
(a pointer the C keeps, SOURCE[0], SOURCE += 2) to a walk of a number (MACRO(DEST)[0], DEST += 8u), each value to its
own place in the destination, one after the other with no gap, as one memcpy of the records on each way into it: the
if and else right before it set the walks and the count (link_receive_records' loop of 8-byte moves, 0x20 a time: on
its own, memcpy(game->race_copies, game->races, sizeof game->races); in ISDN mode from game->isdn_races). The source
is one whole block of the state's (STATE_BLOCKS), the destination the start of one of the same structure as large or
larger. A loop's walks read after it, or a copy of something else, stops the decompile.

memory.STATE_RECORD_BYTES: in the functions it names (function -> (structure, bytes)), a loop that fills a record a
pointer the C keeps points at (struct race *race_records) from bytes one after the other (board_records[0] and
board_records++), each byte into the field that holds it in the V70's order (the lowest byte of a value first, as the
core writes them: race_records->finish_time = (race_records->finish_time & 0xFF00u) | ...), as a reader of the
record's first bytes (race_from_bytes(race_records, board_records)): projection.c's, made from the structure's
layout, so that each field is right whatever the host's order. A fill of other fields, or of other bytes, stops the
decompile."""
import re

from . import memory, pointers
from .loop_clears import SETUP, dead_after, undeclared

ELEMENT_BYTES = {"uint8_t": 1, "uint16_t": 2, "uint32_t": 4}

def stop(option, name, reason):
    raise SystemExit(f"{option}: {name}: {reason}")


def owners(layouts, kind, prefix="", base=0):
    """{offset: (C member, its first byte, its bytes, signed)} of each byte of a structure: its fields, the elements of
    its arrays, the structures inside it and its pads, as the C names them."""
    found = {}
    for start, bits in layouts.fields.get(kind, {}).items():
        count = layouts.array_count(kind, start)
        width = bits // 8
        for element in range(count or 1):
            member = prefix + layouts.names[kind][start] + (f"[{element}]" if count else "")
            first = base + start + element * width
            for offset in range(first, first + width):
                found[offset] = (member, first, width, layouts.signed.get(kind, {}).get(start, False))
    for start, (name, inner, count) in layouts.nested.get(kind, {}).items():
        for element in range(count):
            member = prefix + name + (f"[{element}]" if count > 1 else "") + "."
            found.update(owners(layouts, inner, member, base + start + element * pointers.STRUCTS[inner]))
    offset = base
    while offset < base + pointers.STRUCTS[kind]:
        if offset in found:
            offset += 1
            continue
        gap = offset
        while offset < base + pointers.STRUCTS[kind] and offset not in found:
            found[offset] = (f"{prefix}pad_{gap - base:02X}[{offset - gap}]", offset, 1, False)
            offset += 1
    return found


def reader_name(struct):
    return f"{struct}_from_bytes"


def readers(layouts):
    """ram.h's prototypes and projection.c's lines of the readers memory.STATE_RECORD_BYTES needs: STRUCT_from_bytes,
    the record's first bytes from the V70's bytes of it, a field at a time."""
    lengths = {}
    for name, (struct, length) in sorted(memory.STATE_RECORD_BYTES.items()):
        if struct not in pointers.STRUCTS:
            stop("STATE_RECORD_BYTES", name, f"no struct {struct}")
        if lengths.setdefault(struct, length) != length:
            stop("STATE_RECORD_BYTES", name, f"a reader of struct {struct} of 0x{length:X} bytes and one of "
                                             f"0x{lengths[struct]:X}")
    prototypes, lines = [], []
    for struct, length in sorted(lengths.items()):
        bytes_of = owners(layouts, struct)
        if length > pointers.STRUCTS[struct] or (length < pointers.STRUCTS[struct]
                                                 and bytes_of[length][1] != length):
            stop("STATE_RECORD_BYTES", struct, f"0x{length:X} bytes of a struct {struct}, which end inside a field")
        prototype = f"void {reader_name(struct)}(struct {struct} *record, const uint8_t *bytes)"
        prototypes.append(prototype + ";")
        lines += [f"/* a struct {struct}'s first 0x{length:X} bytes from the bytes the V70 keeps of them, one after the "
                  "other (a value's",
                  "   lowest byte first): each field whatever the host's order (memory.STATE_RECORD_BYTES) */",
                  prototype, "{"]
        for offset in range(length):
            member, first, width, _ = bytes_of[offset]
            if first != offset:
                continue
            # (the value in the field's own type by assignment, as the core's C has it: the bytes below the top one
            # in an int, which they fit, the top one of a word in unsigned arithmetic)
            low = " | ".join(f"bytes[0x{offset + part:X}]" + (f" << {part * 8}" if part else "")
                             for part in range(min(width, 3)))
            value = f"({low}) + bytes[0x{offset + 3:X}] * 0x1000000u" if width == 4 else low
            lines.append(f"\trecord->{member} = {value};")
        lines += ["}", ""]
    return prototypes, lines


def record_bytes(text, name, struct, length, layouts):
    """The function's loop that fills a record from bytes, as the record's reader (memory.STATE_RECORD_BYTES)."""
    option = "STATE_RECORD_BYTES"
    found = re.search(rf"^\w[^\n]*\bstruct {struct} \*(\w+)[,)]", text, re.M)
    pointer = found.group(1) if found else None
    reads = re.findall(r"\b(\w+)\[0\]", text)
    source = next((word for word in reads if re.search(rf"^\t\t{word}\+\+;$", text, re.M)), None)
    if pointer is None or source is None:
        stop(option, name, f"no parameter of struct {struct} filled from a walk of bytes")
    lines = text.split("\n")
    bytes_of = owners(layouts, struct)
    taken, offset, first = [], 0, None
    for number, line in enumerate(lines):
        stored = re.fullmatch(rf"\t\t{pointer}->(\S+) = (.+);", line)
        if stored is not None and stored.group(2).count(f"{source}[0]") == 1:
            if first is None:
                first = number
            if offset >= length or bytes_of[offset][0] != stored.group(1):
                stop(option, name, f"a byte of the walk at 0x{offset:X} into {stored.group(1)}, which does not "
                                   "hold it")
            taken.append(number)
            if offset == length - 1:
                break
        elif first is not None and line == f"\t\t{source}++;":
            offset += 1
            taken.append(number)
        elif first is not None:
            stop(option, name, f"a fill of {pointer} from {source} broken at 0x{offset:X}: {line.strip()}")
    if offset != length - 1 or lines[taken[-1] + 1] != f"\t\t{pointer}++;":
        stop(option, name, f"no fill of the first 0x{length:X} bytes of {pointer}, then the next record")
    # (the last byte's step comes after the record's: board_records += 0x70u in its place)
    step = next((number for number in range(taken[-1] + 2, len(lines)) if lines[number] == f"\t\t{source}++;"), None)
    lines[step] = f"\t\t{source} += 0x{length:X}u;"
    lines[taken[-1]] = f"\t\t{reader_name(struct)}({pointer}, {source});"
    for number in reversed(taken[:-1]):
        del lines[number]
    if re.search(rf"\b{source}\[", "\n".join(lines)):
        stop(option, name, f"{source} read outside the record's fill")
    return "\n".join(lines)


def macro_widths(ram_h):
    """{MACRO: bytes} of ram.h's views of the work RAM by number (#define RACE_RECORD_WORDS(address) ((uint32_t *)...)."""
    return {found.group(1): ELEMENT_BYTES[found.group(2)] for found in
            re.finditer(r"^#define (\w+)\(address\) \(\((uint8_t|uint16_t|uint32_t) \*\)ram\(address\)\)$", ram_h, re.M)}


def walk(name, body, source, dest, width, widths, counter):
    """(bytes per time round, [(destination offset, source offset, bytes)]) of a loop body's statements."""
    option = "STATE_RECORD_COPIES"
    state = {"dest": 0, "src": 0}
    temps, stores = {}, []

    def run(lines):
        position = 0
        while position < len(lines):
            line = lines[position].strip()
            repeat = re.fullmatch(r"for \(uint32_t repeat_* = 0; repeat_* < (\d+)u; repeat_*\+\+\)", line)
            if repeat is not None:
                end = position + 2
                while lines[end].strip() != "}":
                    end += 1
                for _ in range(int(repeat.group(1))):
                    run(lines[position + 2:end])
                position = end + 1
                continue
            if (found := re.fullmatch(rf"(\w+) = {dest};", line)) is not None:
                temps[found.group(1)] = ("dest", state["dest"])
            elif (found := re.fullmatch(rf"{dest} \+= (0x[0-9A-F]+|\d+)u;", line)) is not None:
                state["dest"] += int(found.group(1), 0)
            elif (found := re.fullmatch(rf"(\w+) = {source}\[(\d+)\];", line)) is not None:
                temps[found.group(1)] = ("src", state["src"] + int(found.group(2)) * width)
            elif (found := re.fullmatch(rf"(\w+)\((\w+)\)\[(\d+)\] = (?:{source}\[(\d+)\]|(\w+));", line)) is not None:
                macro, temp, index, read, held = found.groups()
                if widths.get(macro) != width or temps.get(temp, ("",))[0] != "dest" \
                        or (read is None and temps.get(held, ("",))[0] != "src"):
                    stop(option, name, f"a copy of other values than the walk's: {line}")
                at = temps[temp][1] + int(index) * width
                stores.append((at, state["src"] + int(read) * width if read is not None else temps[held][1], width))
            elif (found := re.fullmatch(rf"{source} \+= (\d+);", line)) is not None:
                state["src"] += int(found.group(1)) * width
            elif line != f"{counter}--;":
                stop(option, name, f"a copy loop with something else in it: {line}")
            position += 1

    run(body)
    covered = sorted(stores)
    if state["dest"] != state["src"] or any(at != read for at, read, _ in covered) \
            or [at for at, _, _ in covered] != list(range(0, state["dest"], width)):
        stop(option, name, "a copy loop that does not copy its source's values one after the other to the same "
                           "places")
    return state["dest"]


def block_of(name, expression, length, whole):
    """(member, its struct) of the state's block a walk starts at: the whole block ('whole'), or its start and as large
    or larger."""
    inner = re.fullmatch(r"pointer_to\((.+)\)", expression)
    expression = inner.group(1) if inner else expression
    inner = re.fullmatch(r"address_of\(&\w+->(\w+)\[0\]\)|&\w+->(\w+)\[0\]", expression)
    bases = {value: key for key, value in memory.NAMED_BASES.items()}
    address = bases.get(expression)
    if inner is not None:
        address = next((block[0] for block in memory.STATE_BLOCKS if block[1] == (inner.group(1) or inner.group(2))),
                       None)
    block = next((block for block in memory.STATE_BLOCKS if block[0] == address), None)
    if block is None or block[2] is None:
        stop("STATE_RECORD_COPIES", name, f"a copy from or to {expression}, which starts no block of records of the "
                                          "state's")
    size = pointers.STRUCTS[block[2]] * block[3]
    if size < length or (whole and size != length):
        stop("STATE_RECORD_COPIES", name, f"a copy of 0x{length:X} bytes from or to {block[1]}, of 0x{size:X}")
    return block[1], block[2]


def record_copies(text, name, ram_h):
    """The function's copy loop as a memcpy of records on each way into it (memory.STATE_RECORD_COPIES)."""
    option = "STATE_RECORD_COPIES"
    lines = text.split("\n")
    widths = macro_widths(ram_h)
    for do in [number for number, line in enumerate(lines) if line == "\tdo"]:
        end = next(number for number in range(do, len(lines)) if lines[number].startswith("\t} while ("))
        counter = re.fullmatch(r"\t\} while \((\w+) != 0u\);", lines[end])
        if lines[do - 1] != "\t}" or counter is None:
            continue
        counter = counter.group(1)
        sources = set(re.findall(r"\b(\w+)\[\d+\];", "\n".join(lines[do:end])))
        dests = set(re.findall(r"\b(\w+) \+= 8u;", "\n".join(lines[do:end])))
        if len(sources) != 1 or len(dests) != 1:
            continue
        source, dest = sources.pop(), dests.pop()
        declared = re.search(rf"^\t(uint8_t|uint16_t|uint32_t) \*{source} = NULL;$", text, re.M)
        if declared is None:
            continue
        length = walk(name, lines[do + 2:end], source, dest, ELEMENT_BYTES[declared.group(1)], widths, counter)
        # (the else before the loop and the if before it: the assignments each ends with)
        other = next(number for number in range(do - 2, 0, -1) if lines[number] == "\telse")
        ways = [(do - 2, other + 2), (other - 2, None)]
        rewritten = {}
        for last, _ in ways:
            values, number = {}, last
            while (found := re.fullmatch(r"\t\t(\w+) = (.+);", lines[number])) is not None:
                values[found.group(1)] = found.group(2)
                number -= 1
            if not {source, dest, counter} <= set(values):
                stop(option, name, "a copy loop whose walks a way into it does not set")
            count = re.fullmatch(r"(0x[0-9A-F]+|\d+)u", values[counter])
            if count is None:
                stop(option, name, f"a copy loop whose count is no constant: {values[counter]}")
            total = int(count.group(1), 0) * length
            from_member, from_struct = block_of(name, values[source], total, True)
            to_member, to_struct = block_of(name, values[dest], total, False)
            if from_struct != to_struct:
                stop(option, name, f"a copy of records of struct {from_struct} into ones of struct {to_struct}")
            state = memory.STATE
            rewritten[last] = (number + 1, f"\t\tmemcpy({state}->{to_member}, {state}->{from_member}, "
                                           f"sizeof {state}->{from_member});")
        temps = set(re.findall(r"\b(\w+) = (?:\w+\[\d+\]|" + dest + r");", "\n".join(lines[do:end])))
        used = {source, dest, counter} | temps
        if not dead_after(lines, end, used):
            stop(option, name, f"a copy loop whose walks ({', '.join(sorted(used))}) are read after it")
        del lines[do:end + 1]
        for last in sorted(rewritten, reverse=True):
            first, line = rewritten[last]
            kept = [kept for kept in lines[first:last + 1]
                    if SETUP.fullmatch(kept[1:]).group(1) not in {source, dest, counter}]
            lines[first:last + 1] = kept + [line]
        text = "\n".join(lines)
        body = text.split("\n\n", 1)[-1]
        return undeclared(text, {word for word in used if not re.search(rf"\b{word}\b", body)})
    stop(option, name, "no loop that copies records")
