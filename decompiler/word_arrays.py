"""
Name:        word_arrays.py
Description: arrays of an object family's 32-bit values, each an entry of a kind of native record of one 32-bit value
             (a 24-bit link with a byte on top), kept as those records in its host part (memory.WORD_RECORD_ARRAYS)
Version:     0.1.0
Created:     16-12-2026
Modified:    16-12-2026
Author:      Sebastian Toyos

OutRunners' lists of tile pages (struct tile_page_entry: the packed data's link and the page on top, the loader's
native records where they are the program's) are put together by two objects in themselves too, race_background's
page_list (by race_background_update) and ranking_background's (by ranking_background_load), and handed to the same
functions the program's lists are handed to (unpack_tile_pages, queue_tile_pages). The state keeps the original's
words, the comparison's; the C keeps each array as records of the kind in the family's host part, a pointer that
walks it from the first the C's list (struct tile_page_entry *tile_page_place = &host_of(current_object)->...[0]),
and the projection writes the original's words from the records and takes them back.

An entry "object.FAMILY.member": (kind, elements, bytes):
- kind: the record kind (of ROM_LINK_RECORDS, one 32-bit value: a 'word' member and a 'top' member at 0);
- elements: the elements kind of the state's (symbols.txt "elements ... ram") the pointers that walk the array are
  typed by in symbols.txt (OutRunners' object_tile_pages);
- bytes: the functions whose stores put a number's bytes the other way round on top of a record's value
  (byte_swap32(number) | entry), where the number is below 0x100 (its low byte goes on top, nothing into the link),
  as the profile shows from the code: a frozenset of names, each with its reason in the profile.
A store of the functions' through such a pointer (its field the elements kind) is written as the record's two members:
  - a record's value or-ed with a number's top byte (entry | (number & 0xFF000000))
        -> place->link = entry->link; place->top = entry->top | (uint8_t)(number >> 24);
  - a number's bytes the other way round or-ed with a record's value (byte_swap32(number) | entry), in a function of
    'bytes'   -> place->link = entry->link; place->top = (uint8_t)number | entry->top;
  - the closing value 0xFFFFFFFF -> place->link = NULL; place->top = 0xFFu;
(emit's statement: store). Then the functions' C (rewrite): the walk's start, &current_object->FAMILY.member[0], is the
host part's; the pointers of the elements kind are pointers to the record kind (their declarations); each other use of
such a pointer is one of: the start, a copy into another of them, ++, those two members' stores, an argument of a
call. Anything else stops the decompile, as a store of another value, a function of 'bytes' with no such store, an
array no function reaches, an entry of no such array.
The projection: the record's value is the link's address with the byte on top; 0xFFFFFFFF for no link and FF on top
(the closing entry); for no link and 0 on top (an entry the code has not written), what the bytes hold. Back: the
link for an address of the program's data in the low 24 bits and its byte on top; for 0xFFFFFFFF none and FF; for
anything else none and 0 (so that the bytes come back as they were)."""
import re

from v60 import ir

from . import memory, pointers

TOP = 0xFF000000


def stop(reason):
    raise SystemExit(f"WORD_RECORD_ARRAYS: {reason}")


def arrays(emitter):
    """{(family, member): (count, offset, kind, elements, link member, top member, bytes)} of the emitter's."""
    return getattr(emitter, "word_arrays", {})


def setup(emitter, rom_families):
    """Checks memory.WORD_RECORD_ARRAYS against the layouts and the native records, and keeps them in the emitter."""
    emitter.word_arrays = {}
    for entry, (kind, elements, functions) in sorted(memory.WORD_RECORD_ARRAYS.items()):
        parts = entry.split(".")
        if len(parts) != 3 or parts[0] != "object":
            stop(f"{entry} is no object.family.member")
        _, family, member = parts
        scoped = emitter.layouts.scoped.get(pointers.OBJECT, {}).get(family, {})
        offset = next((off for off, (name, _bits, _signed) in scoped.items() if name == member), None)
        count = emitter.layouts.scoped_array_count(pointers.OBJECT, family, offset) if offset is not None else None
        if offset is None or offset % 4 or not count or scoped[offset][1] != 32:
            stop(f"{entry} is no array of 32-bit values of the family's")
        members = pointers.LINK_RECORDS.get(kind, ())
        link = next((m[0] for m in members if m[2] == "word" and m[1] == 0), None)
        top = next((m[0] for m in members if m[2] == "top" and m[1] == 0), None)
        if link is None or top is None or pointers.STRUCTS.get(kind) != 4:
            stop(f"{entry}: {kind} is no native record of one 32-bit value, a link with a byte on top")
        if elements not in pointers.ELEMENTS or kind in pointers.ELEMENTS:
            stop(f"{entry}: {elements} is no elements kind")
        if family not in rom_families:
            stop(f"{entry}: {family} has no host part (no field of ROM_FIELDS or RAM_FIELDS)")
        if any(other[3] == elements and other[2] != kind for other in emitter.word_arrays.values()):
            stop(f"{entry}: {elements} walks arrays of two kinds")
        emitter.word_arrays[(family, member)] = (count, offset, kind, elements, link, top, frozenset(functions))


def by_elements(emitter):
    """{elements kind: (kind, link member, top member, bytes)}: the bytes functions of all the arrays of the elements
    kind (one record kind for each: setup's)."""
    found = {}
    for entry in arrays(emitter).values():
        before = found.get(entry[3])
        if before is not None and before[0] != entry[2]:
            stop(f"{entry[3]} holds entries of {before[0]} and of {entry[2]}")
        functions = tuple(before[3]) + tuple(entry[6]) if before is not None else tuple(entry[6])
        found[entry[3]] = (entry[2], entry[4], entry[5], functions)
    return found


STORED = {}    # {function name: how many stores it wrote as records}
BYTES_STORED = set()    # (the functions of 'bytes' that wrote a number's bytes the other way round on top)


def store(writer, statement):
    """The C of a store through a pointer of an elements kind of the option, as the record's two members (the
    module's notes); None for any other store."""
    field = writer.fields.get(id(statement))
    found = by_elements(writer.emitter).get(field[0]) if field is not None else None
    if found is None:
        return None
    kind, link, top, functions = found
    name = writer.function.name
    if statement.bits != 32 or field[1] != 0 or not isinstance(statement.address, ir.Reg):
        stop(f"{name}: a store into a list of {kind} that is no whole entry through its pointer")
    place = writer.vars.use_name(statement.address)
    value = statement.value
    if value == ir.Const(0xFFFFFFFF, 32):
        STORED[name] = STORED.get(name, 0) + 1
        return [f"{place}->{link} = NULL;", f"{place}->{top} = 0xFFu;"]
    if isinstance(value, ir.Op) and value.name == "or" and len(value.args) == 2:
        for index, (entry, number) in enumerate((value.args, value.args[::-1])):
            record = writer.word_record(entry)
            if record is None or record[1] != kind:
                continue
            source = record[0][1:] + "." if record[0].startswith("&") else record[0] + "->"
            if isinstance(number, ir.Op) and number.name == "and" and number.args[1] == ir.Const(TOP, 32):
                byte = writer.stored(ir.op("shr", (number.args[0], ir.Const(24, 8)), 32), 8)
            elif isinstance(number, ir.Op) and number.name == "helper:byte_swap" and name in functions:
                byte = writer.stored(number.args[0], 8)    # (its low byte: the store cuts it, as any byte store)
                BYTES_STORED.add(name)
            else:
                break
            parts = (f"{source}{top}", byte) if index == 0 else (byte, f"{source}{top}")
            STORED[name] = STORED.get(name, 0) + 1
            return [f"{place}->{link} = {source}{link};", f"{place}->{top} = {parts[0]} | {parts[1]};"]
    stop(f"{name}: {place} gets a value that is no entry of {kind} with a page on top")


def host_fields(emitter, family, family_fields):
    """The family's fields in its host part, with its arrays of records."""
    return sorted(family_fields + [(member, entry[1], None) for (owner, member), entry in arrays(emitter).items()
                                   if owner == family], key=lambda field: field[1])


def host_slots(emitter, family, member):
    """The slots of the host part an array takes (a record is a pointer and a byte: two), or 0 for no array."""
    entry = arrays(emitter).get((family, member))
    return 2 * entry[0] if entry is not None else 0


def host_line(emitter, family, member, indent):
    entry = arrays(emitter)[(family, member)]
    return f"{indent}struct {entry[2]} {member}[0x{entry[0]:X}];"


def helpers(emitter):
    """projection.c's helpers for the arrays' values."""
    if not arrays(emitter):
        return []
    return [
        "/* an entry of an object's list of native records of one 32-bit value (memory.WORD_RECORD_ARRAYS): the original's",
        "   value, the link's address with the byte on top; 0xFFFFFFFF for no link and FF on top (a closing entry); for",
        "   no link and 0, what the bytes hold (an entry the code has not written) */",
        "static uint32_t word_record_value(const void *link, uint32_t top, uint32_t held)",
        "{",
        "\tif (link != NULL)",
        "\t\treturn address_of(link) | top << 24;",
        "\treturn top == 0xFFu ? 0xFFFFFFFFu : held;",
        "}",
        "",
        "/* and back: the link for an address of the program's data in the low 24 bits; none for 0xFFFFFFFF and any other",
        "   value */",
        "static const void *word_record_link(uint32_t value)",
        "{",
        "\treturn value == 0xFFFFFFFFu || (value & 0xFFFFFFu) == 0u ? NULL : rom_pointer_if_any(value & 0xFFFFFFu);",
        "}",
        "",
        "/* its byte on top: the value's, for a link or 0xFFFFFFFF; 0 for anything else (what the bytes hold comes back) */",
        "static uint8_t word_record_top(uint32_t value)",
        "{",
        "\treturn value == 0xFFFFFFFFu || word_record_link(value) != NULL ? value >> 24 : 0u;",
        "}",
        "",
    ]


def projected(emitter, family):
    """object_project's lines for the family's arrays."""
    lines = []
    for (owner, member), (count, _offset, _kind, _elements, link, top, _bytes) in sorted(arrays(emitter).items()):
        if owner == family:
            place = f"{family}.{member}[index]"
            lines += [f"\t\tfor (size_t index = 0; index < 0x{count:X}; index++)",
                      f"\t\t\tobject->{place} = word_record_value(host->{place}.{link}, host->{place}.{top}, "
                      f"object->{place});"]
    return lines


def unprojected(emitter, family):
    """object_unproject's lines for the family's arrays."""
    lines = []
    for (owner, member), (count, _offset, _kind, _elements, link, top, _bytes) in sorted(arrays(emitter).items()):
        if owner == family:
            place = f"{family}.{member}[index]"
            lines += [f"\t\tfor (size_t index = 0; index < 0x{count:X}; index++)", "\t\t{",
                      f"\t\t\thost->{place}.{link} = word_record_link(object->{place});",
                      f"\t\t\thost->{place}.{top} = word_record_top(object->{place});", "\t\t}"]
    return lines


def synced(emitter, family):
    """object_sync_field's lines for the family's arrays: the entry of the place, from its bytes."""
    lines = []
    for (owner, member), (count, _offset, _kind, _elements, link, top, _bytes) in sorted(arrays(emitter).items()):
        if owner == family:
            first = f"offsetof(struct object, {family}.{member}) / 4u"
            place = f"{family}.{member}[slot - {first}]"
            lines += [f"\t\tif (slot - {first} < 0x{count:X}u)", "\t\t{",
                      f"\t\t\thost->{place}.{link} = word_record_link(object->{place});",
                      f"\t\t\thost->{place}.{top} = word_record_top(object->{place});", "\t\t}"]
    return lines


def rewrite(text, name, emitter):
    """The function's C with the arrays reached through the host part and their pointers typed as the records' (the
    module's notes); any other reach stops the decompile."""
    found = arrays(emitter)
    if not found:
        return text
    lines = text.split("\n")
    walkers = {}
    for (family, member), entry in sorted(found.items()):
        start = re.compile(rf"^(\t+)(\w+) = &(\w+)->{re.escape(family)}\.{re.escape(member)}\[0\];$")
        for index, line in enumerate(lines):
            match = start.match(line)
            if match:
                lines[index] = f"{match.group(1)}{match.group(2)} = &host_of({match.group(3)})->{family}.{member}[0];"
                walkers[match.group(2)] = entry
        reach = re.compile(rf"(?<!host_of\(current_object\)->){re.escape(family)}\.{re.escape(member)}\b")
        for line in lines:
            if reach.search(line) and "host_of(" not in line:
                stop(f"{name} reaches {family}.{member} by its bytes: {line.strip()}")
    if not walkers:
        return text
    # (the pointers copied from a walker are walkers too: tile_page_place = tile_page_list)
    copied = True
    while copied:
        copied = False
        for line in lines:
            match = re.match(r"^\t+(\w+) = (\w+);$", line)
            if match and match.group(2) in walkers and match.group(1) not in walkers:
                walkers[match.group(1)] = walkers[match.group(2)]
                copied = True
    names = "|".join(sorted(map(re.escape, walkers)))
    allowed = [re.compile(rf"^\t+({names}) = &host_of\(\w+\)->\w+\.\w+\[0\];$"),
               re.compile(rf"^\t+({names}) = ({names});$"),
               re.compile(rf"^\t+({names})\+\+;$"),
               re.compile(rf"^\t+({names})->\w+ = [^;]+;$"),
               re.compile(rf"^\t+\w+\(({names})\);$")]
    use = re.compile(rf"\b({names})\b")
    out = []
    for line in lines:
        declared = re.match(r"^\t((?:const )?uint32_t) (\*\w+ = NULL(?:, \*\w+ = NULL)*);$", line)
        if declared and any(re.fullmatch(rf"\*{re.escape(w)} = NULL", item) for w in walkers
                            for item in declared.group(2).split(", ")):
            items = declared.group(2).split(", ")
            kept = [item for item in items if item[1:-len(" = NULL")] not in walkers]
            moved = [item for item in items if item[1:-len(" = NULL")] in walkers]
            if kept:
                out.append(f"\t{declared.group(1)} {', '.join(kept)};")
            kinds = sorted({walkers[item[1:-len(' = NULL')]][2] for item in moved})
            for kind in kinds:
                out.append(f"\tstruct {kind} " + ", ".join(item for item in moved
                                                            if walkers[item[1:-len(' = NULL')]][2] == kind) + ";")
            continue
        if use.search(line) and not any(pattern.match(line) for pattern in allowed):
            stop(f"{name}: {use.search(line).group(1)} walks a list of records and is read or written otherwise: "
                 f"{line.strip()}")
        out.append(line)
    REWRITTEN.add(name)
    return "\n".join(out)


REWRITTEN = set()


def check_used(emitter):
    """Each function of an entry's 'bytes' stored such a value, and some function walks each array."""
    for (family, member), entry in sorted(arrays(emitter).items()):
        for function in sorted(entry[6]):
            if function not in BYTES_STORED:
                stop(f"object.{family}.{member}: {function} stores no number's bytes on top of an entry")
    if arrays(emitter) and not REWRITTEN:
        stop("no function walks the arrays")


def kin_pairs():
    """(kind, elements) of the option's entries: ROM_KIN may give the elements kind as the kind's kin (a pointer of it
    handed where the kind's records are taken: the list the object put together)."""
    return {(kind, elements) for kind, elements, _functions in memory.WORD_RECORD_ARRAYS.values()}
