"""
Name:        host_records.py
Description: an object family's bytes that hold a list record of a kind the loader makes native records of, kept as
             that record in the family's host part (memory.HOST_RECORD_LISTS)
Version:     0.1.0
Created:     17-12-2026
Modified:    17-12-2026
Author:      Sebastian Toyos

OutRunners' lists of colour blocks (struct palette_block_list: a length, then its entries, struct palette_block_entry:
the colours, their place, how many blocks) are the loader's native records where they are the program's
(memory.ROM_LINK_RECORDS). A palette_fade object keeps one more in its own bytes, at 28: the length (8: one entry), the
entry's colours (its own, at 34), place and blocks; start_palette_fade writes it and palette_fade_step hands its address
to queue_palette_list, where the program's lists go. The state keeps the original's bytes, the comparison's; the C keeps
the record as the native list and its one entry in the family's host part,

    struct { struct palette_block_list list; struct palette_block_entry entry; } upload;

written where the original writes the bytes (the list's length, with its entries' link to the entry beside it, then the
entry's members) and handed as &host_of(object)->FAMILY.upload.list; the projection writes the original's bytes from it
and takes them back (object_project, object_unproject, object_sync_field and spare_object_project), and the queue of
uploads takes such a record's address from it and back (queue_kinds.py's queue_view and queue_address).

An entry "object.FAMILY.FIELD" -> (host member, kind): FIELD the family's field where the record starts; kind of
ROM_LINK_RECORDS with its records after it ("records" at its end) and a value or a link member for each field of the
family the record and its one entry cover, at the same width (16-bit values, a 32-bit link), every byte of them a
field's; none of the family's fields there of ROM_FIELDS or RAM_FIELDS (the record holds them). In the C (rewrite):
each line of a function that names one of those fields is a store into it through an object pointer, written as the
record's member (the link's address_of(...) taken off: the pointer), or the hand-off of its address,

    V = address_of(&O->NAME);        (NAME the object's generic name at the record's place, or the family's field)
    F(pointer_to(V));                -> F(&host_of(O)->FAMILY.HOST.list);

V named nowhere else (its declaration goes). Anything else stops the decompile, as a record no function writes or
hands, a store of the list's length that is not one entry's bytes (8 for 8-byte entries)."""
import re

from . import memory, pointers

RECORDS = {}     # {family: (host member, kind, entry kind, offset, {offset: (field, path, bits, what)}, first field)}
WRITTEN = set()  # (families whose record a function wrote)
HANDED = set()   # (families whose record a function handed)
ALLOWED = set()  # (function names that made a pointer of the kind from a number: their text must be the hand-off)


def stop(reason):
    raise SystemExit(f"HOST_RECORD_LISTS: {reason}")


def setup(emitter, rom_families):
    """Checks the option against the layouts and the native records, and keeps it."""
    RECORDS.clear()
    for entry, (host, kind) in sorted(memory.HOST_RECORD_LISTS.items()):
        parts = entry.split(".")
        if len(parts) != 3 or parts[0] != "object":
            stop(f"{entry} is no object.family.field")
        _, family, field = parts
        scoped = emitter.layouts.scoped.get(pointers.OBJECT, {}).get(family, {})
        offset = next((off for off, (name, _bits, _signed) in scoped.items() if name == field), None)
        if offset is None or offset % 4:
            stop(f"{entry} is no field of the family's at a place of 4 bytes")
        if kind not in memory.ROM_LINK_RECORDS or kind not in pointers.LINK_RECORDS:
            stop(f"{entry}: {kind} is no kind the loader makes native records of")
        members = pointers.LINK_RECORDS[kind]
        after = [m for m in members if m[2] == "records"]
        size = pointers.STRUCTS[kind]
        if len(after) != 1 or after[0][1] != size or after[0][3] not in pointers.LINK_RECORDS:
            stop(f"{entry}: {kind} has no native records after it")
        inner = after[0][3]
        places = {}
        for (name, at, what, detail, count), base, path in \
                [(m, 0, "list") for m in members if m[2] != "records"] \
                + [(m, size, "entry") for m in pointers.LINK_RECORDS[inner]]:
            bits = detail[0] if what == "value" else 32 if what == "link" else None
            if bits is None or count is not None:
                stop(f"{entry}: {kind}'s or {inner}'s {name} is no value nor link")
            place = offset + base + at
            found = scoped.get(place)
            if found is None or found[1] != bits:
                stop(f"{entry}: no {bits}-bit field of {family} at {place:X} for {path}.{name}")
            if f"object.{family}.{found[0]}" in memory.ROM_FIELDS | memory.RAM_FIELDS:
                stop(f"{entry}: {family}.{found[0]} is a field of ROM_FIELDS or RAM_FIELDS: the record holds it")
            places[place] = (found[0], f"{path}.{name}", bits, what)
        end = offset + size + pointers.STRUCTS[inner]
        if sorted(places) != sorted(off for off in scoped if offset <= off < end) \
                or sum(bits // 8 for _f, _p, bits, _w in places.values()) != end - offset:
            stop(f"{entry}: the family's fields from {offset:X} to {end:X} are not the record's members")
        if family not in rom_families:
            stop(f"{entry}: {family} has no host part (no field of ROM_FIELDS or RAM_FIELDS)")
        RECORDS[family] = (host, kind, inner, offset, places, field)


def kinds():
    return {record[1] for record in RECORDS.values()}


def pointer_allowed(writer, struct):
    """True where a function may make a pointer to a record kind of the option from a number: rewrite takes it, as
    the hand-off of an object's record, or stops the decompile."""
    if struct not in kinds():
        return False
    ALLOWED.add(writer.function.name)
    return True


def rewrite(text, name, emitter):
    """The function's C with the records' fields written and handed through the host part (the module's notes)."""
    if not RECORDS:
        return text
    lines = text.split("\n")
    out = []
    handed = name not in ALLOWED
    for family, (host, kind, _inner, offset, places, _first) in sorted(RECORDS.items()):
        fields = {field: (path, what) for field, path, _bits, what in places.values()}
        names = "|".join(sorted(map(re.escape, fields)))
        reach = re.compile(rf"\b{re.escape(family)}\.({names})\b")
        store = re.compile(rf"^(\t+)(\w+)->{re.escape(family)}\.({names}) = (.+);$")
        generic = emitter.layouts.names.get(pointers.OBJECT, {}).get(offset)
        address = re.compile(rf"^\t+(\w+) = address_of\(&(\w+)->(?:{re.escape(family)}\.{re.escape(_first)}"
                             + (rf"|{re.escape(generic)}" if generic else "") + r")\);$")
        kept = []
        for line in lines:
            match = store.match(line)
            if match:
                indent, base, field, value = match.groups()
                path, what = fields[field]
                if what == "link":
                    value = linked_place(emitter, family, value, name, line)
                place = f"host_of({base})->{family}.{host}"
                kept.append(f"{indent}{place}.{path} = {value};")
                if path == "list." + next(p.split(".")[1] for _f, p, _b, _w in places.values() if p.startswith("list.")):
                    if not re.fullmatch(rf"0x{pointers.STRUCTS[_inner]:X}u|{pointers.STRUCTS[_inner]}u", value):
                        stop(f"{name}: {family}'s list gets a length that is not one entry's bytes: {line.strip()}")
                    entries = next(m[0] for m in pointers.LINK_RECORDS[kind] if m[2] == "records")
                    kept.append(f"{indent}{place}.list.{entries} = &{place}.entry;")
                WRITTEN.add(family)
                continue
            if reach.search(line):
                stop(f"{name} reaches {family}'s record by its bytes: {line.strip()}")
            kept.append(line)
        lines = kept
        # (the hand-off: the record's address made a pointer of the kind)
        for index, line in enumerate(lines):
            match = address.match(line)
            if not match:
                continue
            variable, base = match.groups()
            uses = [i for i, other in enumerate(lines) if re.search(rf"\b{re.escape(variable)}\b", other)]
            call = re.compile(rf"^(\t+)(\w+)\(pointer_to\({re.escape(variable)}\)\);$")
            calls = [i for i in uses if call.match(lines[i])]
            declared = [i for i in uses if re.match(rf"^\tuint32_t .*\b{re.escape(variable)} = 0[,;]", lines[i])]
            if len(calls) != 1 or len(declared) != 1 or sorted(uses) != sorted([index] + calls + declared):
                stop(f"{name}: {variable}, the address of {family}'s record, is read otherwise")
            found = call.match(lines[calls[0]])
            lines[calls[0]] = f"{found.group(1)}{found.group(2)}(&host_of({base})->{family}.{host}.list);"
            items = [item for item in lines[declared[0]][len("\tuint32_t "):-1].split(", ")
                     if item != f"{variable} = 0"]
            lines[declared[0]] = f"\tuint32_t {', '.join(items)};" if items else None
            lines[index] = None
            lines = [each for each in lines if each is not None]
            HANDED.add(family)
            handed = True
            break
    if not handed:
        stop(f"{name} makes a pointer to a record of the option from a number, and hands no object's record")
    return "\n".join(lines)


def linked_place(emitter, family, value, name, line):
    """The pointer a link member of the record gets, from the C of its address: address_of(&O->NAME), NAME the
    object's generic field or the family's, as the family's field there (its first element for an array)."""
    match = re.fullmatch(r"address_of\(&(\w+)->(?:" + re.escape(family) + r"\.)?(\w+)\)", value)
    if match is None:
        stop(f"{name}: {family}'s record gets a link that is no place of an object: {line.strip()}")
    base, field = match.groups()
    scoped = emitter.layouts.scoped.get(pointers.OBJECT, {}).get(family, {})
    offset = next((off for off, (each, _bits, _signed) in scoped.items() if each == field), None)
    if offset is None:
        offset = next((off for off, each in emitter.layouts.names.get(pointers.OBJECT, {}).items() if each == field),
                      None)
    if offset is None or offset not in scoped:
        stop(f"{name}: {family}'s record gets a link to no field of the family's: {line.strip()}")
    own = scoped[offset][0]
    count = emitter.layouts.scoped_array_count(pointers.OBJECT, family, offset)
    return f"&{base}->{family}.{own}[0]" if count else f"&{base}->{family}.{own}"


def check_used():
    for family in sorted(RECORDS):
        if family not in WRITTEN:
            stop(f"no function writes {family}'s record")
        if family not in HANDED:
            stop(f"no function hands {family}'s record")


def host_fields(family, family_fields):
    """The family's fields in its host part, with its record."""
    if family not in RECORDS:
        return family_fields
    host, _kind, _inner, offset, _places, _first = RECORDS[family]
    return sorted(family_fields + [(host, offset, None)], key=lambda field: field[1])


def host_slots(family, member):
    """The slots of the host part the record takes (a list and its entry: two pointers' room each), or 0."""
    record = RECORDS.get(family)
    return 4 if record is not None and record[0] == member else 0


def host_line(family, indent):
    host, kind, inner, _offset, _places, _first = RECORDS[family]
    return f"{indent}struct {{ struct {kind} list; struct {inner} entry; }} {host};"


def projected(family):
    """object_project's lines: the record's members into the original's bytes."""
    if family not in RECORDS:
        return []
    host, _kind, _inner, _offset, places, _first = RECORDS[family]
    lines = []
    for field, path, _bits, what in places.values():
        value = f"host->{family}.{host}.{path}"
        if what == "link":
            value = f"ram_link_address({value}, object->{family}.{field})"
        lines.append(f"\t\tobject->{family}.{field} = {value};")
    return lines


def unprojected(family, indent="\t\t"):
    """object_unproject's lines: the record from the bytes, its entries' link to its entry."""
    if family not in RECORDS:
        return []
    host, kind, _inner, _offset, places, _first = RECORDS[family]
    entries = next(m[0] for m in pointers.LINK_RECORDS[kind] if m[2] == "records")
    lines = []
    for field, path, _bits, what in places.values():
        value = f"object->{family}.{field}"
        lines.append(f"{indent}host->{family}.{host}.{path} = {f'ram_link({value})' if what == 'link' else value};")
    return lines + [f"{indent}host->{family}.{host}.list.{entries} = &host->{family}.{host}.entry;"]


def synced(family):
    """object_sync_field's lines: the record again from the bytes where a slot of it was written."""
    if family not in RECORDS:
        return []
    _host, _kind, _inner, offset, places, _first = RECORDS[family]
    slots = (max(places) + places[max(places)][2] // 8 - offset + 3) // 4
    return [f"\t\tif (slot - offsetof(struct object, {family}.{places[offset][0]}) / 4u < {slots}u)", "\t\t{",
            *unprojected(family, "\t\t\t"), "\t\t}"]


def spare(lines_before):
    """spare_object_project's lines: the record's bytes where its host part has it (its entries' link set)."""
    lines = []
    for family, (host, kind, _inner, _offset, places, _first) in sorted(RECORDS.items()):
        entries = next(m[0] for m in pointers.LINK_RECORDS[kind] if m[2] == "records")
        lines += [f"\tif (host->{family}.{host}.list.{entries} != NULL)", "\t{"]
        lines += [f"\t\tobject->{family}.{field} = linked.{family}.{field};" for field, _p, _b, _w in places.values()]
        lines += ["\t}"]
    return lines_before[:-2] + lines + lines_before[-2:] if lines else lines_before


def queue_lines(object_places):
    """queue_kinds' lines of queue_view for an address of the state (its 'address' and 'pointer'): the record of the
    object of the family whose bytes hold it there. object_places: the C of the state's objects (text, an array)."""
    if not RECORDS:
        return []
    lines = []
    for family, (host, _kind, _inner, offset, _places, _first) in sorted(RECORDS.items()):
        lines += [f"\tif ((address >> 20 & 0xFu) == 2u)", "\t{",
                  f"\t\tstruct object *object = (struct object *)ram_link(address - 0x{offset:X}u);", "",
                  f"\t\tif (object != NULL && host_record_object(object) && object_family(object) == "
                  f"OBJECT_FAMILY_{family})",
                  f"\t\t\tpointer = &object_host(object)->{family}.{host}.list;", "\t}"]
    return lines


def helpers(object_places):
    """projection.c's helpers: whether a pointer is the start of an object of the state's, and the address the
    original holds for a record of an object's host part (0 for no such record)."""
    if not RECORDS:
        return []
    lines = ["/* whether 'object' is one of the state's objects (memory.HOST_RECORD_LISTS) */",
             "static int host_record_object(const struct object *object)", "{",
             "\tconst uintptr_t place = (uintptr_t)object;", ""]
    for text, loops in object_places:
        if loops:
            base = text.split("[")[0]
            lines += [f"\tif (place - (uintptr_t){base} < sizeof {base})",
                      f"\t\treturn (place - (uintptr_t){base}) % sizeof (struct object) == 0u;"]
        else:
            lines += [f"\tif (object == &{text})", "\t\treturn 1;"]
    lines += ["\treturn 0;", "}", "",
              "/* the address the original holds for a record an object keeps in its host part (memory.HOST_RECORD_LISTS):",
              "   its place in the object's bytes; 0 for a pointer that is no such record */",
              "static uint32_t host_record_address(const void *pointer)", "{",
              "\tconst uintptr_t place = (uintptr_t)pointer;", ""]
    for family, (host, _kind, _inner, offset, _places, _first) in sorted(RECORDS.items()):
        for text, loops in object_places:
            name = (text.split("[")[0] if loops else text).partition("->")[2].replace(".", "_")
            hosts = f"{memory.HOST}->{name}"
            if loops:
                base = text.split("[")[0]
                lines += [f"\tif (place - (uintptr_t){hosts} < sizeof {hosts})", "\t{",
                          f"\t\tconst size_t index = (place - (uintptr_t){hosts}) / sizeof (union object_host);", "",
                          f"\t\tif (pointer == &{hosts}[index].{family}.{host}.list)",
                          f"\t\t\treturn address_of(&{base}[index]) + 0x{offset:X}u;", "\t}"]
            else:
                lines += [f"\tif (pointer == &{hosts}.{family}.{host}.list)",
                          f"\t\treturn address_of(&{text}) + 0x{offset:X}u;"]
    return lines + ["\treturn 0u;", "}", ""]
