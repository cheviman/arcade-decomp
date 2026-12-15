"""
Name:        list_cursors.py
Description: fields that hold the place of an entry of an array of STATE_LOW_LINK_ARRAYS (memory.STATE_LOW_LINK_CURSORS)
Version:     0.1.0
Created:     14-12-2026
Modified:    14-12-2026
Author:      Sebastian Toyos

license:BSD-3-Clause

The arrays of 16-bit links of memory.STATE_LOW_LINK_ARRAYS (the object area's two lists, object_list.objects) are kept
as struct object * in their records' host parts. A field of their holder can hold the address of one of their entries:
OutRunners' object_area.list_first (the first object of this frame's list) and list_end (past its last one, as
run_objects leaves it: start_object adds to the list after, and the field stays). Typed in symbols.txt as links to an
"elements" kind of 16-bit values of the state's (the entries), and in memory.RAM_FIELDS, the C would keep a uint16_t *
into the bytes the host part stands for. With "holder.member": "struct.member" (the array's) in
memory.STATE_LOW_LINK_CURSORS, the host part keeps a struct object ** into the array's host part instead: the C writes
host_of(area)->list_first = &host_of(list)->objects[0] (and list_end = list_first + count), and the projection writes
the address of the entry it stands for, which it takes back from the bytes the same way. A cursor whose value is
another cursor ("object_area.list_end": "object_area.list_first") lies in that cursor's record, from its first entry to
one past its last: the host parts of the two lists touch (one past list 0's last is list 1's first), the V70's records
do not (list 1's count is between), so the place one past a record's last is told from the next record's first by the
record the other cursor is in. A cursor any other cursor follows is set only to a record's first entry; one that follows
is set to a record's first entry or to the other cursor plus a number of entries.
"""
import re

from . import memory, pointers

USED = set()    # ("holder", "member") some function's C wrote


def stop(reason):
    raise SystemExit(f"STATE_LOW_LINK_CURSORS: {reason}")


def cursors(emitter):
    """{(holder, member): (the array's struct, its member, its count, the holder's member that holds its records, how
    many records)} of the emitter's."""
    return getattr(emitter, "low_link_cursors", {})


def setup(emitter, record_fields):
    """Checks memory.STATE_LOW_LINK_CURSORS against RAM_FIELDS and the arrays, keeps them in the emitter and gives each
    field its host part's type (a pointer into the array's host part)."""
    emitter.low_link_cursors = {}
    arrays = getattr(emitter, "low_link_arrays", {})
    for entry, array in sorted(memory.STATE_LOW_LINK_CURSORS.items()):
        holder, _, member = entry.partition(".")
        if entry not in memory.RAM_FIELDS:
            stop(f"{entry} is not in RAM_FIELDS")
        if array in memory.STATE_LOW_LINK_CURSORS:
            if memory.STATE_LOW_LINK_CURSORS[array] in memory.STATE_LOW_LINK_CURSORS or array == entry \
                    or array.partition(".")[0] != holder:
                stop(f"{entry} follows {array}, which is no cursor of its holder into an array")
            array = memory.STATE_LOW_LINK_CURSORS[array]
        struct, _, array_member = array.partition(".")
        if struct not in arrays or arrays[struct][0] != array_member:
            stop(f"{array} is no array of STATE_LOW_LINK_ARRAYS")
        _member, _offset, count, owner, name, records, _objects = arrays[struct]
        if owner != holder:
            stop(f"{entry}: struct {holder} does not hold the records of {struct}")
        field = next((index for index, f in enumerate(record_fields) if f[0] == holder and f[1] == member), None)
        offset = record_fields[field][2] if field is not None else None
        target = pointers.TARGETS.get((holder, offset)) if offset is not None else None
        kind = pointers.link_kind(target[0]) if target is not None else None
        if kind is None or kind[1] or kind[0] not in pointers.ELEMENTS or kind[0] in pointers.ROM_STRUCTS \
                or kind[0] in pointers.BOARD_STRUCTS or pointers.Layouts.TYPES[pointers.ELEMENTS[kind[0]]][0] != 16:
            stop(f"{entry} is no link to the 16-bit values of an elements kind of the state's")
        record_fields[field] = (holder, member, offset, f"{emitter.pointer_ctype(pointers.OBJECT)}*", 0)
        emitter.low_link_cursors[(holder, member)] = (struct, array_member, count, name, records)


def rewrite(text, name, emitter):
    """The function's C with the cursors set to places of the arrays' host parts: host_of(H)->F = &R->M[0] (R a record
    of the array's struct, a pointer or an element of its holder's array), or the round trip of that place's address,
    is host_of(H)->F = &host_of(R)->M[0]."""
    lines = text.split("\n")
    for (holder, member), (struct, array_member, _count, _name, _records) in sorted(cursors(emitter).items()):
        # (also as the round trip of the entry's address the C makes of a register's copy of the other cursor:
        # pointer_to(address_of(&R->M[0])))
        start = re.compile(rf"^(\t*)host_of\((.+)\)->{member} = (?:&(.+)(->|\.){array_member}\[0\]"
                           rf"|pointer_to\(address_of\(&(.+)(->|\.){array_member}\[0\]\)\));$")
        for index, line in enumerate(lines):
            found = start.match(line)
            if found is None:
                continue
            indent, place = found[1], found[2]
            record, through = (found[3], found[4]) if found[3] is not None else (found[5], found[6])
            record = f"&{record}" if through == "." else record    # (a record itself, or a pointer to one)
            lines[index] = f"{indent}host_of({place})->{member} = &host_of({record})->{array_member}[0];"
            USED.add((holder, member))
    return "\n".join(lines)


def followed(struct, member):
    """The member of the cursor struct.member follows, or None."""
    other = memory.STATE_LOW_LINK_CURSORS.get(f"{struct}.{member}", "")
    return other.partition(".")[2] if other in memory.STATE_LOW_LINK_CURSORS else None


def project_line(emitter, struct, member):
    """The projection's lines of a cursor: the address of the entry of the holder's record it stands for (that of
    the record the cursor it follows is in, one past its last the place after it; none, as ram_link_address keeps it);
    None for any other field."""
    entry = cursors(emitter).get((struct, member))
    if entry is None:
        return None
    _array_struct, array_member, count, name, records = entry
    host, record = f"host->{name}[index].{array_member}", f"record->{name}[index].{array_member}"
    leader = followed(struct, member) or member
    nulls = f"host->{member} != NULL" + (f" && host->{leader} != NULL" if leader != member else "")
    return "\n".join([
        f"\tif (host->{member} == NULL)    /* (memory.STATE_LOW_LINK_CURSORS) */",
        f"\t\trecord->{member} = ram_link_address(NULL, record->{member});",
        f"\tfor (size_t index = 0; index < 0x{records:X}; index++)",
        f"\t\tif ({nulls} && host->{leader} >= {host} && host->{leader} < {host} + 0x{count:X})",
        f"\t\t\trecord->{member} = ram_link_address(&{record}[host->{member} - {host}], record->{member});"])


def unproject_line(emitter, struct, member):
    """The lines that take a cursor back from the bytes: the place in the host parts of the entry its address is (in
    the record the cursor it follows is in); None for any other field."""
    entry = cursors(emitter).get((struct, member))
    if entry is None:
        return None
    _array_struct, array_member, count, name, records = entry
    host, record = f"host->{name}[index].{array_member}", f"record->{name}[index].{array_member}"
    leader = followed(struct, member)
    first = "entry" if leader is None else "first"
    nulls = "entry != NULL" + (" && first != NULL" if leader is not None else "")    # (no NULL compared by place)
    return "\n".join([
        "\t{    /* (memory.STATE_LOW_LINK_CURSORS) */",
        f"\t\tconst uint16_t *entry = ram_link(record->{member});"
        + (f"\n\t\tconst uint16_t *first = ram_link(record->{leader});" if leader is not None else ""),
        "",
        f"\t\thost->{member} = NULL;",
        f"\t\tfor (size_t index = 0; index < 0x{records:X}; index++)",
        f"\t\t\tif ({nulls} && {first} >= {record} && {first} < {record} + 0x{count:X})",
        f"\t\t\t\thost->{member} = &{host}[entry - {record}];",
        "\t}"])


def check_used(texts):
    """Each cursor set by some function's C, as rewrite left it; and nothing else sets one but its own (the other
    cursor's place plus a number of entries)."""
    for entry in sorted(memory.STATE_LOW_LINK_CURSORS):
        holder, member = entry.split(".", 1)
        leader = followed(holder, member)
        array = memory.STATE_LOW_LINK_CURSORS[entry if leader is None else f"{holder}.{leader}"].partition(".")[2]
        after = "" if leader is None else rf"|host_of\(\1\)->{leader}(?: \+ \w+)?"
        kept = re.compile(rf"^\t*host_of\((.+)\)->{member} = (?:&host_of\(.+\)->{array}\[0\]{after});$")
        for text in texts.values():
            for line in text.split("\n"):
                if re.search(rf"->{member} = ", line) and not kept.match(line):
                    stop(f"{entry} set otherwise: {line.strip()}")
        if (holder, member) not in USED:
            stop(f"{entry}: no function sets it to a place of {memory.STATE_LOW_LINK_CURSORS[entry]}")
