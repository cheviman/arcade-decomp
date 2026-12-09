"""memory.STATE_OBJECT_SLOTS: members of struct object that no family owns (every family has them: OutRunners'
previous_place, the sprite place draw_object_smoothed drew the object at the frame before), which hold a link into
the state, kept in a slot of union object_host common to every family (an anonymous struct of its own, at the
member's offset / 4, as ROM_OBJECT_LINKS' slots are). Where the C keeps them:
- the read of the link: host_of(object)->previous_place (rewrite: the pointer_to of the bytes the emitter writes);
- a store of a link by the member's name: host_set_previous_place(object, pointer) (memory.STATE_OBJECT_SETTERS: it
  writes the address into the bytes and makes the slot again from them, object_sync_field), so the bytes are right
  at once (turntable_scenery reads their low half back after drawing) and the projection writes nothing;
- any other store into the member's bytes (a number: turntable_scenery's LINKED(address_of(screen), low half); a
  family's own field there: road_row's previous_sprites) followed by object_sync_field(object, &place);
- the unprojection and object_sync_field make the slot from the bytes for every object (ram_link: none for a number
  that is no exact address of the state's).
A member that is no 32-bit link of struct object's to a structure of the state's, one whose slot a family's field of
ROM_FIELDS or RAM_FIELDS, an array of STATE_LINK_ARRAYS or a slot of ROM_OBJECT_LINKS takes, one not in
STATE_OBJECT_SETTERS, or a read of its bytes other than the link's stops the decompile."""
import re

from . import memory, pointers


def stop(reason):
    raise SystemExit(f"STATE_OBJECT_SLOTS: {reason}")


def slots(emitter):
    """{member: (offset, ctype)} of the emitter's."""
    return getattr(emitter, "host_slots", {})


def setup(emitter, rom_fields):
    """Checks memory.STATE_OBJECT_SLOTS and keeps them in the emitter (ROM_OBJECT_LINKS' slots: check_links)."""
    emitter.host_slots = {}
    names = emitter.layouts.names.get(pointers.OBJECT, {})
    for member in sorted(memory.STATE_OBJECT_SLOTS):
        offset = next((off for off, name in names.items() if name == member), None)
        target = pointers.TARGETS.get((pointers.OBJECT, offset)) if offset is not None else None
        if offset is None or offset % 4 or target is None or target[1] != 32:
            stop(f"{member} is no 32-bit link of struct object's")
        kind = pointers.link_kind(target[0])
        if kind[1] or kind[0] not in pointers.STRUCTS or kind[0] in pointers.ROM_STRUCTS \
                or kind[0] in pointers.BOARD_STRUCTS:
            stop(f"{member} points at no structure of the state, at its start")
        if member not in memory.STATE_OBJECT_SETTERS:
            stop(f"{member}: its links are stored through host_set_{member} (memory.STATE_OBJECT_SETTERS)")
        held = [f"{f[0]}.{f[1]}" for f in rom_fields if f[2] // 4 == offset // 4]
        for (family, array), entry in sorted(getattr(emitter, "link_arrays", {}).items()):
            if entry[2] // 4 <= offset // 4 < entry[2] // 4 + entry[0]:
                held.append(f"{family}.{array}")
        if held:
            stop(f"{member}: its slot is {held[0]}'s too")
        emitter.host_slots[member] = (offset, emitter.pointer_ctype(kind[0]))


def check_links(emitter, link_slots):
    """No slot of ROM_OBJECT_LINKS' (link_slots: [(place, member)], known once the C is written) at a member's."""
    for member, (offset, _ctype) in sorted(slots(emitter).items()):
        for place, name in link_slots:
            if place // 4 == offset // 4:
                stop(f"{member}: its slot is ROM_OBJECT_LINKS' {name} too")


def host_lines(emitter):
    """The slots' anonymous struct in union object_host. Its padding is named after the member it comes before:
    its names are the union's own, as ROM_OBJECT_LINKS' anonymous struct's unused_N are."""
    lines = []
    if slots(emitter):
        lines += ["\tstruct", "\t{"]
        end = 0
        for member, (offset, ctype) in sorted(slots(emitter).items(), key=lambda item: item[1][0]):
            if offset // 4 > end:
                lines.append(f"\t\tconst void *unused_before_{member}[0x{offset // 4 - end:X}];")
            lines.append(f"\t\t{ctype}{member};")
            end = offset // 4 + 1
        lines.append("\t};")
    return lines


def unprojected(emitter, indent="\t"):
    """The slots from the bytes, for every object."""
    return [f"{indent}host->{member} = ram_link(object->{member});" for member in sorted(slots(emitter))]


def synced(emitter):
    """object_sync_field's lines: the slot of the place, from its bytes."""
    lines = []
    for member in sorted(slots(emitter)):
        lines += [f"\tif (slot == offsetof(struct object, {member}) / 4u)",
                  f"\t\thost->{member} = ram_link(object->{member});"]
    return lines


def store_sync(emitter, statement, store_field, base_text, place):
    """object_sync_field(base, &place) for a store into an object's bytes that covers a slot's member; None else."""
    offset, size = store_field[1], statement.bits // 8
    for _member, (start, _ctype) in sorted(slots(emitter).items()):
        if offset < start + 4 and offset + size > start:
            return f"object_sync_field({base_text}, &{place});"
    return None


def rewrite(text, name, emitter):
    """The function's C with the slots' links read through the host part; a read of their bytes that is no such
    link (other than the stores and syncs above) stops the decompile."""
    for member in sorted(slots(emitter)):
        text = re.sub(rf"pointer_to\((\w+)->{member}\)", rf"host_of(\1)->{member}", text)
        for line in text.split("\n"):
            code = re.sub(rf"^\t*\w+->{member} = [^;]*;$|object_sync_field\((\w+), &\1->{member}\);"
                          rf"|host_of\(\w+\)->{member}", "", line)
            found = re.search(rf"\b\w+->{member}\b", code)
            if found is not None:
                stop(f"{name} reaches {found.group(0)} by its bytes: {line.strip()}")
    return text


def check_used(emitter, texts):
    """Each slot read through the host part by some function."""
    for member in sorted(slots(emitter)):
        if not any(f")->{member}" in text and "host_of(" in text for text in texts.values()):
            stop(f"{member}: no function reads it")
