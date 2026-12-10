"""memory.ROW_PLACES: a walk over the sprite places of the frame before that the original keeps as an address
(OutRunners' road rows, road_row_draw and road_row_pair_draw: R28 previous_sprites, the place where the row's first
item went the frame before in the screen's ring of sprite places, or 100000, the program's table of blank places, when
the row was not drawn then). The original steps it a place at a time (+ 0x10, the low half masked by places_mask,
0xEFFF: the ring's 4K wrap), moves it on by the items that left the view at 8 bytes an item (half a place: the
original's own arithmetic, whose reads then fall across two places) and reads it as halfwords. The C keeps it as the
index of a halfword in a base of halfwords of its own, both native:
- the base: the program's table (blank_sprite_places, the table's name) or the ring's halfwords (a field of u16[]
  symbols.txt declares at the ring's place, sprite_place_words: the ring's two views of the same bytes);
- the index: 0 for the table; for the ring, the link the object keeps (a member of STATE_OBJECT_SLOTS', read through
  the host part) less the ring's start, in halfwords;
- the steps in halfwords (+ 8 a place, << 2 an item moved, the mask the ring's count of halfwords less one: what
  0xEFFF does to the ring's low half, which the screens' places prove below);
- the read &base[index], and the store of the new first place through host_set_MEMBER.
"local": (the base's name, (the functions), "struct.ring", the words' field, the table, the object's member). A
function that reaches the local in any other way, a ring or a words' field symbols.txt does not lay out so, a mask
that is no wrap of the ring at every screen's place, or a function not reached stops the decompile."""
import re

from . import memory, pointers


def stop(reason):
    raise SystemExit(f"ROW_PLACES: {reason}")


def functions():
    """{function: local} of the option's."""
    return {function: local for local, entry in memory.ROW_PLACES.items() for function in entry[1]}


def setup(emitter):
    """Checks memory.ROW_PLACES against the layouts and keeps what the rewrite needs in the emitter."""
    emitter.row_places = {}
    layouts = emitter.layouts
    for local, (base, names, ring, words, blank, link) in sorted(memory.ROW_PLACES.items()):
        struct, _, member = ring.partition(".")
        found = [(offset, entry) for offset, entry in layouts.nested.get(struct, {}).items() if entry[0] == member]
        if len(found) != 1:
            stop(f"{local}: {ring} is no structure's member of places")
        offset, (_name, place, count) = found[0]
        size = pointers.STRUCTS.get(place, 0)
        ring_bytes = size * count
        if not size or size % 2 or ring_bytes & (ring_bytes - 1):
            stop(f"{local}: {ring}: {count:#x} places of {size:#x} bytes is no ring of a power of two")
        if layouts.names.get(struct, {}).get(offset) != words or layouts.fields[struct].get(offset) != 16 \
                or layouts.array_count(struct, offset) != ring_bytes // 2:
            stop(f"{local}: {words} is no field of {ring_bytes // 2:#x} halfwords at {ring}'s place")
        targets = [(address, name) for address, name, kind, _number in memory.STATE_BLOCKS if kind == struct]
        if not targets:
            stop(f"{local}: no block of STATE_BLOCKS is a {struct}")
        if link not in memory.STATE_OBJECT_SLOTS:
            stop(f"{local}: {link} is no member of STATE_OBJECT_SLOTS")
        object_names = layouts.names.get(pointers.OBJECT, {})
        link_offset = next((off for off, name in object_names.items() if name == link), None)
        target = pointers.TARGETS.get((pointers.OBJECT, link_offset))
        if target is None or pointers.link_kind(target[0])[0] != place:
            stop(f"{local}: {link} links no {place}")
        emitter.row_places[local] = {
            "base": base, "functions": tuple(names), "struct": struct, "ring": member, "words": words,
            "blank": blank, "link": link, "place_halfwords": size // 2, "ring_bytes": ring_bytes,
            "starts": [(name, (address + offset) & 0xFFFF) for address, name in targets]}


def rewrite(text, name, emitter):
    """The function's C with the local as an index into its base (see the module's docstring)."""
    local = functions()[name]
    if local not in getattr(emitter, "row_places", {}):
        stop(f"{name}: {local} was not set up (it needs the host parts, memory.HOST)")
    entry = emitter.row_places[local]
    base, ring, words, blank, link = (entry[key] for key in ("base", "ring", "words", "blank", "link"))
    half = entry["place_halfwords"]

    def one(pattern, what):
        found = list(re.finditer(pattern, text, re.M))
        if not found:
            stop(f"{name}: no {what}")
        return found

    # the words' pointer, and the macro that read the ring through the address
    reads = one(rf"^(\t+)(\w+) = {local} < 0x10000u \? &{blank}\[{local} / 2u\] : (\w+)\({local}\);$",
                f"read of {local}'s halfwords from {blank} or the ring")
    pointer = reads[0].group(2)
    for read in reads:
        if read.group(2) != pointer:
            stop(f"{name}: {local}'s halfwords read into {pointer} and {read.group(2)}")
    text = re.sub(rf"^(\t+){pointer} = {local} < 0x10000u \? &{blank}\[{local} / 2u\] : \w+\({local}\);$",
                  rf"\1{pointer} = &{base}[{local}];", text, flags=re.M)
    declaration = one(rf"^\tconst uint16_t \*{pointer} = NULL;$", f"declaration of {pointer} alone")
    text = text.replace(declaration[0].group(0), f"\tconst uint16_t *{base} = NULL, *{pointer} = NULL;", 1)
    # the ring (the variable the C reaches it by), the mask
    holder = one(rf"&(\w+)->{ring}\[", f"place of the ring {ring}")[0].group(1)
    masks = {found.group(1) for found in re.finditer(rf"^\t+{local} = LINKED\({local}, {local} & (\w+)\);$",
                                                     text, re.M)}
    if len(masks) != 1:
        stop(f"{name}: {local} masked by {sorted(masks) or 'nothing'}")
    mask = masks.pop()
    values = one(rf"^\t{mask} = 0x([0-9A-F]+)u;$", f"value of {mask}")
    if len(values) != 1:
        stop(f"{name}: {mask} has another value")
    value = int(values[0].group(1), 16)
    ring_bytes = entry["ring_bytes"]
    if value != 0xFFFF & ~ring_bytes or any(start % ring_bytes or start & ring_bytes or start + 2 * ring_bytes > 0x10000
                                            for _block, start in entry["starts"]):
        stop(f"{name}: {mask} {value:#x} is no wrap of {ring} at every {entry['struct']}'s place "
             f"({', '.join(f'{block} {start:#x}' for block, start in entry['starts'])})")
    text = text.replace(values[0].group(0), f"\t{mask} = 0x{ring_bytes // 2 - 1:X}u;", 1)
    # the start: the table, or the ring at the object's link
    text = re.sub(rf"^(\t+){local} = 0u;$", rf"\1{local} = 0u;\n\1{base} = {blank};", text, count=0, flags=re.M)
    text = re.sub(rf"^(\t+){local} = (\w+)->{link};$",
                  rf"\1{base} = &{holder}->{words}[0];\n\1{local} = (uint32_t)(host_of(\2)->{link} - &{holder}->"
                  rf"{ring}[0]) * {half}u;", text, flags=re.M)
    # the steps: an item moved (bytes << n is halfwords << n - 1), a place on, the wrap
    def moved(found):
        if int(found.group(3)) < 1:
            stop(f"{name}: {local} moved by an odd count of bytes")
        return f"{found.group(1)}{local} -= {found.group(2)} << {int(found.group(3)) - 1};"
    text = re.sub(rf"^(\t+){local} -= (.+) << (\d+);$", moved, text, flags=re.M)

    def step(found):
        bytes_ = int(found.group(2), 16)
        if bytes_ % 2:
            stop(f"{name}: {local} stepped by an odd count of bytes")
        return f"{found.group(1)}{local} += {bytes_ // 2}u;"
    text = re.sub(rf"^(\t+){local} = LINKED\({local}, \(uint16_t\)\({local} \+ 0x([0-9A-F]+)u\)\);$", step, text,
                  flags=re.M)
    text = re.sub(rf"^(\t+){local} = LINKED\({local}, {local} & {mask}\);$", rf"\1{local} &= {mask};", text,
                  flags=re.M)
    # the store of the new first place, through the slot's setter
    text = re.sub(rf"^(\t+)(\w+)->{link} = address_of\((\w+)\);\n(?:\1object_sync_field\(\2, &\2->{link}\);\n)?",
                  rf"\1host_set_{link}(\2, \3);\n", text, flags=re.M)
    # anything else that reaches the local stops
    allowed = (rf"^\t+{local} = 0u;$|^\t+{base} = {blank};$|^\t+{base} = &{holder}->{words}\[0\];$"
               rf"|^\t+{local} = \(uint32_t\)\(host_of\(\w+\)->{link} - &{holder}->{ring}\[0\]\) \* {half}u;$"
               rf"|^\t+{local} -= .+ << \d+;$|^\t+{local} \+= \d+u;$|^\t+{local} &= {mask};$"
               rf"|^\t+{pointer} = &{base}\[{local}\];$")
    body = text.split("\n{\n", 1)[1] if "\n{\n" in text else text
    for line in body.split("\n"):
        if re.search(rf"\b(?:{local}|{base})\b", line) and not re.match(allowed, line) \
                and not re.match(rf"^\t(?:uint32_t|const uint16_t) ", line):
            stop(f"{name} reaches {local} otherwise: {line.strip()}")
        if re.search(rf"\b{mask}\b", line) and not re.match(
                rf"^\t+{local} &= {mask};$|^\t{mask} = 0x{ring_bytes // 2 - 1:X}u;$|^\tuint16_t ", line):
            stop(f"{name} reaches {mask} otherwise: {line.strip()}")
    return text


def check_used(emitter, texts, names):
    """Each function of the option's written, and rewritten."""
    reached = {names.get(entry) for entry in texts}
    missing = sorted(set(functions()) - reached)
    if missing:
        stop("no function " + ", ".join(missing))
