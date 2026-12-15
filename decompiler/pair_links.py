"""memory.STATE_PAIR_LINKS: an object family's array of halfword pairs, the first halfword of each the low half of the
address of a record of the state in the object's own 64 KB page (0 for none), the second a number (step 9, r9c).
OutRunners' turntable_scenery item_places: for each item of its ring, the sprite place it was drawn at the frame before
(previous_place's low half, which turntable_scenery_show gives back to previous_place before it draws the item, for
draw mode 0A's halfway copy) and its flags bit 5.

An entry "object.FAMILY.MEMBER": (host member, the links' structure, the object's member they go through, the
setter, the walker). The C keeps the links in the family's host part (host_of(object)->FAMILY.HOST[i], a pointer to
the structure for each pair) and the bytes keep only the numbers:
- the walk of the pairs, P = &OBJ->FAMILY.MEMBER[0] (a uint16_t *P stepped a halfword at a time), gets a walker of
  the links, W = &host_of(OBJ)->FAMILY.HOST[0], stepped once a pair (rewrite: P's parity, link or number, followed
  through the function's lines);
- a link given to the object's member, OBJ->VIA = LINKED(address_of(X), P[0]) and its object_sync_field, is
  SETTER(OBJ, W[0]): the projection's setter writes the link's address into the member's bytes, and for none the
  start of the object's page, which is what the original's LINKED(page, 0) gives (an item never drawn);
- a link taken back from it, P[0] = (uint16_t)OBJ->VIA, is W[0] = host_of(OBJ)->VIA;
- the projection writes each link's low half into its pair (none: the bytes as they are), the way back makes the link
  from the object's page and the low half (0: none).
An entry of no such array, a family with no host part, a member that is no 32-bit link of the object's, any other
reach of the pairs or a function that reaches none stops the decompile."""
import re

from . import memory, pointers

used = set()    # (family, member) a function's walk reached: check_used


def stop(reason):
    raise SystemExit(f"STATE_PAIR_LINKS: {reason}")


def arrays(emitter):
    """{(family, member): (offset, pairs, host member, ctype, via, setter, walker)} of the emitter's."""
    return getattr(emitter, "pair_links", {})


def setup(emitter, rom_fields, rom_families):
    """Checks memory.STATE_PAIR_LINKS against the layouts and keeps them in the emitter."""
    emitter.pair_links = {}
    names = emitter.layouts.names.get(pointers.OBJECT, {})
    object_bytes = pointers.STRUCTS.get(pointers.OBJECT, 0)
    for entry, (host, struct, via, setter, walker) in sorted(memory.STATE_PAIR_LINKS.items()):
        parts = entry.split(".")
        if len(parts) != 3 or parts[0] != "object":
            stop(f"{entry} is no object.family.member")
        _, family, member = parts
        scoped = emitter.layouts.scoped.get(pointers.OBJECT, {}).get(family, {})
        offset = next((off for off, (name, _bits, _signed) in scoped.items() if name == member), None)
        count = emitter.layouts.scoped_array_count(pointers.OBJECT, family, offset) if offset is not None else None
        if offset is None or offset % 4 or not count or count % 2 or scoped[offset][1] != 16:
            stop(f"{entry} is no array of halfword pairs of the family's")
        if offset + 2 * count > object_bytes:
            stop(f"{entry} runs past the object's end")
        if family not in rom_families:
            stop(f"{entry}: {family} has no host part (no field of ROM_FIELDS or RAM_FIELDS)")
        if struct not in pointers.STRUCTS or struct in pointers.ROM_STRUCTS or struct in pointers.BOARD_STRUCTS:
            stop(f"{entry}: {struct} is no structure of the state's")
        place = next((off for off, name in names.items() if name == via), None)
        target = pointers.TARGETS.get((pointers.OBJECT, place)) if place is not None else None
        if place is None or target is None or target[1] != 32:    # (its place in STATE_OBJECT_SLOTS: setters)
            stop(f"{entry}: {via} is no 32-bit link of struct object's in STATE_OBJECT_SLOTS")
        if any(f[0] == family and (f[1] == host or offset <= f[2] < offset + 2 * count) for f in rom_fields):
            stop(f"{entry}: {family}'s host part has {host} or a field in the pairs' slots already")
        emitter.pair_links[(family, member)] = (offset, count // 2, host, f"struct {struct} *", via, setter, walker)


def host_fields(emitter, family, family_fields):
    """The family's fields in its host part, (member, offset, ctype) by offset, with the arrays of links."""
    fields = list(family_fields) + [(entry[2], entry[0], entry[3]) for (owner, _member), entry
                                    in arrays(emitter).items() if owner == family]
    return sorted(fields, key=lambda field: field[1])


def host_slots(emitter, family, host):
    """The slots of an array of links of the family's host part (one a pair), or None for another field."""
    return next((entry[1] for (owner, _member), entry in arrays(emitter).items()
                 if owner == family and entry[2] == host), None)


def helpers(emitter):
    """projection.c's lines before object_project: the page of an object."""
    if not arrays(emitter):
        return []
    return ["/* the address of the 64 KB page an object is in: where the low halves of the links it keeps point",
            "   (memory.STATE_PAIR_LINKS) */",
            "static uint32_t object_page(const struct object *object)",
            "{",
            "\treturn address_of(object) & 0xFFFF0000u;",
            "}",
            ""]


def projected(emitter, family):
    """object_project's lines for the family's pairs: each link's low half, where there is one."""
    lines = []
    for (owner, member), (_offset, pairs, host, _ctype, _via, _setter, _walker) in sorted(arrays(emitter).items()):
        if owner == family:
            lines += [f"\t\tfor (size_t index = 0; index < 0x{pairs:X}; index++)",
                      f"\t\t\tif (host->{family}.{host}[index] != NULL)",
                      f"\t\t\t\tobject->{family}.{member}[2u * index] = LOW_LINK(host->{family}.{host}[index]);"]
    return lines


def unprojected(emitter, family):
    """object_unproject's lines for the family's pairs: each link from the object's page and its low half."""
    lines = []
    for (owner, member), (_offset, pairs, host, _ctype, _via, _setter, _walker) in sorted(arrays(emitter).items()):
        if owner == family:
            lines += [f"\t\tfor (size_t index = 0; index < 0x{pairs:X}; index++)",
                      f"\t\t\thost->{family}.{host}[index] = object->{family}.{member}[2u * index] != 0u ? "
                      f"ram_link(object_page(object) | object->{family}.{member}[2u * index]) : NULL;"]
    return lines


def setters(emitter):
    """ram.h's prototypes and projection.c's lines of the setters: a link into the object's member."""
    prototypes, lines = [], []
    for (family, member), (_offset, _pairs, _host, _ctype, via, setter, _walker) in sorted(arrays(emitter).items()):
        if via not in memory.STATE_OBJECT_SLOTS:    # (here, after STATE_OBJECT_SLOTS' and STATE_OBJECT_SETTERS' own checks)
            stop(f"object.{family}.{member}: {via} is no 32-bit link of struct object's in STATE_OBJECT_SLOTS")
        prototype = f"void {setter}(struct object *object, const void *place)"
        if prototype + ";" in prototypes:
            continue
        prototypes.append(prototype + ";")
        lines += ["",
                  f"/* a link of {family}'s {member} into the object's {via} (memory.STATE_PAIR_LINKS): the address the",
                  f"   original holds into the bytes, for none (0 in the pair) the start of the object's page, as the",
                  f"   original's LINKED(page, 0) makes it; then the slot from the bytes (object_sync_field) */",
                  prototype,
                  "{",
                  f"\tobject->{via} = place != NULL ? ram_link_address(place, 0u) : object_page(object);",
                  f"\tobject_sync_field(object, &object->{via});",
                  "}"]
    return prototypes, lines


def check_used(emitter, texts):
    """Each array reached by a function's walk, and no function's C reaching its bytes otherwise."""
    if not hasattr(emitter, "pair_links"):
        stop("the objects have no host parts (no ROM_FIELDS)")
    for (family, member), entry in sorted(arrays(emitter).items()):
        if (family, member) not in used:
            stop(f"object.{family}.{member}: no function walks it")
        start = re.compile(rf"^\t+\w+ = &\w+->{re.escape(family)}\.{re.escape(member)}\[0\];$")
        for text in texts.values():
            for line in text.split("\n"):
                if re.search(rf"->{re.escape(family)}\.{re.escape(member)}\b", line) and not start.match(line):
                    stop(f"object.{family}.{member} reached other than by a walk from its first pair: {line.strip()}")


def rewrite_all(emitter, text, name):
    """The function's C with each array's walk through the host part too (rewrite)."""
    for (family, member), (_offset, _pairs, host, ctype, via, setter, walker) in sorted(arrays(emitter).items()):
        new = rewrite(text, name, family, member, host, ctype, via, setter, walker)
        if new != text:
            used.add((family, member))
        text = new
    return text


def rewrite(text, name, family, member, host_member, ctype, via, setter, walker):
    def fail(reason):
        raise SystemExit("STATE_PAIR_LINKS: %s: %s" % (name, reason))

    lines = text.split("\n")

    start_re = re.compile(
        r"^\t+(\w+) = &(\w+)->" + re.escape(family) + r"\." + re.escape(member) + r"\[0\];$"
    )
    start_idx = -1
    obj = None
    p = None
    for i, ln in enumerate(lines):
        m = start_re.match(ln)
        if m:
            start_idx = i
            obj = m.group(2)
            p = m.group(1)
            break
    if start_idx < 0:
        return text

    decl_line = "\tuint16_t *" + p + " = NULL;"
    decl_idx = -1
    for i, ln in enumerate(lines):
        if ln == decl_line:
            decl_idx = i
            break
    if decl_idx < 0:
        fail("the pointer's declaration line is missing")

    w_decl = "\t" + ctype + "*" + walker + " = NULL;"

    inc_re = re.compile(r"^(\s*)" + re.escape(p) + r"\+\+;$")
    save_re = re.compile(r"^(\s*)(\w+) = " + re.escape(p) + r";$")
    restore_re = re.compile(r"^(\s*)" + re.escape(p) + r" = (\w+);$")
    form_a_re = re.compile(
        r"^(\s*)" + re.escape(obj) + r"->" + re.escape(via)
        + r" = LINKED\(address_of\(\w+\), " + re.escape(p) + r"\[0\]\);$"
    )
    sync_re = re.compile(
        r"^(\s*)object_sync_field\(" + re.escape(obj) + r", &"
        + re.escape(obj) + r"->" + re.escape(via) + r"\);$"
    )
    form_b_re = re.compile(
        r"^(\s*)" + re.escape(p) + r"\[0\] = \(uint16_t\)" + re.escape(obj) + r"->"
        + re.escape(family) + r"\." + re.escape(via) + r";$"
    )
    form_c_re = re.compile(
        r"^(\s*)" + re.escape(p) + r"\[0\] = \(uint16_t\)" + re.escape(obj) + r"->"
        + re.escape(via) + r";$"
    )
    open_re = re.compile(r"^(\s*)\{$")
    close_re = re.compile(r"^(\s*)\}(?: while \(.*\);)?$")
    cont_re = re.compile(r"^\s*continue\s*;")
    brk_re = re.compile(r"^\s*break\s*;")
    ret_re = re.compile(r"^\s*return\b")
    ctrl_re = re.compile(r"^\s*(for|while|do)\b")
    label_re = re.compile(r"^\s*[A-Za-z_]\w*\s*:\s*$")
    decl_re = re.compile(r"^\s*(?:const\s+)?[A-Za-z_]\w*\s+\**\w+\s*(?:=[^;]*)?;$")

    def mentions(ln):
        return re.search(r"(?<!\w)" + re.escape(p) + r"(?!\w)", ln) is not None

    out = []
    parity = 0
    stack = []
    spans = []
    pending_loop = False
    i = 0
    n = len(lines)
    while i < n:
        ln = lines[i]
        if i == decl_idx:
            out.append(ln)
            out.append(w_decl)
            i += 1
            continue
        if i == start_idx:
            out.append(ln)
            indent = re.match(r"^\s*", ln).group(0)
            out.append(indent + walker + " = &host_of(" + obj + ")->" + family
                       + "." + host_member + "[0];")
            parity = 0
            i += 1
            continue
        if i < start_idx:
            if mentions(ln) and not decl_re.match(ln):
                fail("the pointer is used before the walk starts")
            out.append(ln)
            i += 1
            continue

        s = ln.strip()

        if open_re.match(ln):
            kind = "loop" if (pending_loop or (stack and ctrl_re.match(s))) else "other"
            pending_loop = False
            stack.append([kind, parity, None])
            out.append(ln)
            i += 1
            continue

        if ctrl_re.match(s) and not open_re.match(ln) and not close_re.match(ln):
            pending_loop = i + 1 < n and open_re.match(lines[i + 1]) is not None

        if close_re.match(ln):
            if not stack:
                out.append(ln)
                i += 1
                continue
            frame = stack.pop()
            if frame[0] == "loop":
                if parity != frame[1]:
                    fail("the walk is at a number at the loop's end")
            else:
                last = frame[2]
                if last is None or not (cont_re.match(last) or brk_re.match(last)
                                        or ret_re.match(last)):
                    if parity != frame[1]:
                        fail("the block leaves the walk at a number")
                else:
                    parity = frame[1]
            out.append(ln)
            i += 1
            continue

        if s == "" or label_re.match(ln):
            out.append(ln)
            i += 1
            continue

        if cont_re.match(ln):
            loops = [frame for frame in stack if frame[0] == "loop"]
            if loops and parity != loops[-1][1]:
                fail("continue at a number")

        if mentions(ln):
            m = inc_re.match(ln)
            if m:
                if spans:
                    fail("P steps between K = P and P = K")
                out.append(ln)
                if parity == 1:
                    parity = 0
                    out.append(m.group(1) + walker + "++;")
                else:
                    parity = 1
                i += 1
                continue
            m = save_re.match(ln)
            if m:
                spans.append([m.group(2), parity])
                out.append(ln)
                i += 1
                continue
            m = restore_re.match(ln)
            if m:
                found = -1
                for j in range(len(spans) - 1, -1, -1):
                    if spans[j][0] == m.group(2):
                        found = j
                        break
                if found < 0:
                    fail("P is restored from a pointer that was not saved")
                parity = spans.pop(found)[1]
                out.append(ln)
                i += 1
                continue
            if parity == 0:
                m = form_a_re.match(ln)
                if m:
                    if i + 1 >= n or not sync_re.match(lines[i + 1]):
                        fail("the link read is not followed by the sync call")
                    out.append(m.group(1) + setter + "(" + obj + ", " + walker + "[0]);")
                    i += 2
                    continue
                m = form_b_re.match(ln) or form_c_re.match(ln)
                if m:
                    out.append(m.group(1) + walker + "[0] = host_of(" + obj + ")->" + via + ";")
                    i += 1
                    continue
                if re.search(r"(?<!\w)" + re.escape(p) + r"\[1\](?!\w)", ln):
                    out.append(ln)
                    i += 1
                    continue
                fail("a link read or written other than the listed forms")
            else:
                if re.search(r"(?<!\w)" + re.escape(p) + r"\[1\](?!\w)", ln):
                    fail("the number is indexed past its pair")
                if re.search(r"(?<!\w)" + re.escape(p) + r"(?!\[0\])(?!\w)", ln):
                    fail("the pointer is used other than by its pair's number")
                out.append(ln)
                i += 1
                continue

        if stack and s != "}":
            stack[-1][2] = s
        out.append(ln)
        i += 1

    return "\n".join(out)
