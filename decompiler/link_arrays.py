"""memory.STATE_LINK_ARRAYS: arrays of an object family's links into the state (an array entry of RAM_FIELDS' kind:
the C keeps a struct object * for each slot in the object's host part, and the projection puts the address the
original holds into the slot's bytes). OutRunners' palette fades a background or a sunset keeps
(race_background_fade_watch.fades, sunset_fade.fades: a pointer walks them, fade_slot[0] = start_palette_fade(...),
fade_slot++) and the car select's flags by car (car_select_entries.car_flags[car]).

An entry "object.FAMILY.member": (slots, count, shared):
- slots: how many the code reaches, the array's own (symbols.txt's u32[N] object) and, past them, the slot of one
  field of the family's of ROM_OVERWRITTEN it writes over (sunset_fade_start's ninth fade over fade_list, Hawaii's
  sunset);
- count: the family's member that says how many slots hold links (the walk's count), or None for all of them;
- shared: None, or (that field's member, (handlers ...)): the shared slot is the array's while the object's handler
  is one of those (and the count reaches it), the field's otherwise; the host part holds both in a union.
The functions' C reaches the arrays by name only (rewrite): an index (host_of(object)->FAMILY.member[i]) or a pointer
that walks them from the first (struct object **fade_slot = &host_of(object)->FAMILY.member[0]); anything else stops
the decompile, as an entry of no such array, a family with no host part, or slots past the object's end."""
import re

from . import memory, pointers


def stop(reason):
    raise SystemExit(f"STATE_LINK_ARRAYS: {reason}")


def arrays(emitter):
    """{(family, member): (slots, own slots, offset, ctype, count, shared member, when)} of the emitter's."""
    return getattr(emitter, "link_arrays", {})


def shares(emitter):
    """{(family, shared member): (array member, its index, when)}."""
    return {(family, entry[5]): (member, entry[1], entry[6])
            for (family, member), entry in arrays(emitter).items() if entry[5] is not None}


def setup(emitter, rom_fields, rom_families):
    """Checks memory.STATE_LINK_ARRAYS against the layouts and the ROM fields, and keeps them in the emitter."""
    emitter.link_arrays = {}
    functions = set(emitter.code_addresses.values())
    object_bytes = pointers.STRUCTS.get(pointers.OBJECT, 0)
    for entry, (slots, count, shared) in sorted(memory.STATE_LINK_ARRAYS.items()):
        parts = entry.split(".")
        if len(parts) != 3 or parts[0] != "object":
            stop(f"{entry} is no object.family.member")
        _, family, member = parts
        scoped = emitter.layouts.scoped.get(pointers.OBJECT, {}).get(family, {})
        offset = next((off for off, (name, _bits, _signed) in scoped.items() if name == member), None)
        own = emitter.layouts.scoped_array_count(pointers.OBJECT, family, offset) if offset is not None else None
        target = pointers.SCOPED_TARGETS.get((pointers.OBJECT, family, offset))
        if offset is None or offset % 4 or not own or target is None or target[1] != 32:
            stop(f"{entry} is no array of 32-bit links of the family's")
        kind = pointers.link_kind(target[0])
        if kind != (pointers.OBJECT, 0):
            stop(f"{entry} holds no links to objects")
        if family not in rom_families:
            stop(f"{entry}: {family} has no host part (no field of ROM_FIELDS or RAM_FIELDS)")
        if offset + 4 * slots > object_bytes:
            stop(f"{entry}: 0x{slots:X} slots run past the object's end")
        if count is not None and count not in (name for name, _bits, _signed in scoped.values()):
            stop(f"{entry}: {count} is no member of {family}'s")
        inside = [f for f in rom_fields if f[0] == family and offset <= f[2] < offset + 4 * slots]
        when = None
        if shared is None:
            if slots != own or inside:
                stop(f"{entry}: 0x{slots:X} slots, where the array holds 0x{own:X} and no field of the family's after it")
        else:
            name, handlers = shared
            found = [f for f in inside if f[1] == name]
            if slots != own + 1 or len(inside) != 1 or not found or found[0][2] != offset + 4 * own \
                    or (family, name) not in emitter.rom_overwritten:
                stop(f"{entry}: {name} is no field of ROM_OVERWRITTEN in the slot right after the array's 0x{own:X}")
            missing = [h for h in handlers if "FUNCTION_" + h not in functions]
            if missing or not handlers:
                stop(f"{entry}: no function says when: " + ", ".join(missing))
            when = " || ".join(f"object->handler == FUNCTION_{h}" for h in handlers)
            if count is not None:
                when = (f"({when})" if len(handlers) > 1 else when) + f" && object->{family}.{count} > 0x{own:X}u"
        emitter.link_arrays[(family, member)] = (slots, own, offset, emitter.pointer_ctype(pointers.OBJECT), count,
                                                 None if shared is None else shared[0], when)


def host_fields(emitter, family, family_fields):
    """The family's fields in its host part, (member, offset, ctype) by offset: the arrays among them, the fields
    they share a slot with left out (host_lines holds them)."""
    shared = shares(emitter)
    fields = [f for f in family_fields if (family, f[0]) not in shared]
    fields += [(member, entry[2], entry[3]) for (owner, member), entry in arrays(emitter).items() if owner == family]
    return sorted(fields, key=lambda field: field[1])


def host_lines(emitter, family, member, ctype, indent, rom_fields):
    """The host part's lines of an array: its slots, and the field of the last one in a union with them."""
    slots, own, offset, _ctype, _count, shared, _when = arrays(emitter)[(family, member)]
    if shared is None:
        return [f"{indent}{ctype}{member}[0x{slots:X}];"]
    other = next(f[3] for f in rom_fields if f[0] == family and f[1] == shared)
    return [f"{indent}union", f"{indent}{{", f"{indent}\t{ctype}{member}[0x{slots:X}];", f"{indent}\tstruct",
            f"{indent}\t{{", f"{indent}\t\tconst void *unused_{offset // 4:X}[0x{own:X}];", f"{indent}\t\t{other}{shared};",
            f"{indent}\t}};", f"{indent}}};"]


def slots(emitter, family, member):
    """The slots a field of the host part takes: an array's, or one."""
    return arrays(emitter).get((family, member), (1,))[0]


def loop_head(family, entry):
    _slots, own, _offset, _ctype, count, _shared, _when = entry
    limit = f" && index < object->{family}.{count}" if count is not None else ""
    return f"\t\tfor (size_t index = 0; index < 0x{own:X}{limit}; index++)"


def projected(emitter, family):
    """object_project's lines for the family's arrays: each slot that holds a link, its address in the bytes."""
    lines = []
    for (owner, member), entry in sorted(arrays(emitter).items()):
        if owner != family:
            continue
        lines += [loop_head(family, entry),
                  f"\t\t\tobject->{family}.{member}[index] = ram_link_address(host->{family}.{member}[index], "
                  f"object->{family}.{member}[index]);"]
        if entry[5] is not None:
            lines += [f"\t\tif ({entry[6]})",
                      f"\t\t\tobject->{family}.{entry[5]} = ram_link_address(host->{family}.{member}[0x{entry[1]:X}], "
                      f"object->{family}.{entry[5]});"]
    return lines


def unprojected(emitter, family):
    """object_unproject's lines for the family's arrays (the shared slot is its field's: shared_unprojected)."""
    lines = []
    for (owner, member), entry in sorted(arrays(emitter).items()):
        if owner == family:
            lines += [loop_head(family, entry),
                      f"\t\t\thost->{family}.{member}[index] = ram_link(object->{family}.{member}[index]);"]
    return lines


def shared_unprojected(emitter, family, member, indent, lines):
    """A shared slot's field from the bytes: the array's link while it holds one, the field's own 'lines' else."""
    array, index, when = shares(emitter)[(family, member)]
    return [f"{indent}if ({when})", f"{indent}\thost->{family}.{array}[0x{index:X}] = ram_link(object->{family}.{member});",
            f"{indent}else"] + [indent + "\t" + line[len(indent):] for line in lines]


def synced(emitter, family):
    """object_sync_field's lines for the family's arrays: the slot of the place, from its bytes."""
    lines = []
    for (owner, member), entry in sorted(arrays(emitter).items()):
        if owner != family:
            continue
        first = f"offsetof(struct object, {family}.{member}) / 4u"
        lines += [f"\t\tif (slot - {first} < 0x{entry[1]:X}u)",
                  f"\t\t\thost->{family}.{member}[slot - {first}] = ram_link(object->{family}.{member}[slot - {first}]);"]
    return lines


def check_used(emitter, texts):
    """Each array reached by some function's C (its walk or index), as rewrite left it."""
    for family, member in sorted(arrays(emitter)):
        place = re.compile(rf"host_of\(\w+\)->{re.escape(family)}\.{re.escape(member)}\[")
        if not any(place.search(text) for text in texts.values()):
            stop(f"object.{family}.{member}: no function reaches it")


def rewrite(text, name, arrays):
    """The function's C with the arrays reached through the host part (the module's docstring); a reach of
    their bytes that is no such index or walk stops the decompile."""
    if not arrays:
        return text
    lines = text.split("\n")

    def repl_host(m, P):
        return "host_of(%s)->%s[%s]" % (m.group(1), P, m.group(2))

    def drop_from_declaration(out, V):
        decl = None
        for i, ln in enumerate(out):
            m = re.match(r"^(\t)(\S.*?) (\w+ = 0(?:, \w+ = 0)*);$", ln)
            if m and re.search(r"(?:^|, )" + re.escape(V) + r" = 0(?:, |$)", m.group(3)):
                decl = i
                break
        if decl is None:
            return
        m = re.match(r"^(\t)(\S.*?) (\w+ = 0(?:, \w+ = 0)*);$", out[decl])
        items = [it for it in m.group(3).split(", ") if it != V + " = 0"]
        if not items:
            del out[decl]
        else:
            out[decl] = m.group(1) + m.group(2) + " " + ", ".join(items) + ";"

    for family, member in sorted(arrays):
        P = family + "." + member
        pe = re.escape(P)

        # 1. pointer_to(BASE->P[I]) anywhere in the text
        pat_ptr = re.compile(r"pointer_to\((\w+)->" + pe + r"\[([^\]]*)\]\)")
        lines = [pat_ptr.sub(lambda m: repl_host(m, P), ln) for ln in lines]

        # 1. indexed stores on their own lines
        pat_addr = re.compile(r"^(\t*)(\w+)->" + pe + r"\[([^\]]*)\] = address_of\((.*)\);$")
        pat_zero = re.compile(r"^(\t*)(\w+)->" + pe + r"\[([^\]]*)\] = 0u;$")
        new = []
        for ln in lines:
            m = pat_addr.match(ln)
            if m:
                new.append("%shost_of(%s)->%s[%s] = %s;"
                           % (m.group(1), m.group(2), P, m.group(3), m.group(4)))
                continue
            m = pat_zero.match(ln)
            if m:
                new.append("%shost_of(%s)->%s[%s] = NULL;"
                           % (m.group(1), m.group(2), P, m.group(3)))
                continue
            new.append(ln)
        lines = new

        # 2. walks
        start_pat = re.compile(r"^(\t*)(\w+) = &(\w+)->" + pe + r"\[0\];$")
        walk = []
        for i, ln in enumerate(lines):
            m = start_pat.match(ln)
            if m:
                lines[i] = "%s%s = &host_of(%s)->%s[0];" % (m.group(1), m.group(2), m.group(3), P)
                if m.group(2) not in walk:
                    walk.append(m.group(2))
        if not walk:
            continue

        forms = []
        for W in walk:
            w = re.escape(W)
            forms += [
                (re.compile(r"^(\t*)uint32_t \*" + w + r" = NULL;$"), "decl"),
                (re.compile(r"^(\t*)" + w + r"\+\+;$"), "keep"),
                (re.compile(r"^(\t*)" + w + r" = &host_of\((\w+)\)->" + pe + r"\[0\];$"), "keep"),
                (re.compile(r"^(\t*)(\w+) = pointer_to\(" + w + r"\[(-?\d+)\]\);$"), "read"),
                (re.compile(r"^(\t*)" + w + r"\[(-?\d+)\] = 0u;$"), "null"),
                (re.compile(r"^(\t*)" + w + r"\[(-?\d+)\] = (\w+);$"), "store"),
            ]

        out = []
        i = 0
        while i < len(lines):
            ln = lines[i]
            hit = None
            for W in walk:
                for pat, kind in forms:
                    m = pat.match(ln)
                    if m:
                        hit = (W, kind, m)
                        break
                if hit:
                    break
            if not hit:
                if any(re.search(r"\b" + re.escape(W) + r"\b", ln) for W in walk):
                    raise SystemExit("STATE_LINK_ARRAYS: %s: %s walks %s and is read or written "
                                     "otherwise: %s" % (name, next(W for W in walk if re.search(r"\b" + re.escape(W) + r"\b", ln)), P, ln.strip()))
                out.append(ln)
                i += 1
                continue
            W, kind, m = hit
            if kind == "decl":
                out.append(m.group(1) + "struct object **" + W + " = NULL;")
            elif kind == "keep":
                out.append(ln)
            elif kind == "read":
                out.append("%s%s = %s[%s];" % (m.group(1), m.group(2), W, m.group(3)))
            elif kind == "null":
                out.append("%s%s[%s] = NULL;" % (m.group(1), W, m.group(2)))
            else:
                V = m.group(3)
                pm = re.match(r"^(\t*)(\w+) = address_of\((.*)\);$", out[-1] if out else "")
                if not (pm and pm.group(2) == V and pm.group(1) == m.group(1)):
                    raise SystemExit("STATE_LINK_ARRAYS: %s: %s walks %s and is read or written "
                                     "otherwise: %s" % (name, W, P, ln.strip()))
                E = pm.group(3)
                out.pop()
                out.append("%s%s[%s] = %s;" % (m.group(1), W, m.group(2), E))
                drop_from_declaration(out, V)
                rest = "\n".join(out + lines[i + 1:])
                for j, other in enumerate(out):
                    if j < len(out) and re.search(r"\b" + re.escape(V) + r"\b", other) \
                            and not re.match(r"^\t\S.* \w+ = 0(?:, \w+ = 0)*;$", other):
                        raise SystemExit("STATE_LINK_ARRAYS: %s: %s walks %s and is read or written "
                                         "otherwise: %s" % (name, W, P, ln.strip()))
                if re.search(r"\b" + re.escape(V) + r"\b", rest):
                    raise SystemExit("STATE_LINK_ARRAYS: %s: %s walks %s and is read or written "
                                     "otherwise: %s" % (name, W, P, ln.strip()))
            i += 1
        lines = out

    pat_reach = re.compile(r"\b\w+(?:->|\.)(?:" + "|".join(
        re.escape(f + "." + m) for f, m in sorted(arrays)) + r")\b")
    for ln in lines:
        m = pat_reach.search(ln)
        if m:
            raise SystemExit("STATE_LINK_ARRAYS: %s reaches %s by its bytes" % (name, m.group(0)))

    return "\n".join(lines)
