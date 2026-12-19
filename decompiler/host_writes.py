"""
Name:        host_writes.py
Description: the C writes what it keeps in the host's memory there alone (memory.HOST_WRITES): no setter that writes
             the address into the state's bytes too, no host part made again from the bytes after a clear of them
Version:     0.1.0
Created:     18-12-2026
Modified:    18-12-2026
Author:      Sebastian Toyos

Until now the host parts followed the bytes: a setter wrote a link's address into the record's bytes and its pointer
into the host part (host_set_MEMBER), a clear of the bytes was followed by a sync that made the host part again from
them (object_sync, STRUCT_sync, host_sync_at) and code that reaches memory by its address was bracketed by
HOST_ram_begin and HOST_ram_end. With this option the C keeps the host's as the C's own: each function's text is
rewritten so that

    host_set_previous_place(object, place);           host_of(object)->previous_place = place;
    host_set_item_previous_place(object, place);      host_of(object)->previous_place = place;
    host_set_parent(object, parent);                  host_of(object)->parent = parent;
    host_set_FAMILY_MEMBER(object, link);             host_of(object)->FAMILY.MEMBER = link;    (ROM_OVERWRITTEN)
    host_set_QUEUE(record, link[, bits]);             host_of(record)->MEMBER = link; [host_of(record)->MEMBER = bits;]
    memset(place, 0, size); X_sync(place);            memset(place, 0, size); host_clear(place, size);
    set_halfwords(address, N, 0u); host_sync_at(a);   set_halfwords(address, N, 0u); host_clear(ram(address), 2N);
    object_sync(object);  (again, no handler since)   (none: its host part is the clear's)
    object_sync_field(object, &object->field);        (none, for a new object whose handler the code has not stored:
                                                      no family's slot to make)
    HOST_ram_begin(); memset(...); ... HOST_ram_end();     each memset followed by its host_clear
    cursor = start; HOST_ram_begin(); <loop> HOST_ram_end();     the loop, then host_clear_to(start, cursor)

and HOST_ram_begin and HOST_ram_end around anything else stop the decompile, but in the functions of
memory.HOST_WRITES_UNFOLLOWED (unused routines that copy memory by its address: no host part follows them). host_clear
and host_clear_to (host_clears_lines) clear the host's variables and host parts whose bytes the range covers whole and
stop the program for one it covers in part. A call of the old helpers the rewrite leaves stops the decompile."""
import re

from . import memory

SETTER_SLOTS = {"previous_place": "previous_place", "item_previous_place": "previous_place", "parent": "parent"}
SYNCS = ("object_sync", "object_list_sync", "car_sync", "object_area_sync", "screen_sync")


def stop(function, reason):
    raise SystemExit(f"HOST_WRITES: {function}: {reason}")


def split_arguments(text):
    """The top-level arguments of a call's argument text."""
    parts, depth, start = [], 0, 0
    for index, char in enumerate(text):
        if char in "([{":
            depth += 1
        elif char in ")]}":
            depth -= 1
        elif char == "," and depth == 0:
            parts.append(text[start:index].strip())
            start = index + 1
    parts.append(text[start:].strip())
    return parts


def call(line, name):
    """The arguments of a statement line that is a call of 'name' alone, or None."""
    match = re.fullmatch(rf"(\s*){re.escape(name)}\((.*)\);", line)
    return (match.group(1), split_arguments(match.group(2))) if match else None


def setter(line, emitter):
    """The host store a setter line becomes, or None for no setter."""
    match = re.fullmatch(r"(\s*)host_set_(\w+)\((.*)\);", line)
    if not match:
        return None
    indent, name, arguments = match.group(1), match.group(2), split_arguments(match.group(3))
    if name in SETTER_SLOTS:
        return f"{indent}host_of({arguments[0]})->{SETTER_SLOTS[name]} = {arguments[1]};"
    for family, member in emitter.rom_overwritten:
        if name == f"{family}_{member}":
            return f"{indent}host_of({arguments[0]})->{family}.{member} = {arguments[1]};"
    if name in memory.ROM_QUEUES:
        # (each member by its name, not a compound literal: a struct's assignment copies its padding, which the
        # state's hash would read as a link)
        members = [member for _kind, member, _count in emitter.host_struct_members[name]]
        if len(arguments) - 1 > len(members):
            raise SystemExit(f"HOST_WRITES: host_set_{name} takes more values than struct {name}_host has members")
        values = arguments[1:] + ["0"] * (len(members) - len(arguments) + 1)
        return "\n".join(f"{indent}host_of({arguments[0]})->{member} = {value};" for member, value in zip(members, values))
    return None


def rewrite(text, function, emitter):
    """The function's text with its host writes as the C's own."""
    lines = text.split("\n")
    out = []
    bracket = None    # (the index in out of HOST_ram_begin's line, the line before it)
    host = memory.HOST
    for line in lines:
        stripped = line.strip()
        stored = setter(line, emitter)
        if stored is not None:
            if "\n" in stored and out and re.match(r"\s*(if|else|for|while)\b", out[-1]) \
                    and not out[-1].rstrip().endswith(("{", ";")):
                stop(function, "a queue's store of more than one member under a statement with no braces")
            out.append(stored)
            continue
        if stripped == f"{host}_ram_begin();":
            if bracket is not None:
                stop(function, f"{host}_ram_begin inside another")
            bracket = (len(out), out[-1].strip() if out else "")
            continue
        if stripped == f"{host}_ram_end();":
            if bracket is None:
                stop(function, f"{host}_ram_end with no {host}_ram_begin")
            start, before = bracket
            bracket = None
            inside = [entry.strip() for entry in out[start:] if entry.strip()]
            if function in memory.HOST_WRITES_UNFOLLOWED:
                continue
            clears = [call(entry, "memset") for entry in inside]
            if inside and all(found is not None and found[1][1] == "0" for found in clears):
                rebuilt = []
                for entry in out[start:]:
                    rebuilt.append(entry)
                    found = call(entry, "memset")
                    if found is not None:
                        rebuilt.append(f"{found[0]}host_clear({found[1][0]}, {found[1][2]});")
                out[start:] = rebuilt
                continue
            cursor = re.fullmatch(r"(\w+) = (&?[\w>.\-\[\]]+);", before)
            if cursor and inside[:1] == ["do"] and inside[-1].startswith("} while ("):
                indent = re.match(r"\s*", line).group(0)
                out.append(f"{indent}host_clear_to({cursor.group(2)}, {cursor.group(1)});")
                continue
            stop(function, f"{host}_ram_begin and {host}_ram_end around what is no clear")
        sync = next(((name, call(line, name)) for name in SYNCS if call(line, name)), None)
        if sync is not None:
            name, (indent, arguments) = sync
            previous = out[-1] if out else ""
            cleared = call(previous, "memset")
            if cleared is not None and cleared[1][0] == arguments[0] and cleared[1][1] == "0":
                out.append(f"{indent}host_clear({arguments[0]}, {cleared[1][2]});")
                continue
            if name == "object_sync":
                since = next((index for index in range(len(out) - 1, -1, -1)
                              if out[index].strip().startswith(f"host_clear({arguments[0]},")), None)
                if since is not None and not any(f"{arguments[0]}->handler" in entry or
                                                 f"host_of({arguments[0]})" in entry for entry in out[since:]):
                    continue    # (the object's host part is the clear's: no handler stored since)
            stop(function, f"{name}({arguments[0]}) after no clear of its bytes")
        found = call(line, "object_sync_field")
        if found is not None:
            indent, (target, place) = found
            if place.endswith("->previous_place") or place.endswith("->parent"):
                stop(function, f"object_sync_field of a slot every family has: {place}")
            started = next((index for index in range(len(out) - 1, -1, -1)
                            if out[index].strip() == f"{target} = start_object();"), None)
            if started is None or any(f"{target}->handler" in entry for entry in out[started:]):
                stop(function, f"object_sync_field({target}, {place}) of an object whose handler is stored")
            continue    # (a new object's: no family, no slot to make)
        found = call(line, "host_sync_at")
        if found is not None:
            indent, (address,) = found
            cleared = call(out[-1] if out else "", "set_halfwords")
            if cleared is None or cleared[1][0] != address or cleared[1][2] != "0u" \
                    or not re.fullmatch(r"0x[0-9A-F]+u", cleared[1][1]):
                stop(function, f"host_sync_at({address}) after no clear of a constant count of halfwords")
            out.append(f"{indent}host_clear(ram({address}), 0x{int(cleared[1][1][:-1], 16) * 2:X}u);")
            continue
        out.append(line)
    if bracket is not None:
        stop(function, f"{host}_ram_begin with no {host}_ram_end")
    result = "\n".join(out)
    left = re.search(rf"\b(host_set_\w+|{'|'.join(SYNCS)}|object_sync_field|host_sync_at|{host}_ram_begin"
                     rf"|{host}_ram_end)\(", result)
    if left:
        stop(function, f"{left.group(1)} left")
    return result


def rewrite_all(texts, names, emitter):
    """Every function's text rewritten (memory.HOST_WRITES); the functions of HOST_WRITES_UNFOLLOWED must be."""
    if not memory.HOST_WRITES:
        return
    if not memory.HOST:
        raise SystemExit("HOST_WRITES: there is no struct HOST (memory.HOST is None)")
    missing = sorted(set(memory.HOST_WRITES_UNFOLLOWED) - {names.get(entry) for entry in texts})
    if missing:
        raise SystemExit("HOST_WRITES_UNFOLLOWED: no function " + ", ".join(missing))
    for entry, text in texts.items():
        texts[entry] = rewrite(text, names.get(entry, hex(entry)), emitter)


def declarations():
    """ram.h's declarations of the clears of the host's (memory.HOST_WRITES)."""
    if not memory.HOST_WRITES:
        return []
    return ["void host_clear(const void *place, size_t bytes);",
            "void host_clear_to(const void *place, const void *end);"]


def common_members(emitter):
    """{member: (offset, ctype)}: the links into the state stored by a member's name that every family has
    (memory.STATE_OBJECT_SETTERS) and no slot of STATE_OBJECT_SLOTS keeps: their slot in union object_host is
    common to every family, and a family's own field there is the same pointer under its own name."""
    from . import object_host_slots, pointers
    if not memory.HOST_WRITES:
        return {}
    found = {}
    names = emitter.layouts.names.get(pointers.OBJECT, {})
    for member in sorted(emitter.state_setters - set(object_host_slots.slots(emitter))):
        offset = next((off for off, name in names.items() if name == member), None)
        target = pointers.TARGETS.get((pointers.OBJECT, offset)) if offset is not None else None
        if offset is None or offset % 4 or target is None or target[1] != 32:
            raise SystemExit(f"HOST_WRITES: {member} is no 32-bit link of struct object's")
        found[member] = (offset, emitter.pointer_ctype(pointers.link_kind(target[0])[0]))
    return found


def common_lines(emitter):
    """The common members' anonymous structs in union object_host."""
    lines = []
    for member, (offset, ctype) in sorted(common_members(emitter).items(), key=lambda item: item[1][0]):
        lines += ["\tstruct", "\t{", f"\t\tconst void *unused_before_{member}[0x{offset // 4:X}];",
                  f"\t\t{ctype}{member};", "\t};"]
    return lines


MEMBER = re.compile(r"\t(.*?)(\w+)(?:\[0x([0-9A-F]+)\])?;")


def host_structs(host_lines):
    """{struct: [(type text, member, count or None)]} of ram.h's struct STRUCT_host blocks (the records' host parts)."""
    found = {}
    for index, line in enumerate(host_lines):
        match = re.fullmatch(r"struct (\w+)_host", line)
        if not match or host_lines[index + 1] != "{":
            continue
        members = []
        for inner in host_lines[index + 2:]:
            if inner == "};":
                break
            member = MEMBER.fullmatch(inner)
            if member is None:
                raise SystemExit(f"HOST_WRITES: struct {match.group(1)}_host: a member host_clear cannot follow: {inner}")
            members.append((member.group(1), member.group(2), int(member.group(3), 16) if member.group(3) else None))
        found[match.group(1)] = members
    return found


def clear_lines(host_lines, named, emitter, object_places, record_places, queue_places):
    """C lines of host_clear and host_clear_to: the host's variables and host parts whose bytes in the state a range
    covers, cleared; a variable or a record's member the range covers in part stops the program
    (host_cleared_in_part, the runtime's)."""
    if not memory.HOST_WRITES:
        return []
    host, state = memory.HOST, memory.STATE
    structs = host_structs(host_lines)
    emitter.host_struct_members = structs    # (the queues' stores, member by member)
    flags = {(struct, entry[0]): member for (struct, member), entry in emitter.rom_flags.items()}
    out = [f"/* the host's variables and host parts whose bytes in struct {state} code cleared (memory.HOST_WRITES): each",
           "   one that [low, high) covers whole cleared, one it covers in part the program's stop */",
           "static bool host_covered(uintptr_t low, uintptr_t high, const void *place, size_t bytes)",
           "{",
           "\tconst uintptr_t start = (uintptr_t)place;",
           "",
           "\tif (start + bytes <= low || start >= high)",
           "\t\treturn false;",
           "\tif (start < low || start + bytes > high)",
           "\t\thost_cleared_in_part(place);",
           "\treturn true;",
           "}",
           ""]
    reached = set()

    def struct_clear(struct):
        """The lines of STRUCT_host_clear and those of the structures inside it, first."""
        if struct in reached:
            return []
        reached.add(struct)
        lines, body = [], []
        whole = struct in memory.ROM_QUEUES
        for ctype, member, count in structs[struct]:
            if (struct, member) in flags:
                continue    # (cleared with the link it is the bits of)
            inner = re.fullmatch(r"struct (\w+)_host ", ctype)
            index = "[index]" if count is not None else ""
            if count is not None:
                body.append(f"\tfor (size_t index = 0; index < 0x{count:X}; index++)")
            pad = "\t\t" if count is not None else "\t"
            if inner and inner.group(1) in structs:
                lines += struct_clear(inner.group(1))
                body.append(f"{pad}{inner.group(1)}_host_clear(low, high, &record->{member}{index}, "
                            f"&host->{member}{index});")
                continue
            body.append(f"{pad}if (host_covered(low, high, &record->{member}{index}, sizeof record->{member}{index}))")
            body.append(f"{pad}\tmemset(&host->{member}{index}, 0, sizeof host->{member}{index});")
            for (owner, flag), flagged in sorted(flags.items()):
                if owner == struct and flagged == member:
                    body.append(f"{pad}\tmemset(&host->{flag}{index}, 0, sizeof host->{flag}{index});")
        lines += [f"/* host_clear's for a struct {struct}: what of its host part 'host' goes with the record's bytes that "
                  "[low, high) clears", "   (a part of the host's that only some of them are of, the program's stop) */",
                  f"static void {struct}_host_clear(uintptr_t low, uintptr_t high, const struct {struct} *record, "
                  f"struct {struct}_host *host)", "{"]
        if whole:
            lines += ["\tif (host_covered(low, high, record, sizeof *record))", "\t\tmemset(host, 0, sizeof *host);"]
        else:
            lines += ["\tif ((uintptr_t)record + sizeof *record <= low || (uintptr_t)record >= high)", "\t\treturn;",
                      "\tif (low <= (uintptr_t)record && (uintptr_t)(record + 1) <= high)", "\t{",
                      "\t\tmemset(host, 0, sizeof *host);", "\t\treturn;", "\t}"] + body
        return lines + ["}", ""]

    calls = []
    for text, loops in object_places:
        base = text.split("[")[0]
        name = base.partition("->")[2].replace(".", "_")
        index = "[index]" if loops else ""
        if loops:
            calls.append(f"\tfor (size_t index = 0; index < 0x{loops[0]:X}; index++)")
        pad = "\t\t" if loops else "\t"
        calls += [f"{pad}if (host_covered(low, high, &{base}{index}, sizeof {base}{index}))",
                  f"{pad}\tmemset(&{host}->{name}{index}, 0, sizeof {host}->{name}{index});"]
    for struct, texts in sorted(record_places.items()):
        for text in texts:
            out += struct_clear(struct)
            calls.append(f"\t{struct}_host_clear(low, high, &{text}, &{host}->{text.partition('->')[2].replace('.', '_')});")
    for struct, places in sorted(queue_places.items()):
        for text, count in places:
            out += struct_clear(struct)
            name = text.partition("->")[2].replace(".", "_")
            calls += [f"\tfor (size_t index = 0; index < 0x{count:X}; index++)",
                      f"\t\t{struct}_host_clear(low, high, &{text}[index], &{host}->{name}[index]);"]
    variables = [(item.name, item.name) for item in named.host_items()]
    variables += [(name, name) for name, _address, _ctype, _bias, _kind in emitter.global_fields]
    variables += [(number, name) for (_scope, name), (number, _linked) in sorted(emitter.mixed_links.items())]
    for member, place in variables:
        calls += [f"\tif (host_covered(low, high, &{state}->{place}, sizeof {state}->{place}))",
                  f"\t\tmemset(&{host}->{member}, 0, sizeof {host}->{member});"]
    out += ["/* the host's of [place, place + bytes) of the state's: after a clear of those bytes */",
            "void host_clear(const void *place, size_t bytes)", "{",
            "\tconst uintptr_t low = (uintptr_t)place, high = low + bytes;", ""] + calls + ["}", "",
            "/* the same from 'place' to 'end' */",
            "void host_clear_to(const void *place, const void *end)", "{",
            "\thost_clear(place, (size_t)((const uint8_t *)end - (const uint8_t *)place));", "}", ""]
    return out

