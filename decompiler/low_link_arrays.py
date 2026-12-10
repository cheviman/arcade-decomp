"""memory.STATE_LOW_LINK_ARRAYS: arrays of 16-bit links of a structure of the state's (the low halves of the addresses
of objects in the same 64 KB page), whose records are an array inside one structure with a host part: the C keeps a
struct object * for each link in the record's host part (an array of them in its holder's host part), the projection
writes each one's offset in the holder's block (a block that starts a 64 KB page: the low half the original keeps)
and takes back the object of the holder's that starts there. OutRunners' object lists (object_list.objects: the object
area's two lists, which run_objects walks and start_object and run_objects add to).

The functions' C reaches the array through the host part only (rewrite):
- an element stored by an index: E->objects[I] = address_of(V) is host_of(E)->objects[I] = V;
- a walk from the first: W = &E->objects[0] (a uint16_t *W) is a struct object **W into the host part; the read
  V = pointer_to(LINKED(address_of(V), W[0])) is V = W[0] (V's page is the holder's: V is set up to the structure
  the holder is below of right before the walk, or holds the last object read), the walk's end
  (uint16_t)address_of(V) == 0u is V == NULL, and V's set-up (V = pointer_to(address_of(S)), for its page alone)
  goes, nothing reading V between; where V is a variable of the program's (current_object), the walk's end leaves in
  it what the original does, the page's start, its holder's, as an object (clear_published_car writes into it);
- a clear of a record's halfwords, set_halfwords(address_of(&R), N, 0u), is memset(&R, 0, N * 2u) and the record's
  sync, STRUCT_sync(&R), which takes its links back from the bytes;
- a clear of a record's blocks through a view of them (B = pointer_to(address_of(E)), the view's count read as the
  record's, then a do loop that writes zeros into the view's two words and steps it a block while the count goes down
  to 0) is memset(E, 0, COUNT * sizeof (struct VIEW)) and E's sync; the count not read after the loop, the zeros' and
  the view's variables nowhere else.
Anything else that reaches the array, or a record's bytes by its address, stops the decompile."""
import re

from . import memory, pointers


def stop(reason):
    raise SystemExit(f"STATE_LOW_LINK_ARRAYS: {reason}")


def arrays(emitter):
    """{struct: (member, offset, count, holder, holder's member, records, the holder's objects)} of the emitter's."""
    return getattr(emitter, "low_link_arrays", {})


def structs(emitter):
    return set(arrays(emitter))


def setup(emitter, nested, record_fields, record_structs):
    """Checks memory.STATE_LOW_LINK_ARRAYS against the layouts and keeps them in the emitter; each array is a field
    of record_fields (its host part's), its structure one of record_structs (held in its holder's)."""
    emitter.low_link_arrays = {}
    for entry in sorted(memory.STATE_LOW_LINK_ARRAYS):
        parts = entry.split(".")
        if len(parts) != 2 or parts[0] not in emitter.layouts.names or parts[0] in pointers.ROM_STRUCTS \
                or parts[0] in pointers.BOARD_STRUCTS:
            stop(f"{entry} is no struct.member of a structure of the state's")
        struct, member = parts
        offset = next((off for off, name in emitter.layouts.names[struct].items() if name == member), None)
        array = next(((start, bits, count) for start, bits, count in pointers.arrays_of(struct, None)
                      if start == offset), None)
        target = pointers.TARGETS.get((struct, offset))
        if offset is None or array is None or not array[2] or array[1] != 16 or target is None or target[1] != 16:
            stop(f"{entry} is no array of 16-bit links")
        if pointers.link_kind(target[0]) != (pointers.OBJECT, 0):
            stop(f"{entry} holds no links to objects")
        if any(f[0] == struct for f in record_fields):
            stop(f"{entry}: struct {struct} has fields of ROM_FIELDS or RAM_FIELDS")
        holders = [(owner, name, count) for owner, inner in sorted(nested.items())
                   for _offset, (name, kind, count) in sorted(inner.items()) if kind == struct]
        if len(holders) != 1 or holders[0][2] < 1:
            stop(f"{entry}: struct {struct} is held in no one array of one structure (pointers.NESTED)")
        owner, name, count = holders[0]
        if owner not in record_structs:
            stop(f"{entry}: struct {owner}, which holds it, has no host part (no field of RAM_FIELDS)")
        blocks = [address for address, _name, block, _count in memory.STATE_BLOCKS if block == owner]
        if not blocks or any(address & 0xFFFF for address in blocks) or pointers.STRUCTS.get(owner, 0x10001) > 0x10000:
            stop(f"{entry}: the blocks of struct {owner} start no 64 KB page each (memory.STATE_BLOCKS)")
        objects = [(start, inner_name, number) for start, (inner_name, kind, number)
                   in sorted(nested.get(owner, {}).items()) if kind == pointers.OBJECT]
        if not objects:
            stop(f"{entry}: struct {owner} holds no objects")
        emitter.low_link_arrays[struct] = (member, offset, array[2], owner, name, count, objects)
        record_fields.append((struct, member, offset, emitter.pointer_ctype(pointers.OBJECT), 0))
        record_structs.append(struct)
    emitter.low_link_arrays_used = set()


def holder(emitter, struct, found):
    """held_records' entry of an array's structure, (the holder, its array's member, how many records), from its
    places in the state ('found': (C, loops) each, the holder's array the last level)."""
    _member, _offset, _count, owner, name, count, _objects = arrays(emitter)[struct]
    if not found or any(len(loops) != 1 or not text.endswith(f".{name}[index]") for text, loops in found):
        stop(f"struct {struct} is not in the arrays of struct {owner} alone")
    return owner, name, count


def count_text(emitter, struct, member):
    """The host part's member's count, '[0xN]', for an array; '' for any other member."""
    entry = arrays(emitter).get(struct)
    return f"[0x{entry[2]:X}]" if entry is not None and entry[0] == member else ""


def holder_argument(emitter, struct):
    """The holder's argument of the held record's project and unproject: ', record' for an array's structure."""
    return ", record" if struct in arrays(emitter) else ""


def functions(emitter, struct, record_places):
    """projection.c's functions of an array's structure: the holder's helpers (an object's offset in it and back),
    STRUCT_project, STRUCT_unproject, STRUCT_host and STRUCT_sync."""
    member, _offset, count, owner, name, records, objects = arrays(emitter)[struct]
    state, host = memory.STATE, memory.HOST
    lines = [f"/* the offset in a struct {owner} of an object of its own: the low half of the address the original keeps for",
             f"   it (the blocks start a 64 KB page each: memory.STATE_LOW_LINK_ARRAYS) */",
             f"static uint16_t {owner}_offset(const struct {owner} *holder, const struct object *object)", "{"]
    size = pointers.STRUCTS[pointers.OBJECT]
    for start, inner, number in objects:
        if number > 1:
            lines += [f"\tfor (uint32_t index = 0; index < 0x{number:X}u; index++)",
                      f"\t\tif (object == &holder->{inner}[index])",
                      f"\t\t\treturn 0x{start:X}u + 0x{size:X}u * index;"]
        else:
            lines += [f"\tif (object == &holder->{inner})", f"\t\treturn 0x{start:X}u;"]
    lines += ["\thost_outside(object);", "}", "",
              f"/* and back: the object of a struct {owner}'s that starts at 'offset' in it; none for any other offset */",
              f"static struct object *{owner}_object(const struct {owner} *holder, uint16_t offset)", "{",
              f"\tstruct {owner} *area = NULL;", ""]
    for index, text in enumerate(record_places[owner]):
        lines += [f"\t{'else if' if index else 'if'} (holder == &{text})", f"\t\tarea = &{text};"]
    lines += ["\telse", "\t\thost_outside(holder);"]
    for start, inner, number in objects:
        if number > 1:
            lines += [f"\tif (offset >= 0x{start:X}u && (offset - 0x{start:X}u) % 0x{size:X}u == 0u "
                      f"&& (offset - 0x{start:X}u) / 0x{size:X}u < 0x{number:X}u)",
                      f"\t\treturn &area->{inner}[(offset - 0x{start:X}u) / 0x{size:X}u];"]
        else:
            lines += [f"\tif (offset == 0x{start:X}u)", f"\t\treturn &area->{inner};"]
    lines += ["\treturn NULL;", "}", "",
              f"/* a struct {struct}'s links into its bytes: each object's offset in its holder 'holder' */",
              f"static void {struct}_project(struct {struct} *record, const struct {struct}_host *host, "
              f"const struct {owner} *holder)", "{",
              f"\tfor (size_t index = 0; index < 0x{count:X}; index++)",
              f"\t\tif (host->{member}[index] != NULL)",
              f"\t\t\trecord->{member}[index] = {owner}_offset(holder, host->{member}[index]);", "}", "",
              f"/* and back: the objects of its holder that start at its bytes (none for any other value) */",
              f"static void {struct}_unproject(const struct {struct} *record, struct {struct}_host *host, "
              f"const struct {owner} *holder)", "{",
              f"\tfor (size_t index = 0; index < 0x{count:X}; index++)",
              f"\t\thost->{member}[index] = {owner}_object(holder, record->{member}[index]);", "}", "",
              f"/* the host part of a struct {struct} of the state's (host_of): its struct {struct}_host in its holder's, "
              "by its place */",
              f"struct {struct}_host *{struct}_host(const struct {struct} *{struct})", "{"]
    for text in record_places[owner]:
        array = f"{text}.{name}"
        lines += [f"\tif ({struct} >= {array} && {struct} < {array} + 0x{records:X})",
                  f"\t\treturn &{host}->{text.partition('->')[2].replace('.', '_')}.{name}[{struct} - {array}];"]
    lines += [f"\thost_outside({struct});", "}", "",
              f"/* a struct {struct}'s host part made again from its bytes, after a clear of them "
              "(memory.STATE_LOW_LINK_ARRAYS) */",
              f"void {struct}_sync(const struct {struct} *{struct})", "{"]
    for index, text in enumerate(record_places[owner]):
        array = f"{text}.{name}"
        lines += [f"\t{'else if' if index else 'if'} ({struct} >= {array} && {struct} < {array} + 0x{records:X})",
                  f"\t\t{struct}_unproject({struct}, {struct}_host({struct}), &{text});"]
    lines += ["\telse", f"\t\thost_outside({struct});", "}", ""]
    assert state in " ".join(record_places[owner])
    return lines


def check_used(emitter, texts):
    """Each array reached by some function's C, as rewrite left it."""
    for struct, entry in sorted(arrays(emitter).items()):
        if struct not in emitter.low_link_arrays_used:
            stop(f"{struct}.{entry[0]}: no function reaches it")


def drop_declared(lines, variable):
    """The function's lines without 'variable' in its declaration (the line goes with its last)."""
    for index, line in enumerate(lines):
        found = re.match(r"^(\t)(\S.*?) (\*?\w+ = (?:0|NULL)(?:, \*?\w+ = (?:0|NULL))*);$", line)
        if found is None:
            continue
        items = found.group(3).split(", ")
        kept = [item for item in items if item.lstrip("*").split(" = ")[0] != variable]
        if len(kept) == len(items):
            continue
        if kept:
            lines[index] = f"{found.group(1)}{found.group(2)} {', '.join(kept)};"
        else:
            del lines[index]
        return lines
    stop(f"no declaration of {variable}")


def mentions(line, variable):
    return re.search(rf"\b{re.escape(variable)}\b", line) is not None


def rewrite(text, name, emitter):
    """The function's C with the arrays reached through their host parts (the module's docstring)."""
    found_arrays = arrays(emitter)
    if not found_arrays:
        return text
    lines = text.split("\n")
    for struct, (member, _offset, _count, owner, holder_member, _records, _objects) in sorted(found_arrays.items()):
        changed = False
        sync = f"{struct}_sync"
        # a clear of a record's halfwords
        clear = re.compile(rf"^(\t*)set_halfwords\(address_of\(&(.+(?:->|\.){holder_member}\[[^]]*\])\), (.+), 0u\);$")
        for index, line in enumerate(lines):
            found = clear.match(line)
            if found is not None:
                indent, place, count = found.groups()
                count = count if re.fullmatch(r"\w+", count) else f"({count})"
                lines[index:index + 1] = [f"{indent}memset(&{place}, 0, {count} * 2u);", f"{indent}{sync}(&{place});"]
                changed = True
        # an element stored by an index
        store = re.compile(rf"^(\t*)(.+)->{member}\[(.+)\] = address_of\((\w+)\);$")
        for index, line in enumerate(lines):
            found = store.match(line)
            if found is not None and record_place(emitter, lines, found.group(2), struct, holder_member):
                indent, place, element, value = found.groups()
                lines[index] = f"{indent}host_of({place})->{member}[{element}] = {value};"
                changed = True
        # the walks from the first
        start = re.compile(rf"^(\t*)(\w+) = &(.+)->{member}\[0\];$")
        while True:
            index = next((index for index, line in enumerate(lines) if start.match(line)
                          and not host_part(emitter, lines, start.match(line).group(3), struct, holder_member)
                          and record_place(emitter, lines, start.match(line).group(3), struct, holder_member)), None)
            if index is None:
                break
            indent, walk, place = start.match(lines[index]).groups()
            lines[index] = f"{indent}{walk} = &host_of({place})->{member}[0];"
            changed = True
            declared = re.compile(rf"^(\t)uint16_t \*{walk} = NULL;$")
            read = re.compile(rf"^(\t*)(\w+) = pointer_to\(LINKED\(address_of\(\2\), {walk}\[0\]\)\);$")
            object_name = None
            for other, line_text in enumerate(lines):
                if other == index:
                    continue
                if declared.match(line_text):
                    lines[other] = f"\tstruct object **{walk} = NULL;"
                    continue
                found_read = read.match(line_text)
                if found_read is not None:
                    if object_name not in (None, found_read.group(2)):
                        stop(f"{name}: {walk} is read into two variables")
                    object_name = found_read.group(2)
                    lines[other] = f"{found_read.group(1)}{object_name} = {walk}[0];"
                    continue
                if re.fullmatch(rf"\t*{walk}\+\+;", line_text) or not mentions(line_text, walk):
                    continue
                stop(f"{name}: {walk} walks {struct}.{member} and is read or written otherwise: {line_text.strip()}")
            if object_name is None:
                stop(f"{name}: {walk} walks {struct}.{member} and no object is read from it")
            end = re.compile(rf"^(\t*)if \(\(uint16_t\)address_of\({object_name}\) == 0u\)$")
            ends = [other for other, line_text in enumerate(lines) if end.match(line_text)]
            if len(ends) != 1 or ends[0] + 1 >= len(lines) \
                    or lines[ends[0] + 1] != f"{end.match(lines[ends[0]]).group(1)}\tbreak;":
                stop(f"{name}: the walk of {walk} has no one end")
            # (the object's set-up for its page, right before the walk: S the structure the holder is below)
            setup_line = re.compile(rf"^\t{object_name} = pointer_to\(address_of\((\w+)\)\);$")
            setups = [other for other in range(index) if setup_line.match(lines[other])]
            reads = [other for other, line_text in enumerate(lines) if re.fullmatch(rf"\t*{object_name} = {walk}\[0\];", line_text)]
            if len(setups) != 1 or not reads:
                stop(f"{name}: {object_name}, read from {walk}, is set up to no one structure before the walk")
            below = setup_line.match(lines[setups[0]]).group(1)
            struct_below = next((s for s, (distance, block) in pointers.BELOW.items() if block == owner), None)
            if f"{owner}_of({below})" not in place or struct_below is None \
                    or pointers.BELOW[struct_below][0] + pointers.STRUCTS.get(struct_below, 0x10000) > 0x10000:
                stop(f"{name}: {object_name} is set up to {below}, whose page is not that of {place}'s holder")
            if any(mentions(lines[other], object_name) for other in range(setups[0] + 1, min(reads))):
                stop(f"{name}: {object_name} is read between its set-up and the walk")
            indent = end.match(lines[ends[0]]).group(1)
            if re.search(rf"^\t\S.*[ *]{object_name} = (?:0|NULL)[,;]", "\n".join(lines), re.M):
                lines[ends[0]] = f"{indent}if ({object_name} == NULL)"
            else:
                # (a variable of the program's: past the walk it keeps what the original leaves in it, the start of
                # the page, its holder's start, which code after it may write into as an object)
                lines[ends[0]:ends[0] + 2] = [f"{indent}if ({object_name} == NULL)", f"{indent}{{",
                                              f"{indent}\t{object_name} = (struct object *){owner}_of({below});",
                                              f"{indent}\tbreak;", f"{indent}}}"]
            del lines[setups[0]]
        # a clear of a record's blocks through a view of them
        view_start = re.compile(r"^(\t)(\w+) = pointer_to\(address_of\((.+)\)\);$")
        for index, line in list(enumerate(lines)):
            found = view_start.match(line)
            if found is None or index >= len(lines) or lines[index] != line:
                continue
            _indent, view, place = found.groups()
            declared = [other for other, line_text in enumerate(lines)
                        if re.fullmatch(rf"\tstruct (\w+) \*{view} = NULL;", line_text)]
            if len(declared) != 1:
                continue
            kind = re.fullmatch(rf"\tstruct (\w+) \*{view} = NULL;", lines[declared[0]]).group(1)
            if not record_place(emitter, lines, place, struct, holder_member):
                continue
            lines = view_clear(lines, index, view, kind, place, struct, name, emitter)
            changed = True
            break
        if changed:
            emitter.low_link_arrays_used.add(struct)
        # anything else that reaches the array
        for line in lines:
            for found in re.finditer(rf"([\w>().-]+?(?:\[[^]]*\])?)(?:->|\.){member}\[", line):
                if line[:found.start()].endswith("address_of(&"):
                    continue    # (the address of an entry, a number of the state's: object_area list_first)
                place = found.group(1).lstrip("&(")
                if not host_part(emitter, lines, place, struct, holder_member) \
                        and record_place(emitter, lines, place, struct, holder_member):
                    stop(f"{name} reaches {struct}.{member} by its bytes: {line.strip()}")
    return "\n".join(lines)


def host_part(emitter, lines, place, struct, holder_member):
    """True where the C 'place' is the host part of a record of 'struct': host_of(R), R a record_place."""
    inner = re.fullmatch(r"host_of\((.+)\)", place)
    return inner is not None and record_place(emitter, lines, inner.group(1), struct, holder_member)


def record_place(emitter, lines, place, struct, holder_member):
    """True where the C 'place' is a record of 'struct': one of its holder's array (...->object_lists[0]), a link of
    RAM_FIELDS to one (host_of(...)->frame_list), or a variable the function declares a pointer to one."""
    if re.search(rf"(?:->|\.){holder_member}\[[^]]*\]$", place):
        return True
    if re.fullmatch(r"\w+", place):
        return any(re.fullmatch(rf"\tstruct {struct} \*{place} = NULL;", line) for line in lines)
    found = re.fullmatch(r"host_of\(.+\)->(\w+)", place)
    if found is None:
        return False
    return any(member == found.group(1) and pointers.link_kind(pointers.TARGETS[(owner, offset)][0])[0] == struct
               for owner, names in emitter.layouts.names.items() for offset, member in names.items()
               if (owner, offset) in pointers.TARGETS)


def view_clear(lines, index, view, kind, place, struct, name, emitter):
    """The lines with the clear of 'place''s blocks through 'view' (of struct 'kind') from line 'index' on as a
    memset of them and the record's sync."""
    size = pointers.STRUCTS.get(kind)
    names = emitter.layouts.names.get(kind, {})
    record_names = emitter.layouts.names.get(struct, {})
    if size != 8:
        stop(f"{name}: {view} is no view of two words of struct {struct}")
    do = next((other for other in range(index + 1, len(lines)) if lines[other] == "\tdo"), None)
    if do is None or lines[do + 1] != "\t{":
        stop(f"{name}: {view} clears no blocks of {place}")
    body = []
    end = do + 2
    while end < len(lines) and not lines[end].startswith("\t} while ("):
        body.append(lines[end])
        end += 1
    found_end = re.fullmatch(r"\t\} while \((\w+) != 0u\);", lines[end]) if end < len(lines) else None
    if found_end is None or len(body) != 4:
        stop(f"{name}: {view} clears no blocks of {place}")
    count = found_end.group(1)
    stores = [re.fullmatch(rf"\t\t{view}->(\w+) = (\w+);", line) for line in body[:2]]
    if any(found is None for found in stores) or body[2] != f"\t\t{count}--;" or body[3] != f"\t\t{view}++;":
        stop(f"{name}: {view} clears no blocks of {place}")
    offsets = sorted(next((off for off, member in names.items() if member == found.group(1)), -1) for found in stores)
    if offsets != [0, 4]:
        stop(f"{name}: {view}'s stores cover no block of struct {kind}")
    zeros = [found.group(2) for found in stores]
    before = lines[index + 1:do]
    kept = []
    for line in before:
        found = re.fullmatch(r"\t(\w+) = 0u;", line)
        if found is not None and found.group(1) in zeros:
            continue
        read = re.fullmatch(rf"\t(\w+) = {view}->(\w+);", line)
        if read is not None:
            # (a member of the view's, or its narrower name for a field's first bytes, that the record has too)
            offset = next((off for off, member in names.items() if member == read.group(2)), None)
            if offset is None:
                offset = next((off for (off, _bits), (member, _signed)
                               in emitter.layouts.overlays.get(kind, {}).items() if member == read.group(2)), None)
            if offset is None or record_names.get(offset) != read.group(2):
                stop(f"{name}: {view}->{read.group(2)} is no member of struct {struct} at the same place")
            kept.append(f"\t{read.group(1)} = {place}->{read.group(2)};")
            continue
        if mentions(line, view) or any(mentions(line, zero) for zero in zeros):
            stop(f"{name}: {view} or its zeros are read or written otherwise: {line.strip()}")
        kept.append(line)
    after = lines[end + 1:]
    others = lines[:index]
    for variable in [view, count] + zeros:
        for line in after:
            if mentions(line, variable):
                stop(f"{name}: {variable} is read after the clear of {place}: {line.strip()}")
    for variable in [view] + zeros:
        if any(mentions(line, variable) and not re.fullmatch(r"\t\S.* \*?\w+ = (?:0|NULL)(?:, \*?\w+ = (?:0|NULL))*;", line)
               for line in others):
            stop(f"{name}: {variable} is read or written before the clear of {place}")
    lines = others + kept + [f"\tmemset({place}, 0, {count} * sizeof (struct {kind}));", f"\t{struct}_sync({place});"] \
        + after
    for variable in [view] + sorted(set(zeros)):
        lines = drop_declared(lines, variable)
    return lines
