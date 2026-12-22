# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        own_layout.py
Description: the sound program's C with the original's time and structures of its own: the state's records laid out by
             the compiler, and the projection that writes the original's bytes of them for the comparison
Version:     0.1.0
Created:     22-12-2026
Modified:    22-12-2026
Author:      Sebastian Toyos

The C with the original's time otherwise lays struct sound over the RAM the original shares with the game, packed, each
member at the board's place. With game_profile.SOUND_OWN_LAYOUT (off by default) the state is the C's own: the members
the C reaches, naturally aligned, no padding, no union, its links as C pointers. The original's places are only the
projection's (game_profile.SOUND_PROJECTION_FILE, written here): a table of where each member's bytes are in the RAM,
by which it writes them (low byte first) and gives or takes one of them for the walks the original's bugs make.

SOUND_OWN_LAYOUT is a dictionary:
    "merged"  {member: (struct, ((array of the state, its struct), ...))}  arrays whose records the C walks as one
              array of one structure (the members of the same name have to have the same place and type)
    "copied"  (struct, ...)          records the program's data is copied into whole: every byte a member (unread_XX)
    "kept"    {struct: (member, ...)}  members only the runtime reaches
    "counts"  {"struct.member": n}   arrays the original's layout writes as one element and a pad
    "links"   {"struct.member": (C type with the space or *, function)}  members that are pointers in C; the function,
              of the member's address, gives the original's 16-bit value
    "extra"   {struct: (line, ...)}  members of the C's own, with no place in the original

A record of the program's data (no record of the state) keeps its bytes as members, its unions as their bytes: all of
them single bytes, so it needs no packing.
"""
import re

RECORD = re.compile(r"^struct (\w+)\n\{\n(.*?)^\};\n", re.M | re.S)
SIZES = {"uint8_t": 1, "int8_t": 1, "uint16_t": 2, "int16_t": 2, "uint32_t": 4, "int32_t": 4}


def fail(text):
    raise SystemExit(f"SOUND_OWN_LAYOUT: {text}")


def member_line(line):
    found = re.match(r"\s*((?:struct )?\w+) (\w+)(?:\[(\w+)\])?;", line)
    if not found:
        fail(f"a line it does not read: {line.strip()}")
    return found[1], found[2], int(found[3], 0) if found[3] else None


def size_of(kind, sizes):
    if kind.startswith("struct "):
        return sizes[kind[7:]]
    return SIZES[kind]


def parse(body, sizes):
    """([(offset, type, name, count or None, in a union)], size) of a packed structure's body: of a union its first
    member, and apart the byte members of its other ones."""
    members, unions, offset, lines, at = [], [], 0, body.rstrip("\n").split("\n"), 0
    while at < len(lines):
        line = lines[at]
        if line == "\tunion":
            end = lines.index("\t};", at)
            first_lines = [each for each in lines[at + 2:end] if each.strip() not in ("struct", "{", "};")]
            kind, name, count = member_line(first_lines[0])
            width = size_of(kind, sizes) * (count or 1)
            members.append((offset, kind, name, count, len(unions)))
            narrow, inner = [], None
            for each in lines[at + 3:end]:
                if each.strip() == "struct":
                    inner = 0
                elif each.strip() == "};":
                    inner = None
                elif each.strip() != "{":
                    sub_kind, sub_name, sub_count = member_line(each)
                    if sub_kind in ("uint8_t", "int8_t") and not sub_name.startswith("pad_"):
                        narrow.append((offset + (inner or 0), sub_kind, sub_name, sub_count, None))
                    if inner is not None:
                        inner += size_of(sub_kind, sizes) * (sub_count or 1)
            unions.append(sorted(narrow))
            offset += width
            at = end + 1
            continue
        kind, name, count = member_line(line)
        members.append((offset, kind, name, count, None))
        offset += size_of(kind, sizes) * (count or 1)
        at += 1
    return members, unions, offset


def declare(kind, name, count, links, struct):
    if f"{struct}.{name}" in links:
        kind = links[f"{struct}.{name}"][0]
    space = "" if kind.endswith("*") else " "
    array = "" if count is None else f"[{count if count < 10 else f'0x{count:X}'}]"
    return f"\t{kind}{space}{name}{array};"


def state_members(struct, parsed, settings, used):
    """[(offset, type, name, count)] of the members of the record 'struct' of the state the C's own has, in the order of
    their places."""
    out = []
    for offset, kind, name, count, _ in parsed:
        if name.startswith("pad_"):
            if struct in settings.get("copied", ()):
                out.append((offset, "uint8_t", f"unread_{offset:02X}", count))
            continue
        if struct not in settings.get("copied", ()) and name not in used and name not in settings.get("kept", {}).get(
                struct, ()):
            continue
        out.append((offset, kind, name, settings.get("counts", {}).get(f"{struct}.{name}", count)))
    return out


def renamed(text, state, merged, counts):
    """'text' (C) with the arrays of the state 'merged' says as one: their records' structs under the one name, a cast
    between them gone, and each array's places in the merged one's ('counts': the arrays' lengths)."""
    for member, (struct, sources) in merged.items():
        kinds = "|".join(source for _, source in sources)
        text = re.sub(rf"\(struct (?:{kinds}) \*\)(?=\w+\b(?!->|\.|\[))", "", text)
        text = re.sub(rf"\bstruct (?:{kinds})\b", f"struct {struct}", text)
        first = 0
        for array, _ in sources:
            def indexed(found, first=first):
                return f"{state}->{member}[{first + int(found[1])}]"

            text = re.sub(rf"\b{state}->{array}\[(\d+)\]", indexed, text)
            whole = f"{state}->{member}" if not first else f"&{state}->{member}[{first}]"
            # (in the first array any index is the merged one's)
            text = re.sub(rf"\b{state}->{array}\b" + r"(?!\[)" * bool(first), whole, text)
            if re.search(rf"\b{state}->{array}\b", text):
                fail(f"{array} is reached at a place the code works out")
            first += counts[array]
    return text


def apply(records, state_text, state, texts, settings, header):
    """(sound.h's records, sound.h's state, the projection's source, what renames the merged arrays in sound.h) for
    the C whose functions are 'texts', which it renames the arrays in: 'records'
    and 'state_text' the structures as the original lays them out, 'state' the state's name, 'header' the core's
    file_header."""
    text = records + "\n" + state_text
    code = "\n".join(re.sub(r"/\*.*?\*/", "", each, flags=re.S) for each in texts.values())
    used = set(re.findall(r"(?:->|\.)(\w+)\b", code))
    bodies, sizes, parsed, unions = {}, {}, {}, {}
    for name, body in RECORD.findall(text):
        bodies[name] = body
        parsed[name], unions[name], sizes[name] = parse(body, sizes)
    links = settings.get("links", {})
    merged = settings.get("merged", {})
    lengths = {member: count for _, _, member, count, _ in parsed[state]}

    def rename(code_text):
        return renamed(code_text, state, merged, lengths)

    for entry in texts:
        texts[entry] = rename(texts[entry])
    state_records = {kind[7:] for _, kind, name, _, _ in parsed[state] if kind.startswith("struct ")}
    merged_sources = {source for _, sources in merged.values() for _, source in sources}

    # the records' own members
    own = {name: state_members(name, parsed[name], settings, used) for name in state_records}
    declarations, image = {}, []    # image: (place, stride, count, C member of the state, C stride, width, function)
    for name in state_records - merged_sources:
        declarations[name] = [declare(kind, member, count, links, name) for _, kind, member, count in own[name]] \
            + [f"\t{line}" for line in settings.get("extra", {}).get(name, ())]
    for member, (struct, sources) in merged.items():
        found = {}
        for _, source in sources:
            for offset, kind, name, count in own[source]:
                if found.setdefault(name, (offset, kind, count)) != (offset, kind, count):
                    fail(f"{struct}.{name} is not the same in every record merged")
        declarations[struct] = [declare(kind, name, count, links, struct) for name, (_, kind, count)
                                in sorted(found.items(), key=lambda item: (item[1][0], item[0]))] \
            + [f"\t{line}" for line in settings.get("extra", {}).get(struct, ())]

    # (a byte of a union's is no member: a line of the profile's has to say it another way)
    for name in state_records | merged_sources:
        narrow = {each[2] for union in unions[name] for each in union} & used
        if narrow:
            fail(f"the C reaches bytes of a union of {name}: {', '.join(sorted(narrow))}")

    # the state's members and the image's table
    state_lines, merged_done = [], {}    # state_lines: the members' lines, a merged array's as its name until its end

    def record_entries(array, first, total, place, record, struct):
        for offset, kind, name, count in own[record]:
            for element in range(1 if count is None else count):
                index = "" if count is None else f"[{element}]"
                link = links.get(f"{struct}.{name}")
                image.append((place + offset + element * SIZES[kind], sizes[record], total,
                              f"{array}[{first}].{name}{index}", f"sizeof(struct {struct})", SIZES[kind],
                              link[1] if link else None))

    for offset, kind, name, count, _ in parsed[state]:
        if name.startswith("pad_"):
            continue
        record = kind[7:] if kind.startswith("struct ") else None
        target = next(((member, struct) for member, (struct, sources) in merged.items()
                       if name in (array for array, _ in sources)), None)
        if target:
            member, struct = target
            if member not in merged_done:
                merged_done[member] = 0
                state_lines.append(member)
            record_entries(member, merged_done[member], count, offset, record, struct)
            merged_done[member] += count
            continue
        if record:
            if name in used:
                state_lines.append(f"\tstruct {record} {name}[{count}];")
                record_entries(name, 0, count, offset, record, record)
            continue
        if name not in used and name not in settings.get("kept", {}).get(state, ()):
            continue
        count = settings.get("counts", {}).get(f"{state}.{name}", count)
        state_lines.append(declare(kind, name, count, links, state))
        link = links.get(f"{state}.{name}")
        image.append((offset, SIZES[kind], count or 1, name if count is None else f"{name}[0]", str(SIZES[kind]),
                      SIZES[kind], link[1] if link else None))
    state_lines = [line if line.startswith("\t") else f"\tstruct {merged[line][0]} {line}[{merged_done[line]}];"
                   for line in state_lines]

    # sound.h's text: the data's records as bytes, the state's as declared, no packing and no assert of the state's
    def data_record(name):
        lines = []
        for offset, kind, member, count, union in parsed[name]:
            for _, sub_kind, sub_name, sub_count, _ in unions[name][union] if union is not None else \
                    [(offset, kind, member, count, None)]:
                if size_of(sub_kind, sizes) != 1:
                    fail(f"{name}.{sub_name}: a record of the data with a member wider than a byte")
                lines.append(declare(sub_kind, sub_name, sub_count, {}, name))
        return lines

    written = set()

    def record(match):
        comment, name = match[1], match[2]
        if name in merged_sources:
            struct = next(struct for struct, (_, sources) in ((each[0], each) for each in merged.values())
                          if name in (source for _, source in sources))
            if struct in written:
                return ""
            written.add(struct)
            return f"struct {struct}\n{{\n" + "\n".join(declarations[struct]) + "\n};\n"
        lines = declarations[name] if name in state_records else data_record(name)
        return f"{comment}struct {name}\n{{\n" + "\n".join(lines) + "\n};\n"

    def unpacked(part):
        """'part' without the packing and the asserts of the state's records."""
        return "\n".join(line for line in part.split("\n") if not line.startswith("#pragma pack")
                         and not (line.startswith("_Static_assert") and any(
                             re.search(rf"\bstruct {name}\b", line) for name in state_records | merged_sources)))

    records_out = unpacked(re.sub(r"^((?:/\*(?:(?!\*/)[^\n])*\*/\n)*)struct (\w+)\n\{\n.*?^\};\n", record, records,
                                  flags=re.M | re.S))
    records_out = re.sub(r"\n{3,}", "\n\n", records_out)
    before_state = unpacked(state_text[:state_text.index(f"struct {state}\n")])
    state_out = before_state + f"\n/* the program's state: its own, no place of the board's */\nstruct {state}\n{{\n" + "\n".join(state_lines) + \
        f"\n}};\nextern struct {state} *{state};"
    return records_out, state_out, projection(state, sorted(image), links, header, settings.get("converters", "")), rename


def projection(state, image, links, header, converters=""):
    """The projection's source: the state's storage, the table of its members' places in the original's RAM and the
    three functions that go by it."""
    rows = []
    for place, stride, count, member, step, width, function in image:
        rows.append(f"\t{{ 0x{place:04X}u, 0x{stride:X}u, {count}u, {width}u, offsetof(struct {state}, {member}), "
                    f"{step}, {function or 'NULL'} }},")
    return header("sound_projection.c", "the sound program's state, and the original's bytes of it (where each member "
                  "is in the RAM the original shares with the game)") + f"""#include "{state}.h"

static struct {state} program_state;
struct {state} *{state} = &program_state;

/* a member's bytes: 'count' of them in the original, 'stride' apart from 'place', 'step' apart in the structure from
   'at'; 'address' gives the original's value of a pointer */
struct image_member
{{
	uint16_t place;
	uint16_t stride;
	uint16_t count;
	uint8_t width;
	size_t at;
	size_t step;
	uint16_t (*address)(const void *member);
}};

{converters}static const struct image_member image_members[] =
{{
""" + "\n".join(rows) + f"""
}};

static uint16_t member_value(const struct image_member *member, size_t element)
{{
	const uint8_t *const at = (const uint8_t *){state} + member->at + element * member->step;

	if (member->address != NULL)
		return member->address(at);
	return member->width == 2u ? *(const uint16_t *)at : *at;
}}

/* Writes the original's bytes of the state into the RAM, low byte first; the bytes of the RAM no member has stay */
void {state}_project(void)
{{
	for (size_t index = 0; index < sizeof image_members / sizeof image_members[0]; index++)
	{{
		const struct image_member *const member = &image_members[index];

		for (size_t element = 0; element < member->count; element++)
		{{
			const size_t place = member->place + element * member->stride;
			const uint16_t value = member_value(member, element);

			SOUND_RAM8(place) = (uint8_t)value;
			if (member->width == 2u)
				SOUND_RAM8(place + 1u) = (uint8_t)(value >> 8);
		}}
	}}
}}

/* the member whose bytes 'at' is one of, with the element and the byte of it, or NULL */
static const struct image_member *member_at(uint16_t at, size_t *p_element, unsigned *p_byte)
{{
	for (size_t index = 0; index < sizeof image_members / sizeof image_members[0]; index++)
	{{
		const struct image_member *const member = &image_members[index];

		if (at < member->place)
			continue;
		const size_t element = (size_t)(at - member->place) / member->stride;
		const unsigned byte = (unsigned)((at - member->place) % member->stride);
		if (element < member->count && byte < member->width)
		{{
			*p_element = element;
			*p_byte = byte;
			return member;
		}}
	}}
	return NULL;
}}

/* Byte 'at' of the original's image of the RAM: of a member, or the RAM's own where no member is */
uint8_t {state}_image_read(uint16_t at)
{{
	size_t element = 0;
	unsigned byte = 0;
	const struct image_member *const member = member_at(at, &element, &byte);

	if (member == NULL)
		return SOUND_RAM8(at);
	return (uint8_t)(member_value(member, element) >> (8u * byte));
}}

/* ... and writes it. A pointer's bytes are left: nothing writes one */
void {state}_image_write(uint16_t at, uint8_t value)
{{
	size_t element = 0;
	unsigned byte = 0;
	const struct image_member *const member = member_at(at, &element, &byte);

	if (member == NULL)
	{{
		SOUND_RAM8(at) = value;
		return;
	}}
	if (member->address != NULL)
		return;
	uint8_t *const data = (uint8_t *){state} + member->at + element * member->step;
	if (member->width == 2u)
	{{
		const unsigned shift = 8u * byte;
		uint16_t *const word = (uint16_t *)data;
		*word = (uint16_t)((*word & ~(0xFFu << shift)) | (unsigned)value << shift);
		return;
	}}
	*data = value;
}}
"""
