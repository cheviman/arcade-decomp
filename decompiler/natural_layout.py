"""
Name:        natural_layout.py
Description: memory.STATE_NATURAL_LAYOUT: the state's structures laid out for a processor that faults on a misaligned
             access (the build's SONIC_NATURAL_LAYOUT), and the tables that keep the work RAM's image from them
Version:     0.1.0
Created:     22-12-2026
Modified:    22-12-2026
Author:      Sebastian Toyos

A window is a range of the original's bytes joined by names that share them, of any family, widened to whole
halfwords. A range the C lays something over (memory.STATE_OVERLAYS) is one window too, and a structure read as
another (a player as an object) has that one's places. A window moves as one piece, so every name keeps what it shares
with the others; it starts where the most of its names are aligned. A name a window cannot align (two names of one window want different places) gets a type of
alignment 1. The bytes no name covers are kept as arrays, so the structure holds every byte of the original's.

The work RAM stays as the image of the board's layout: the generated s32_state_store writes each window at its
original place (the state's hash, the dumps), s32_state_load reads them back, and s32_state_place and
s32_state_offset turn a place of the image into the structure's and back, for the accesses by address.
"""
import re

from . import host_order

SETTING = "SONIC_NATURAL_LAYOUT"
ORDERS = re.compile(r"#if defined\(__BYTE_ORDER__\) && __BYTE_ORDER__ == __ORDER_BIG_ENDIAN__\n(.*?)\n#else\n"
                    r"(.*?)\n#endif", re.S)


def stop(reason):
    raise SystemExit(f"STATE_NATURAL_LAYOUT: {reason}")


def atoms_of(header, struct):
    found = []
    header.atoms(*header.bodies[struct], 0, (), found)
    # (a piece record's array of its bytes holds its size: no name of its own)
    return [atom for atom in found if not atom["name"].startswith("be_") and atom["name"] != "bytes"
            and not re.search(r"_pad_\d+$", atom["name"])]


def name_of(atom):
    return ".".join(atom["scope"] + (atom["name"],))


def views(overlays):
    """[(offset, length)] of the work RAM the C lays a structure or an access over (memory.STATE_OVERLAYS): each
    stays in one piece."""
    found = []
    for where in overlays.values():
        if isinstance(where, str):
            continue
        for place in where:
            if place[0] == "link":
                found.append((place[1], 0x30))
            elif not isinstance(place[0], str):
                offset, count = place[:2]
                if count > 1 and len(place) > 2 and place[2] >= 0x30:
                    continue    # (whole records, one after another: no view of another layout)
                length = count * place[2] if len(place) > 2 and place[2] else 4
                found.append((offset, max(length, place[3] if len(place) > 3 else 2)))
    return found


def link_spec(spec):
    """(name, C type, the image's bytes, what they hold for NULL) of an entry of memory.STATE_LINK_POINTERS: a
    name alone is a link between objects."""
    return (spec, "struct object *", 2, 0xFFFF) if isinstance(spec, str) else spec


def by_pointer_size(wide, narrow):
    """The lines for a 64-bit host and for a 32-bit one, or one copy where they are the same."""
    if wide == narrow:
        return wide
    return ["#if UINTPTR_MAX > 0xFFFFFFFFu", *wide, "#else", *narrow, "#endif"]


def held(atom, at, size):
    """A constraint: an atom of another structure, or a range that stays in one piece; no declaration of its own."""
    return dict(at=at, size=size, scope=atom["scope"] if atom else (), name=atom["name"] if atom else "",
                type=atom["type"] if atom else None, constraint=True)


class Struct:
    """A structure's new layout: self.windows [(original start, end, new start)], self.size, self.atoms (each with
    "be": its new place), self.misaligned."""

    def __init__(self, header, name, done, size=None, holds=(), apart=(), shared=0):
        """apart: the members that get a member of their own for their value, after the first 'shared' bytes; the
        bytes they had stay where they were, named NAME_bytes, for what else is kept there."""
        self.name = name
        self.links = []
        original = size or header.type_size(f"struct {name}")
        atoms = [atom for atom in atoms_of(header, name) if atom["at"] + atom["size"] <= original]
        for index, atom in enumerate(atoms):
            if atom["name"] in [member["name"] for member in apart] and not atom["scope"]:
                atoms[index] = dict(atom, name=f"{atom['name']}_bytes",
                                    text=f"{atom['type']} {atom['name']}_bytes;")
        arrays = []    # (atom, element's layout, element's original size, count)
        for atom in atoms:
            element = atom["type"].split()[-1] if atom["type"] else None
            if element in done:
                width = header.type_size(atom["type"])
                arrays.append((atom, done[element], width, atom["size"] // width))
        aliases = []
        for atom in list(atoms):
            for array, element, width, _count in arrays:
                if atom is not array and array["at"] <= atom["at"] < array["at"] + array["size"]:
                    atoms.remove(atom)
                    aliases.append((atom, array, element, width))
                    break
        numbers = []    # (the members of their own: no window, and no place in the image)
        covered = 0
        gaps = []
        for atom in sorted(atoms, key=lambda atom: atom["at"]) + [dict(at=original, size=0)]:
            if atom["at"] > covered:
                length = atom["at"] - covered
                gaps.append(dict(at=covered, size=length, scope=(), name=f"gap_{covered:04X}", type="uint8_t",
                                 dims=[f"0x{length:X}"], opaque=True,
                                 text=f"uint8_t gap_{covered:04X}[0x{length:X}];"))
            covered = max(covered, atom["at"] + atom["size"])
        windows = []
        for atom in sorted(atoms + gaps + list(holds), key=lambda atom: atom["at"]):
            first, last = atom["at"] & ~1, atom["at"] + atom["size"] + 1 & ~1
            # (a gap holds no value: it may be cut anywhere a halfword starts)
            if windows and first < windows[-1][1]:
                windows[-1][1] = max(windows[-1][1], last)
                windows[-1][2].append(atom)
            else:
                windows.append([first, last, [atom]])
        elements = {id(array): (element, width, count) for array, element, width, count in arrays}
        self.windows, self.misaligned, self.atoms, self.arrays = [], [], [], {}
        cursor = 0

        def make_room():
            nonlocal cursor
            cursor = cursor + 3 & ~3
            for atom in apart:
                numbers.append(dict(atom, be=cursor))
                cursor += atom["size"]

        for first, last, found in windows:
            if apart and not numbers and first >= shared:
                make_room()
            def alignment(atom):
                if id(atom) in elements:
                    return 4
                return host_order.SIZES.get(atom["type"], 1)

            def missed(start):
                return [atom for atom in found if (start + atom["at"] - first) % alignment(atom)]

            places = range(cursor + (cursor & 1), cursor + (cursor & 1) + 4, 2)
            start = 0 if not first else min(places, key=lambda start: (len(missed(start)), start))
            length = last - first
            for atom in found:
                if atom.get("constraint"):
                    continue
                new = dict(atom, be=start + atom["at"] - first)
                if id(atom) in elements:
                    element, width, count = elements[id(atom)]
                    self.arrays[first] = (element, width, count, new["be"])
                    length += count * (element.size - width)
                    new["size"] = count * element.size
                self.atoms.append(new)
            self.misaligned += [(atom["at"], alignment(atom), name_of(atom)) for atom in missed(start)
                                if not atom.get("constraint")]
            self.windows.append((first, last, start))
            cursor = start + length
        if apart and not numbers:
            make_room()
        self.atoms += numbers
        for atom, array, element, width in aliases:
            number, rel = divmod(atom["at"] - array["at"], width)
            placed = next(new for new in self.atoms if new["name"] == array["name"])
            new = placed["be"] + number * element.size + element.place(rel, atom["size"])
            self.atoms.append(dict(atom, be=new))
            if atom["type"] and new % host_order.SIZES.get(atom["type"], 1):
                self.misaligned.append((atom["at"], host_order.SIZES[atom["type"]], name_of(atom)))
        self.size = cursor + 3 & ~3
        self.original = original

    def link(self, specs, pointer):
        """memory.STATE_LINK_POINTERS: a pointer of the host's size ('pointer' bytes) for each link, after
        everything of the original's."""
        base = (self.size + pointer - 1) // pointer * pointer
        self.links = [(link_spec(spec), base + pointer * number) for number, spec in enumerate(specs)]
        self.size = base + pointer * len(specs)

    def place(self, offset, size):
        for first, last, start in self.windows:
            if first <= offset < last:
                if offset + size > last:
                    stop(f"struct {self.name}: a name at +{offset:X} runs over two windows")
                return start + offset - first
        stop(f"struct {self.name}: no window holds +{offset:X}")

    def declaration(self):
        atoms = []
        missed = {(at, name) for at, _width, name in self.misaligned}
        for atom in self.atoms:
            atom = dict(atom)
            if (atom["at"], name_of(atom)) in missed:
                atom["text"] = re.sub(r"^(u?int(16|32)_t) ",
                                      lambda match: f"state_{match[1][:-2]}_any ", atom["text"])
            atoms.append(atom)
        lines = host_order.declaration(self.name, atoms, self.size, align=4)
        lines = [line.replace("be_bytes", "bytes").replace("be_pad_", "pad_natural_") for line in lines]
        if self.links:
            pointers = []
            for (name, kind, _width, _none), at in self.links:
                pointers += ["\tstruct", "\t{", f"\t\tuint8_t pad_{name}[0x{at:X}];",
                             f"\t\t{kind}{'' if kind.endswith('*') else ' '}{name}_pointer;", "\t};"]
            # (inside the structure's union, beside its bytes: before the union's closing)
            lines = lines[:-2] + ["\t" + line for line in pointers] + lines[-2:]
        lines.append(f"_Static_assert(sizeof(struct {self.name}) == 0x{self.size:X}, \"struct {self.name}\");")
        for (name, *_), at in self.links:
            lines.append(f"_Static_assert(offsetof(struct {self.name}, {name}_pointer) == 0x{at:X}, \"{name}\");")
        seen = set()
        for atom in sorted(self.atoms, key=lambda atom: atom["be"]):
            if atom["be"] not in seen and not atom["opaque"]:
                seen.add(atom["be"])
                lines.append(f"_Static_assert(offsetof(struct {self.name}, {name_of(atom)}) == 0x{atom['be']:X}, "
                             f"\"{atom['name']}\");")
        return lines

    def runs(self, suffix):
        """The C table of the windows: {original, new, length, inner table, count, stride, new stride}."""
        rows = []
        for first, last, start in self.windows:
            if first in self.arrays:
                element, width, count, at = self.arrays[first]
                if (first, last, start) != (first, first + width * count, at):
                    stop(f"struct {self.name}: names beside the array at +{first:X} in its window")
                rows.append([first, start, width * count, f"runs_{element.name}{suffix}",
                             len(element.merged()), width, element.size, count])
            elif rows and not rows[-1][3] and rows[-1][0] + rows[-1][2] == first \
                    and rows[-1][1] + rows[-1][2] == start:
                rows[-1][2] += last - first
            else:
                rows.append([first, start, last - first, None, 0, 0, 0, 0])
        return rows

    def merged(self):
        return self.runs("")

    def table(self, suffix):
        lines = [f"static const struct state_run runs_{self.name}{suffix}[] =", "{"]
        for original, new, length, inner, count_inner, stride, new_stride, _count in self.runs(suffix):
            lines.append(f"\t{{ 0x{original:X}u, 0x{new:X}u, 0x{length:X}u, {inner or 'NULL'}, {count_inner}u, "
                         f"0x{stride:X}u, 0x{new_stride:X}u }},")
        return lines + ["};", ""]


HEAD = """/*
 *    Name:        {file}
 *    Description: struct {struct} laid out for aligned access ({setting}), written by tools/decompile.py
 */
#if defined(_MSC_VER)    /* (x86 takes any address: the places are those of the pads alone) */
#pragma pack(push, 1)
#else
#pragma pack(push, 8)
#endif
"""
TYPES = ["#ifndef STATE_ANY_TYPES", "#define STATE_ANY_TYPES", "/* values at a place their width does not divide */",
         "#if defined(_MSC_VER)", "typedef uint16_t state_uint16_any;", "typedef int16_t state_int16_any;",
         "typedef uint32_t state_uint32_any;", "typedef int32_t state_int32_any;", "#else",
         "typedef uint16_t state_uint16_any __attribute__((aligned(1)));",
         "typedef int16_t state_int16_any __attribute__((aligned(1)));",
         "typedef uint32_t state_uint32_any __attribute__((aligned(1)));",
         "typedef int32_t state_int32_any __attribute__((aligned(1)));", "#endif", "#endif", ""]

CODE = """
struct state_run
{
	uint32_t original, host, length;
	const struct state_run *inner;    /* the runs of each record of an array, or NULL */
	uint32_t inner_count, stride, host_stride;
};
"""
FUNCTIONS = """
static struct @STATE@ natural_state;
struct @STATE@ *@STATE@ = &natural_state;

/* the run that holds 'offset', by its original place or by its place in the structure: the last one that starts at
   or before it */
static const struct state_run *run_at(const struct state_run *runs, uint32_t count, uint32_t offset, int of_host)
{
	uint32_t low = 0, high = count;

	while (high - low > 1u)
	{
		const uint32_t middle = (low + high) / 2u;

		if ((of_host ? runs[middle].host : runs[middle].original) <= offset)
			low = middle;
		else
			high = middle;
	}
	return &runs[low];
}

static uint32_t turned(const struct state_run *runs, uint32_t count, uint32_t offset, int of_host)
{
	const struct state_run *run = run_at(runs, count, offset, of_host);
	uint32_t into = offset - (of_host ? run->host : run->original);
	const uint32_t base = of_host ? run->original : run->host;

	if (run->inner)
	{
		const uint32_t from = of_host ? run->host_stride : run->stride;

		return base + into / from * (of_host ? run->stride : run->host_stride)
		       + turned(run->inner, run->inner_count, into % from, of_host);
	}
	return base + into;
}

uint8_t *s32_state_place(uint32_t offset)
{
	return (uint8_t *)&natural_state + turned(runs_@STATE@, sizeof runs_@STATE@ / sizeof runs_@STATE@[0], offset, 0);
}

uint32_t s32_state_offset(const void *pointer)
{
	const uintptr_t offset = (uintptr_t)pointer - (uintptr_t)&natural_state;

	if (offset >= sizeof natural_state)
		return 0xFFFFFFFFu;
	return turned(runs_@STATE@, sizeof runs_@STATE@ / sizeof runs_@STATE@[0], (uint32_t)offset, 1);
}

static void copy_runs(const struct state_run *runs, uint32_t count, uint8_t *image, uint8_t *state, int store)
{
	for (uint32_t index = 0; index < count; index++)
	{
		const struct state_run *run = &runs[index];

		if (run->inner)
			for (uint32_t record = 0; record < run->length / run->stride; record++)
				copy_runs(run->inner, run->inner_count, image + run->original + record * run->stride,
				          state + run->host + record * run->host_stride, store);
		else if (store)
			memcpy(image + run->original, state + run->host, run->length);
		else
			memcpy(state + run->host, image + run->original, run->length);
	}
}

void s32_state_store(void)
{
	copy_runs(runs_@STATE@, sizeof runs_@STATE@ / sizeof runs_@STATE@[0], s32_board.work_ram,
	          (uint8_t *)&natural_state, 1);
}

void s32_state_load(void)
{
	copy_runs(runs_@STATE@, sizeof runs_@STATE@ / sizeof runs_@STATE@[0], s32_board.work_ram,
	          (uint8_t *)&natural_state, 0);
}
"""


LINK_FUNCTIONS = """
/* A link's pointer and its value in the image: NULL and the link's own 'none'; else the object's place in the work
   RAM (2 bytes) or the address (4). A record's link shares its bytes with other names of the record, which stay in
   the structure: the image takes each byte from the pointer while the structure holds what it held when the link was
   written (the note, per halfword of the work RAM: its two bytes, which of them still stand for a link, and whose
   pointer: two links may share a halfword). */
struct link_note_of
{
	uint8_t held[2], stand;
	const void *pointer;
};
static struct link_note_of link_notes[0x10000 / 2];

static uint8_t *link_place(const struct state_link *link, uint32_t record)
{
	return (uint8_t *)&natural_state + link->host + record * link->host_stride;
}

static uint32_t link_offset(const struct state_link *link, uint32_t record)
{
	return link->original + record * link->stride;
}

/* the image's bytes of what the pointer holds */
static void link_bytes(const struct state_link *link, uint32_t record, uint8_t *bytes)
{
	const void *pointer = NULL;
	uint32_t value = link->none;

	memcpy(&pointer, link_place(link, record), sizeof pointer);
	if (pointer)
		value = address_of(pointer);
	if (link->bytes == 2u)
	{
		const uint16_t halfword = (uint16_t)value;

		memcpy(bytes, &halfword, sizeof halfword);
	}
	else
		set_halves32(bytes, value);
}

/* the pointer from the image's bytes */
static void link_take(const struct state_link *link, uint32_t record, const uint8_t *bytes)
{
	const void *pointer = NULL;
	uint32_t value = 0;

	if (link->bytes == 2u)
	{
		uint16_t halfword = 0;

		memcpy(&halfword, bytes, sizeof halfword);
		value = halfword;
		if (value != link->none)
			pointer = s32_state_place(value);
	}
	else
	{
		value = program_halves32(bytes);
		if (value != link->none)
			pointer = place_if_any(value);
	}
	memcpy(link_place(link, record), &pointer, sizeof pointer);
}

static void link_note(uint32_t offset, const uint8_t *held, uint32_t length, const void *pointer)
{
	for (uint32_t at = 0; at < length; at += 2u)
	{
		struct link_note_of *note = &link_notes[(offset + at) / 2u];

		memcpy(note->held, held + at, 2u);
		note->stand = 3u;
		note->pointer = pointer;
	}
}

/* the pointer just read from the image's 'bytes': it stands for those it gives back */
static void link_note_taken(const struct state_link *link, uint32_t record, const uint8_t *bytes)
{
	const uint32_t offset = link_offset(link, record);
	uint8_t linked[4] = {0};

	link_bytes(link, record, linked);
	for (uint32_t at = 0; at < link->bytes; at += 2u)
	{
		struct link_note_of *note = &link_notes[(offset + at) / 2u];
		const uint8_t stand = (uint8_t)((linked[at] == bytes[at]) | (linked[at + 1u] == bytes[at + 1u]) << 1);

		if (stand)
		{
			memcpy(note->held, bytes + at, 2u);
			note->stand = stand;
			note->pointer = link_place(link, record);
		}
		else if (note->pointer == link_place(link, record))
			note->stand = 0u;
	}
}

/* 'bytes' (the structure's) with the link's where they still stand for it; a byte written since stands no more */
static void link_compose(const struct state_link *link, uint32_t record, uint8_t *bytes)
{
	const uint32_t offset = link_offset(link, record);
	uint8_t linked[4] = {0};

	link_bytes(link, record, linked);
	for (uint32_t at = 0; at < link->bytes; at++)
	{
		struct link_note_of *note = &link_notes[(offset + at) / 2u];
		const uint8_t bit = (uint8_t)(1u << (at & 1u));

		if (!(note->stand & bit) || note->pointer != link_place(link, record))
			continue;
		if (bytes[at] == note->held[at & 1u])
			bytes[at] = linked[at];
		else
			note->stand &= (uint8_t)~bit;
	}
}

static int link_noted(const struct state_link *link, uint32_t record)
{
	return link_notes[link_offset(link, record) / 2u].stand != 0u;
}

/* The setters of a record's link (game.h): 'member' is the link's place in the structure, 'pointer' the member that
   holds it. A link written: the bytes there stand for it. A clear (a plain write of the bytes): they are the image's
   again. */
void s32_state_link_written(const void *member, const void *pointer, uint32_t length)
{
	const uint32_t offset = s32_state_offset(member);

	if (offset < 0x10000u)
		link_note(offset, (const uint8_t *)member, length, pointer);
}

void s32_state_link_cleared(const void *member, uint32_t length)
{
	const uint32_t offset = s32_state_offset(member);

	if (offset < 0x10000u)
		for (uint32_t at = 0; at < length; at += 2u)
			link_notes[(offset + at) / 2u].stand = 0u;
}

/* set while code reaches memory by its address: the halfwords hold the links then, and are what is stored */
static int links_in_halfwords;

static void store_links(void)
{
	for (uint32_t index = 0; index < sizeof state_links / sizeof state_links[0]; index++)
	{
		const struct state_link *link = &state_links[index];

		for (uint32_t record = 0; record < link->count; record++)
		{
			uint8_t *image = s32_board.work_ram + link_offset(link, record);

			if (link->shared)
				link_compose(link, record, image);
			else if (!links_in_halfwords)
				link_bytes(link, record, image);
		}
	}
}

static void load_links(void)
{
	links_in_halfwords = 0;
	memset(link_notes, 0, sizeof link_notes);
	for (uint32_t index = 0; index < sizeof state_links / sizeof state_links[0]; index++)
	{
		const struct state_link *link = &state_links[index];

		for (uint32_t record = 0; record < link->count; record++)
		{
			const uint8_t *image = s32_board.work_ram + link_offset(link, record);

			link_take(link, record, image);
			if (link->shared)
				link_note_taken(link, record, image);
		}
	}
}

/* Around code that reaches memory by its address (world_project and world_unproject), which in this layout reads
   and writes the structure: the links put in their places, and read back from them. */
void s32_state_links_to_halfwords(void)
{
	links_in_halfwords = 1;
	for (uint32_t index = 0; index < sizeof state_links / sizeof state_links[0]; index++)
	{
		const struct state_link *link = &state_links[index];

		for (uint32_t record = 0; record < link->count; record++)
		{
			uint8_t *place = s32_state_place(link_offset(link, record));

			if (link->shared)
				link_compose(link, record, place);
			else
				link_bytes(link, record, place);
		}
	}
}

void s32_state_links_from_halfwords(void)
{
	links_in_halfwords = 0;
	for (uint32_t index = 0; index < sizeof state_links / sizeof state_links[0]; index++)
	{
		const struct state_link *link = &state_links[index];

		for (uint32_t record = 0; record < link->count; record++)
		{
			const uint8_t *place = s32_state_place(link_offset(link, record));

			if (link->shared && !link_noted(link, record))
				continue;
			link_take(link, record, place);
			if (link->shared)
				link_note_taken(link, record, place);
		}
	}
}

/* A byte written into the image from outside the game (a script's poke), 'offset' its place in the work RAM in the
   host's order: in a link's place, the value there with that byte changed, and the pointers of that place from it, and
   1; 0 and nothing written anywhere else (the caller writes it as any byte). */
int s32_state_poke(uint32_t offset, uint8_t value)
{
	int found = 0;

	for (uint32_t index = 0; index < sizeof state_links / sizeof state_links[0]; index++)
	{
		const struct state_link *link = &state_links[index];
		const uint32_t into = offset - link->original;
		const uint32_t record = link->stride ? into / link->stride : 0u;
		const uint32_t byte = into - record * link->stride;

		if (offset >= link->original && record < link->count && byte < link->bytes)
		{
			uint8_t *place = s32_state_place(link_offset(link, record));

			if (link->shared)
				link_compose(link, record, place);
			else if (!links_in_halfwords)
				link_bytes(link, record, place);
			place[byte] = value;
			link_take(link, record, place);
			if (link->shared)
				link_note_taken(link, record, place);
			found = 1;
		}
	}
	return found;
}
"""


LAST = {}    # (the state's new layout, for state_owners.py)


def literals(texts):
    """A compound literal of a structure of the state, in the texts changed in place: a local of the statement's own,
    set name by name. (Its designated names may lie in different members of the structure's union in the new layout,
    where each would clear the ones before it.) Returns how many."""
    count = 0
    pattern = re.compile(r"^(\t+)(.*?)&\(struct (object|player|object_piece)\)\{ ([^{}]*) \}(.*;)$", re.M)

    def local(match):
        nonlocal count
        count += 1
        tab, before, struct, names, after = match.groups()
        values = [re.fullmatch(r"\s*\.([\w.]+) = (.+?)\s*", part) for part in names.split(",")]
        if not all(values) or re.match(r"(?:case\b|default\b|(?:u?int\d+_t|struct \w+) )", before):
            raise SystemExit(f"natural layout: a literal this does not rewrite: {match[0].strip()}")
        lines = [f"{tab}{{", f"{tab}\tstruct {struct} literal = {{0}};", ""]
        lines += [f"{tab}\tliteral.{value[1]} = {value[2]};" for value in values]
        return "\n".join(lines + [f"{tab}\t{before}&literal{after}", f"{tab}}}"])

    for key, text in texts.items():
        texts[key] = pattern.sub(local, text)
        if re.search(r"\(struct (?:object|player|object_piece)\)\s*\{", texts[key]):
            raise SystemExit("natural layout: a literal of a laid structure is left")
    return count


def link_rows(header, layout, state, links):
    """The C table of the links: {original, host, count, stride, host stride, NULL's value, the image's bytes,
    shared}. A link of the state itself has no other use of its bytes: they are written from the pointer. A link of
    a record shares them with other names of the record: they are the pointer's while nothing else wrote them."""
    atoms = {atom["name"]: atom for atom in atoms_of(header, state) if not atom["scope"]}
    rows = []
    for struct, specs in links.items():
        for name, _kind, width, none in map(link_spec, specs):
            if struct == state:
                if name not in atoms:
                    stop(f"struct {state} has no link {name}")
                rows.append(f"\t{{ 0x{atoms[name]['at']:X}u, offsetof(struct {state}, {name}_pointer), 1u, 0u, 0u, "
                            f"0x{none:X}u, {width}u, 0u }},")
                continue
            # (a family's own name too: its families must agree on the place)
            inside = {}
            for atom in sorted(atoms_of(header, struct), key=lambda atom: bool(atom["scope"])):
                if atom["name"] not in inside:
                    inside[atom["name"]] = atom
                elif inside[atom["name"]]["at"] != atom["at"] and atom["name"] in {link_spec(spec)[0] for spec in specs}:
                    stop(f"struct {struct}: the link {atom['name']} is at two places")
            if name not in inside:
                stop(f"struct {struct} has no link {name}")
            for array in atoms.values():
                if array["type"] and array["type"].split()[-1] == struct:
                    stride = header.type_size(array["type"])
                    host = layout[state].place(array["at"], array["size"])
                    rows.append(f"\t{{ 0x{array['at'] + inside[name]['at']:X}u, 0x{host:X}u + "
                                f"offsetof(struct {struct}, {name}_pointer), 0x{array['size'] // stride:X}u, "
                                f"0x{stride:X}u, sizeof(struct {struct}), 0x{none:X}u, {width}u, 1u }},")
    return ["static const struct state_link state_links[] =", "{", *rows, "};", ""]


def hook_world(proj):
    """Into the projection's world_project and world_unproject, the links put in their halfwords and read back."""
    for name, call in (("world_project", "s32_state_links_to_halfwords"),
                       ("world_unproject", "s32_state_links_from_halfwords")):
        start = proj.index(f"void {name}(void)")
        end = proj.index("}", start)
        proj[end:end] = [f"#if {SETTING}", f"\tvoid {call}(void);", "", f"\t{call}();", "#endif"]


def apply(out_dir, structs, state, pieces, overlays, same=(), rigid={}, composites=(), reports_dir=None, links={}, apart={}):
    """Writes natural_STRUCT.h beside ram.h, which includes each in its structure's place under the setting, and gives
    the C lines projection.c gets: the tables and the functions. 'structs': in the order of their arrays (a record
    before the structure that holds it); 'pieces': {record: structure it is the start of}; 'apart': {structure: members with a
    member of
    their own} (memory.CODE_STATE_APART), the structures of 'same' with it."""
    path = out_dir / "ram.h"
    text = path.read_text(encoding="ascii")
    orders = {"big": host_order.Header(ORDERS.sub(lambda match: match[1], text)),
              "little": host_order.Header(ORDERS.sub(lambda match: match[2], text))}
    sized = {8: {}, 4: {}}
    for pointer, (order, header) in ((pointer, pair) for pointer in sized for pair in orders.items()):
        done = sized[pointer][order] = {}
        records = [name for name in structs if name != state]
        sizes = {name: header.type_size(f"struct {name}") for name in records}
        holds = {name: [] for name in records}
        # the structures of 'same' are read as one another: each holds the others' names, below the smallest's size
        for name in same:
            limit = min(sizes[other] for other in same)
            for other in same:
                if other != name:
                    holds[name] += [held(atom, atom["at"], atom["size"]) for atom in atoms_of(header, other)
                                    if atom["at"] + atom["size"] <= limit]
        # ranges of a record the profile keeps in one piece: {structure: ((offset, length), ...)}
        for name, ranges in rigid.items():
            holds[name] += [held(None, at, length) for at, length in ranges]
        # the views of the state: in the records of its arrays, and in the state itself
        beside, arrays = [], []
        for atom in atoms_of(header, state):
            element = atom["type"].split()[-1] if atom["type"] else None
            if element in records or element in pieces:
                width = header.type_size(atom["type"])
                arrays.append((atom["at"], atom["size"], element, width))
        for offset, length in views(overlays):
            for at, size, element, width in arrays:
                if at <= offset < at + size and element in holds:
                    start = (offset - at) % width
                    holds[element].append(held(None, start, min(length, width - start)))
                    break
            else:
                beside.append(held(None, offset, length))
        own, shared = {}, {}    # {structure: its members of their own}, and where they go: after the structure's bytes
        for struct, members in apart.items():
            found = [atom for atom in atoms_of(header, struct) if atom["name"] in members and not atom["scope"]]
            if len(found) != len(members):
                stop(f"struct {struct}: not every member of CODE_STATE_APART is its own")
            for name in (struct, *same):
                own[name] = sorted(found, key=lambda atom: atom["at"])
                shared[name] = header.type_size(f"struct {struct}")
        for struct in records:
            done[struct] = Struct(header, struct, done, None, holds[struct], own.get(struct, ()),
                                  shared.get(struct, 0))
            if struct in links:
                done[struct].link(links[struct], pointer)
        for struct in pieces:
            done[struct] = Struct(header, struct, done, header.type_size(f"struct {struct}"))
        # (blocks of those, declared as arrays: laid by the compiler from their members)
        for struct in composites:
            done[struct] = Struct(header, struct, done)
        done[state] = Struct(header, state, done, None, beside)
        if state in links:
            done[state].link(links[state], pointer)
        for name in [*same[1:], *pieces]:
            other = done[pieces.get(name, same[0] if same else name)]
            for atom in atoms_of(header, name):
                if atom["at"] + atom["size"] <= min(done[name].original, other.original) \
                        and done[name].place(atom["at"], atom["size"]) != other.place(atom["at"], atom["size"]):
                    stop(f"struct {name} and struct {other.name} part at +{atom['at']:X} ({name_of(atom)})")
    layouts = sized[8]
    report = []
    for struct in [*structs, *pieces]:
        wide, narrow = (["#if defined(__BYTE_ORDER__) && __BYTE_ORDER__ == __ORDER_BIG_ENDIAN__"]
                        + sized[pointer]["big"][struct].declaration() + ["#else"]
                        + sized[pointer]["little"][struct].declaration() + ["#endif"] for pointer in (8, 4))
        lines = [HEAD.format(file=f"natural_{struct}.h", struct=struct, setting=SETTING)] + TYPES + \
            by_pointer_size(wide, narrow) + ["#pragma pack(pop)", ""]
        (out_dir / f"natural_{struct}.h").write_text("\n".join(lines), encoding="ascii")
        opening = re.search(rf"^struct {struct}\s*\n\{{", text, re.M)
        start = opening.start()
        before = "#if defined(__BYTE_ORDER__) && __BYTE_ORDER__ == __ORDER_BIG_ENDIAN__\n"
        if text[:start].endswith(before):
            start -= len(before)
            end = text.index("\n#endif", text.index("\n#else", start)) + len("\n#endif\n")
        else:
            end = text.index(";", host_order.closing(text, opening.end() - 1)) + 2
        while text.startswith("_Static_assert(", end):
            end = text.index("\n", end) + 1
        text = text[:start] + f"#if {SETTING}\n#include \"natural_{struct}.h\"\n#else\n" + text[start:end] + \
            "#endif\n" + text[end:]
        little = layouts["little"][struct]
        report.append(f"struct {struct}: 0x{little.original:X} -> 0x{little.size:X}, {len(little.windows)} windows, "
                      f"{len(little.misaligned)} names misaligned")
        report += [f"    +{at:X} u{width * 8} {name}" for at, width, name in little.misaligned]
    # (the asserts of the board's sizes and places that stand apart from their structure)
    text = re.sub(rf"^_Static_assert\((?:sizeof|offsetof)\(struct (?:{'|'.join([*structs, *pieces, *composites])})\b.*\n",
                  lambda match: f"#if !{SETTING}\n{match[0]}#endif\n", text, flags=re.M)
    path.write_text(text, encoding="ascii")
    if reports_dir is not None:
        (reports_dir / "natural_layout.txt").write_text("\n".join(report) + "\n", encoding="ascii")
    print("natural:    " + "; ".join(line for line in report if line.startswith("struct")))
    out = ["", f"#if {SETTING}", "/* the work RAM's image from the state laid out for aligned access, and back */",
           *CODE.split("\n")]
    tables = {}
    for pointer, layouts in sized.items():
        found = tables[pointer] = ["#if defined(__BYTE_ORDER__) && __BYTE_ORDER__ == __ORDER_BIG_ENDIAN__"]
        for order in ("big", "little"):
            for struct in [*(name for name in structs if name != state), *pieces, *composites, state]:
                found += layouts[order][struct].table("")
            found.append("#else" if order == "big" else "#endif")
    out += by_pointer_size(tables[8], tables[4])
    LAST.update(state=sized[8]["little"][state])
    functions = FUNCTIONS
    if links:
        functions = functions.replace("\nvoid s32_state_store(void)\n", LINK_FUNCTIONS + "\nvoid s32_state_store(void)\n")
        functions = functions.replace("\t          (uint8_t *)&natural_state, 1);\n}",
                                      "\t          (uint8_t *)&natural_state, 1);\n\tstore_links();\n}")
        functions = functions.replace("\t          (uint8_t *)&natural_state, 0);\n}",
                                      "\t          (uint8_t *)&natural_state, 0);\n\tload_links();\n}")
        out += ["struct state_link", "{", "\tuint32_t original, host, count, stride, host_stride, none;",
                "\tuint8_t bytes, shared;", "};"]
        # (the little-endian and big-endian structures hold the same names at the same places of the original)
        out += by_pointer_size(*(link_rows(orders["little"], sized[pointer]["little"], state, links)
                                 for pointer in (8, 4)))
    return out + functions.replace("@STATE@", state).split("\n") + ["#endif", ""]
