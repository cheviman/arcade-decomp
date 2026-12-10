/**
 *    Name:        apack.c
 *    Description: a game's assets as one file, the pack (apack.h): what a load gave, the pack written and loaded, and
 *                 the load from the player's ROM set through the layout
 *    Version:     0.1.0
 *    Created:     10-12-2026
 *    Modified:    10-12-2026
 *    Author:      Sebastian Toyos
 *
 *    license:BSD-3-Clause
 */
#include "apack.h"

#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define PACK_FORMAT     1u
#define PACK_HEADER     12u

/* ---- bytes ---- */

static size_t aligned(size_t size)
{
	return size + (4u - size % 4u) % 4u;
}

static void put32(uint8_t *at, uint32_t value)
{
	at[0] = (uint8_t)value;
	at[1] = (uint8_t)(value >> 8);
	at[2] = (uint8_t)(value >> 16);
	at[3] = (uint8_t)(value >> 24);
}

static uint32_t get32(const uint8_t *at)
{
	return at[0] | (uint32_t)at[1] << 8 | (uint32_t)at[2] << 16 | (uint32_t)at[3] << 24;
}

uint32_t apack_hash(uint32_t hash, const void *bytes, size_t size)
{
	const uint8_t *byte = bytes;

	for (size_t index = 0; index < size; index++)
		hash = (hash ^ byte[index]) * 16777619u;
	return hash;
}

uint32_t apack_hash32(uint32_t hash, uint32_t value)
{
	uint8_t bytes[4];

	put32(bytes, value);
	return apack_hash(hash, bytes, 4);
}

/* ---- a load ---- */

static int fail(apack_load *load, const char *format, ...)
{
	va_list arguments;

	va_start(arguments, format);
	vsnprintf(load->problem, sizeof(load->problem), format, arguments);
	va_end(arguments);
	return 0;
}

const char *apack_problem(const apack_load *load)
{
	return load->problem;
}

static void *grow(void *list, size_t *capacity, size_t needed, size_t unit)
{
	void *grown;

	if (needed <= *capacity)
		return list;
	grown = realloc(list, (needed * 2 + 16) * unit);
	if (grown)
		*capacity = needed * 2 + 16;
	return grown;
}

static void forget(apack_load *load)
{
	for (int region = 0; region < APACK_REGIONS_MOST; region++)
	{
		apack_list *list = &load->list[region];

		for (size_t index = 0; index < list->pieces_count; index++)
			free(list->pieces[index].data);
		free(list->pieces);
		free(list->spans);
		memset(list, 0, sizeof(*list));
	}
	load->loaded = 0;
}

static int add_span(apack_load *load, apack_list *list, uint32_t place, uint32_t length)
{
	apack_span *spans = grow(list->spans, &list->capacity, list->count + 1, sizeof(apack_span));

	if (!spans)
		return fail(load, "no memory for the assets' spans");
	list->spans = spans;
	list->spans[list->count].place = place;
	list->spans[list->count++].length = length;
	return 1;
}

static int add_piece(apack_load *load, apack_list *list, uint32_t place, const uint8_t *data, size_t length)
{
	apack_piece *pieces = grow(list->pieces, &list->pieces_capacity, list->pieces_count + 1, sizeof(apack_piece));
	apack_piece *added;

	if (!pieces)
		return fail(load, "no memory for the programs' data");
	list->pieces = pieces;
	added = &list->pieces[list->pieces_count];
	added->place = place;
	added->length = (uint32_t)length;
	if (!(added->data = malloc(length)))
		return fail(load, "no memory for the programs' data");
	memcpy(added->data, data, length);
	list->pieces_count++;
	return 1;
}

static int game_problem(apack_load *load, const apack_game *game)
{
	if (game->regions >= 1 && game->regions <= APACK_REGIONS_MOST)
		return 0;
	fail(load, "a game of %d regions", game->regions);
	return 1;
}

/* Whether the build has a layout to make or read a pack by: else 'problem' says how to write it */
static int has_layout(const apack_game *game, char *problem, size_t problem_size)
{
	for (int region = 0; region < game->regions; region++)
		if (game->layout[region].count)
			return 1;
	snprintf(problem, problem_size, "this build has no assets layout (assets_layout.c): it is to be written from the "
		"assets folder (%s --write-layout) and the game built again", game->check_tool);
	return 0;
}

const char *apack_begin(apack_load *load, const apack_game *game, const apack_memory *into)
{
	forget(load);
	load->problem[0] = 0;
	load->game = game;
	if (game_problem(load, game))
		return load->problem;
	for (int region = 0; region < game->regions; region++)
		if (!into[region].memory && game->region[region].kind == APACK_MEMORY)
		{
			fail(load, "the %s region has no memory to load into", game->region[region].name);
			return load->problem;
		}
	for (int region = 0; region < game->regions; region++)
	{
		load->into[region] = into[region];
		if (into[region].memory)
			memset(into[region].memory, 0, game->region[region].size);
		if (into[region].given)
			memset(into[region].given, 0, game->region[region].size);
	}
	return NULL;
}

int apack_give(apack_load *load, int region, uint32_t place, const uint8_t *data, size_t length)
{
	const apack_region *of;
	apack_list *list;

	if (!load->game || region < 0 || region >= load->game->regions)
		return fail(load, "no such region");
	of = &load->game->region[region];
	list = &load->list[region];
	if (place > of->size || length > of->size - place)
		return fail(load, "a piece past the %s region's end (%X)", of->name, (unsigned)place);
	if (!length)
		return 1;
	if (of->kind == APACK_PIECES)
	{
		if (!add_piece(load, list, place, data, length))
			return 0;
	}
	else if (!add_span(load, list, place, (uint32_t)length))
		return 0;
	/* (the loader that wrote the bytes into the memory already passes them from there) */
	if (load->into[region].memory && load->into[region].memory + place != data)
		memmove(load->into[region].memory + place, data, length);
	if (load->into[region].given)
		memset(load->into[region].given + place, 1, length);
	return 1;
}

int apack_give_marked(apack_load *load, int region, const uint8_t *bytes, const uint8_t *mark)
{
	size_t size;

	if (!load->game || region < 0 || region >= load->game->regions)
		return fail(load, "no such region");
	size = load->game->region[region].size;
	for (size_t at = 0; at < size;)
	{
		size_t end;

		if (!mark[at])
		{
			at++;
			continue;
		}
		for (end = at + 1; end < size && mark[end]; end++)
			;
		if (!apack_give(load, region, (uint32_t)at, bytes + at, end - at))
			return 0;
		at = end;
	}
	return 1;
}

static int by_piece_place(const void *first, const void *second)
{
	const uint32_t a = ((const apack_piece *)first)->place, b = ((const apack_piece *)second)->place;

	return a < b ? -1 : a > b;
}

static int by_span_place(const void *first, const void *second)
{
	const apack_span *a = first, *b = second;

	return a->place < b->place ? -1 : a->place > b->place ? 1 : a->length < b->length ? -1 : a->length > b->length;
}

/* A region's pieces in the order of their places, none over another, and its spans theirs; a memory's spans in order,
   those that meet or touch made one */
static int settle(apack_load *load, int region)
{
	const apack_region *of = &load->game->region[region];
	apack_list *list = &load->list[region];

	if (of->kind == APACK_PIECES)
	{
		qsort(list->pieces, list->pieces_count, sizeof(apack_piece), by_piece_place);
		list->count = 0;
		for (size_t index = 0; index < list->pieces_count; index++)
		{
			const apack_piece *piece = &list->pieces[index];

			if (index && piece[-1].place + piece[-1].length > piece->place)
				return fail(load, "%s: two pieces at %05X", of->name, (unsigned)piece->place);
			if (!add_span(load, list, piece->place, piece->length))
				return 0;
		}
	}
	else if (list->count)
	{
		size_t settled = 0;

		qsort(list->spans, list->count, sizeof(apack_span), by_span_place);
		for (size_t index = 1; index < list->count; index++)
		{
			apack_span *last = &list->spans[settled];
			const uint32_t end = last->place + last->length;

			if (list->spans[index].place <= end)
			{
				if (list->spans[index].place + list->spans[index].length > end)
					last->length = list->spans[index].place + list->spans[index].length - last->place;
			}
			else
				list->spans[++settled] = list->spans[index];
		}
		list->count = settled + 1;
	}
	return 1;
}

const char *apack_end(apack_load *load)
{
	if (!load->game)
	{
		fail(load, "no load has begun");
		return load->problem;
	}
	for (int region = 0; region < load->game->regions; region++)
		if (!settle(load, region))
			return load->problem;
	load->loaded = 1;
	return NULL;
}

size_t apack_loaded_spans(const apack_load *load, int region, const apack_span **spans)
{
	if (!load->loaded || region < 0 || region >= load->game->regions)
	{
		*spans = NULL;
		return 0;
	}
	*spans = load->list[region].spans;
	return load->list[region].count;
}

const uint8_t *apack_piece_at(apack_load *load, int region, uint32_t place, uint32_t *left)
{
	apack_list *list;
	const apack_piece *found;
	size_t low = 0, high;

	if (!load->loaded || region < 0 || region >= load->game->regions)
		return NULL;
	list = &load->list[region];
	/* (the last one found is looked at first: what reads the data reads it in order) */
	if (list->last >= list->pieces_count || place - list->pieces[list->last].place >= list->pieces[list->last].length)
	{
		for (high = list->pieces_count; low < high;)
		{
			const size_t middle = low + (high - low) / 2u;

			if (list->pieces[middle].place <= place)
				low = middle + 1u;
			else
				high = middle;
		}
		if (low == 0 || place - list->pieces[low - 1].place >= list->pieces[low - 1].length)
			return NULL;
		list->last = low - 1;
	}
	found = &list->pieces[list->last];
	if (left)
		*left = found->length - (place - found->place);
	return found->data + (place - found->place);
}

/* ---- the version ---- */

uint32_t apack_version(const apack_game *game)
{
	uint32_t hash = 2166136261u;

	for (int region = 0; region < game->regions; region++)
	{
		hash = apack_hash32(hash, game->layout[region].count);
		for (uint32_t index = 0; index < game->layout[region].count; index++)
			hash = apack_hash32(apack_hash32(hash, game->layout[region].spans[index].place),
				game->layout[region].spans[index].length);
	}
	return game->version_more ? game->version_more(hash) : hash;
}

/* ---- the pack written ---- */

uint8_t *apack_pack_make(const apack_game *game, apack_source source, void *context, size_t *size, char *problem,
	size_t problem_size)
{
	size_t total = PACK_HEADER, at = PACK_HEADER;
	uint8_t *pack;

	if (!has_layout(game, problem, problem_size))
		return NULL;
	for (int region = 0; region < game->regions; region++)
	{
		size_t bytes = 0;

		for (uint32_t index = 0; index < game->layout[region].count; index++)
		{
			const apack_span *span = &game->layout[region].spans[index];

			if (span->place > game->region[region].size || span->length > game->region[region].size - span->place)
			{
				snprintf(problem, problem_size, "the assets' layout is past the %s region's end (%X)",
					game->region[region].name, (unsigned)span->place);
				return NULL;
			}
			bytes += span->length;
		}
		total += 4u + 8u * game->layout[region].count + aligned(bytes);
	}
	/* (calloc's: the padding is 0) */
	if (!(pack = calloc(total, 1)))
	{
		snprintf(problem, problem_size, "no memory for the assets pack");
		return NULL;
	}
	memcpy(pack, game->magic, 4);
	put32(pack + 4, PACK_FORMAT);
	put32(pack + 8, apack_version(game));
	for (int region = 0; region < game->regions; region++)
	{
		const apack_layout_region *layout = &game->layout[region];

		put32(pack + at, layout->count);
		at += 4;
		for (uint32_t index = 0; index < layout->count; index++, at += 8)
		{
			put32(pack + at, layout->spans[index].place);
			put32(pack + at + 4, layout->spans[index].length);
		}
		for (uint32_t index = 0; index < layout->count; index++)
		{
			const uint8_t *bytes = source(context, region, index, &layout->spans[index]);

			if (!bytes)
			{
				snprintf(problem, problem_size, "the %s region's bytes at %X are not there to pack",
					game->region[region].name, (unsigned)layout->spans[index].place);
				free(pack);
				return NULL;
			}
			memcpy(pack + at, bytes, layout->spans[index].length);
			at += layout->spans[index].length;
		}
		at = aligned(at);
	}
	*size = total;
	return pack;
}

/* The loaded bytes of a span: a pieces region's piece, or where the load put them in its memory */
static const uint8_t *loaded_bytes(void *context, int region, size_t index, const apack_span *span)
{
	const apack_load *load = context;

	if (load->game->region[region].kind == APACK_PIECES)
		return load->list[region].pieces[index].data;
	return load->into[region].memory ? load->into[region].memory + span->place : NULL;
}

/* Whether the last load gave the layout's spans: 1, or 0 and why */
static int loaded_is_layout(apack_load *load)
{
	const apack_game *game = load->game;

	if (!load->loaded)
		return fail(load, "no assets have been loaded to pack");
	for (int region = 0; region < game->regions; region++)
	{
		const apack_layout_region *layout = &game->layout[region];
		const apack_list *list = &load->list[region];

		if (list->count != layout->count
			|| (list->count && memcmp(list->spans, layout->spans, list->count * sizeof(apack_span))))
			return fail(load, "the assets loaded do not have this build's layout (their %s region differs): the layout "
				"(assets_layout.c) is to be written again from them (%s --write-layout) and the game built again",
				game->region[region].name, game->check_tool);
	}
	return 1;
}

const char *apack_pack_write(apack_load *load, const char *path)
{
	uint8_t *pack;
	size_t size = 0;
	FILE *output;
	int written;

	if (!load->game)
	{
		fail(load, "no assets have been loaded to pack");
		return load->problem;
	}
	if (!loaded_is_layout(load))
		return load->problem;
	if (!(pack = apack_pack_make(load->game, loaded_bytes, load, &size, load->problem, sizeof(load->problem))))
		return load->problem;
	if (!(output = fopen(path, "wb")))
	{
		free(pack);
		return "the assets pack cannot be written";
	}
	written = fwrite(pack, 1, size, output) == size;
	free(pack);
	if (fclose(output) != 0 || !written)
	{
		remove(path);
		return "the assets pack cannot be written";
	}
	return NULL;
}

/* ---- the pack loaded ---- */

int apack_is_pack(const apack_game *game, const char *path)
{
	FILE *input = fopen(path, "rb");
	char magic[4];
	int is_pack;

	if (!input)
		return 0;
	is_pack = fread(magic, 1, 4, input) == 4 && !memcmp(magic, game->magic, 4);
	fclose(input);
	return is_pack;
}

const char *apack_pack_load_bytes(apack_load *load, const apack_game *game, const uint8_t *bytes, size_t size,
	const apack_memory *into)
{
	const uint8_t *data[APACK_REGIONS_MOST];
	size_t at = PACK_HEADER;
	const char *problem;

	load->loaded = 0;
	if (game_problem(load, game))
		return load->problem;
	if (!has_layout(game, load->problem, sizeof(load->problem)))
		return load->problem;
	if (size < PACK_HEADER || memcmp(bytes, game->magic, 4))
		return "the file is not an assets pack";
	if (get32(bytes + 4) != PACK_FORMAT)
	{
		fail(load, "the assets pack is of another format (%u; this game reads %u): it is to be made again",
			(unsigned)get32(bytes + 4), PACK_FORMAT);
		return load->problem;
	}
	if (get32(bytes + 8) != apack_version(game))
	{
		fail(load, "the assets pack is of another version of the game (%08X; this one reads %08X): it is to be made "
			"again from the ROM set", (unsigned)get32(bytes + 8), (unsigned)apack_version(game));
		return load->problem;
	}
	/* (all of it checked before anything is given) */
	for (int region = 0; region < game->regions; region++)
	{
		const apack_layout_region *layout = &game->layout[region];
		size_t length = 0;

		if (size - at < 4u || get32(bytes + at) != layout->count || (size - at - 4u) / 8u < layout->count)
			return "the assets pack does not hold this game's layout";
		at += 4;
		for (uint32_t index = 0; index < layout->count; index++, at += 8)
		{
			if (get32(bytes + at) != layout->spans[index].place || get32(bytes + at + 4) != layout->spans[index].length)
				return "the assets pack does not hold this game's layout";
			length += layout->spans[index].length;
		}
		if (size - at < aligned(length))
			return "the assets pack is cut short";
		data[region] = bytes + at;
		at += aligned(length);
	}
	if (at != size)
		return "the assets pack holds more than this game's layout";
	if ((problem = apack_begin(load, game, into)) != NULL)
		return problem;
	for (int region = 0; region < game->regions; region++)
	{
		const uint8_t *from = data[region];

		for (uint32_t index = 0; index < game->layout[region].count; index++)
		{
			const apack_span *span = &game->layout[region].spans[index];

			if (!apack_give(load, region, span->place, from, span->length))
				return load->problem;
			from += span->length;
		}
	}
	return apack_end(load);
}

const char *apack_pack_load(apack_load *load, const apack_game *game, const char *path, const apack_memory *into)
{
	FILE *input = fopen(path, "rb");
	uint8_t *bytes = NULL;
	const char *problem;
	long size = 0;

	load->loaded = 0;
	if (!input)
		return "the assets pack cannot be read";
	if (fseek(input, 0, SEEK_END) != 0 || (size = ftell(input)) <= 0 || fseek(input, 0, SEEK_SET) != 0
		|| !(bytes = malloc((size_t)size)) || fread(bytes, 1, (size_t)size, input) != (size_t)size)
	{
		fclose(input);
		free(bytes);
		return "the assets pack cannot be read";
	}
	fclose(input);
	problem = apack_pack_load_bytes(load, game, bytes, (size_t)size, into);
	free(bytes);
	return problem;
}

/* ---- the ROM set through the layout ---- */

static const uint8_t *rom_bytes(void *context, int region, size_t index, const apack_span *span)
{
	(void)index;
	return ((uint8_t *const *)context)[region] + span->place;
}

const char *apack_rom_load(apack_load *load, const apack_game *game, uint8_t *const *rom, const apack_memory *into)
{
	const char *problem;
	uint8_t *pack;
	size_t size = 0;

	load->loaded = 0;
	if (game_problem(load, game))
		return load->problem;
	/* (the bytes into a pack before anything is cleared: the memories 'into' may be the ROM's regions themselves) */
	pack = apack_pack_make(game, rom_bytes, (void *)rom, &size, load->problem, sizeof(load->problem));
	/* (the set's regions keep no more than the assets give: the load clears and fills those it loads into, and the
	   others are cleared here) */
	for (int region = 0; region < game->regions; region++)
	{
		int loaded_into = 0;

		for (int other = 0; other < game->regions; other++)
			loaded_into |= into[other].memory == rom[region];
		if (!loaded_into)
			memset(rom[region], 0, game->region[region].size);
	}
	if (!pack)
		return load->problem;
	problem = apack_pack_load_bytes(load, game, pack, size, into);
	free(pack);
	return problem;
}
