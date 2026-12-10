/**
 *    Name:        apack_tool.c
 *    Description: the development side of the assets pack (apack.h): the layout's file written, two packs compared,
 *                 and the games' check program
 *    Version:     0.1.0
 *    Created:     10-12-2026
 *    Modified:    10-12-2026
 *    Author:      Sebastian Toyos
 *
 *    license:BSD-3-Clause
 *    Usage: NAME [--assets FOLDER] [--rom ROM_SET] [--out FOLDER]
 *           NAME --write-layout [--assets FOLDER] [FILE]
 *
 *    The check loads the assets folder (--assets, assets/ by default) as the game loads it and writes its pack
 *    (OUT/assets_folder.assets; --out, build/ by default); loads that pack back and writes it again
 *    (OUT/assets_again.assets); loads the ROM set (--rom, rom/NAME.zip by default) through the layout and writes its
 *    pack (OUT/assets_rom.assets); and compares the three byte for byte, saying where the first difference is (the
 *    region, and the place in it). 0 when the three are the same.
 *    --write-layout loads the folder and writes the layout's file (runtime/src/assets_layout.c, or FILE) from what
 *    the load gave (apack_loaded_spans): places and lengths alone, no byte of the ROM. The file is written only when
 *    its spans change. A development tool: the game's executables do not carry it.
 */
#include "apack_tool.h"

#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#ifdef _WIN32
#include <direct.h>
#else
#include <sys/stat.h>
#endif

#define PATH_SIZE       1024
#define SPANS_A_LINE    5

static double seconds_since(clock_t started)
{
	return (double)(clock() - started) / CLOCKS_PER_SEC;
}

static unsigned char *read_whole(const char *path, size_t *size)
{
	FILE *file = fopen(path, "rb");
	unsigned char *data = NULL;
	long length = 0;

	if (!file)
		return NULL;
	if (fseek(file, 0, SEEK_END) == 0 && (length = ftell(file)) >= 0 && fseek(file, 0, SEEK_SET) == 0
		&& (data = malloc((size_t)length + 1)) != NULL && fread(data, 1, (size_t)length, file) != (size_t)length)
	{
		free(data);
		data = NULL;
	}
	if (data)
	{
		data[length] = 0;
		*size = (size_t)length;
	}
	fclose(file);
	return data;
}

/* ---- the layout's writer ---- */

typedef struct
{
	char *text;
	size_t size, capacity;
} text_buffer;

static void add(text_buffer *buffer, const char *format, ...)
{
	va_list arguments;
	int length;

	va_start(arguments, format);
	length = vsnprintf(NULL, 0, format, arguments);
	va_end(arguments);
	if (buffer->size + (size_t)length + 1 > buffer->capacity)
	{
		buffer->capacity = (buffer->size + (size_t)length + 1) * 2;
		if (!(buffer->text = realloc(buffer->text, buffer->capacity)))
		{
			fprintf(stderr, "no memory\n");
			exit(2);
		}
	}
	va_start(arguments, format);
	vsnprintf(buffer->text + buffer->size, (size_t)length + 1, format, arguments);
	va_end(arguments);
	buffer->size += (size_t)length;
}

/* The layout's body (all but its header) from what the last load gave */
static void layout_body(text_buffer *body, const apack_load *load, const apack_layout_file *file)
{
	const apack_game *game = load->game;

	add(body, "#include \"%s\"\n", file->include);
	for (int region = 0; region < game->regions; region++)
	{
		const apack_span *spans;
		const size_t count = apack_loaded_spans(load, region, &spans);

		if (!count)
			continue;
		add(body, "\n/* %s: %zu */\nstatic const apack_span %s_spans[] = {\n", game->region[region].about, count,
			game->region[region].name);
		for (size_t index = 0; index < count; index++)
			add(body, "%s{ 0x%06X, %u },%s", index % SPANS_A_LINE ? " " : "\t", (unsigned)spans[index].place,
				(unsigned)spans[index].length,
				index % SPANS_A_LINE == SPANS_A_LINE - 1 || index + 1 == count ? "\n" : "");
		add(body, "};\n");
	}
	add(body, "\nconst apack_layout_region %s = {\n", file->array);
	for (int region = 0; region < game->regions; region++)
	{
		const apack_span *spans;
		const size_t count = apack_loaded_spans(load, region, &spans);

		if (count)
			add(body, "\t{ %s_spans, %zu },\n", game->region[region].name, count);
		else
			add(body, "\t{ NULL, 0 },\n");
	}
	add(body, "};\n");
}

/* The file's body as it is (after its header, without '\r'), or NULL */
static char *written_body(const char *path)
{
	size_t size = 0, kept = 0;
	char *text = (char *)read_whole(path, &size), *body;

	if (!text)
		return NULL;
	for (size_t index = 0; index < size; index++)
		if (text[index] != '\r')
			text[kept++] = text[index];
	text[kept] = 0;
	if (!(body = strstr(text, "\n */\n")))
	{
		free(text);
		return NULL;
	}
	memmove(text, body + 5, strlen(body + 5) + 1);
	return text;
}

int apack_layout_write(const apack_load *load, const apack_layout_file *file, const char *path)
{
	text_buffer body = { NULL, 0, 0 };
	const apack_game *game = load->game;
	char *old, today[16];
	const time_t now = time(NULL);
	FILE *fp;
	int same;

	if (!load->loaded)
	{
		fprintf(stderr, "no assets have been loaded to write the layout from\n");
		return 1;
	}
	layout_body(&body, load, file);
	for (int region = 0; region < game->regions; region++)
	{
		const apack_span *spans;
		const size_t count = apack_loaded_spans(load, region, &spans);
		size_t bytes = 0;

		for (size_t index = 0; index < count; index++)
			bytes += spans[index].length;
		printf("%-8s %6zu spans, %8zu bytes\n", game->region[region].name, count, bytes);
	}
	old = written_body(path);
	same = old && !strcmp(old, body.text);
	free(old);
	if (same)
	{
		printf("%s: as it was\n", path);
		free(body.text);
		return 0;
	}
	strftime(today, sizeof(today), "%d-%m-%Y", localtime(&now));
	if (!(fp = fopen(path, "wb")))
	{
		fprintf(stderr, "%s: cannot be written\n", path);
		free(body.text);
		return 1;
	}
	{
		const char *header = file->header;
		const char *at;

		while ((at = strstr(header, "@TODAY@")) != NULL)
		{
			size_t before = (size_t)(at - header);

			fwrite(header, 1, before, fp);
			fwrite(today, 1, strlen(today), fp);
			header = at + 7;
		}
		fwrite(header, 1, strlen(header), fp);
	}
	fwrite(body.text, 1, body.size, fp);
	same = fclose(fp) == 0;
	free(body.text);
	if (!same)
	{
		fprintf(stderr, "%s: cannot be written\n", path);
		return 1;
	}
	printf("%s: written (build the game again for its version: the one now built is %08X)\n", path,
		(unsigned)apack_version(game));
	return 0;
}

/* ---- the check ---- */

/* Where a byte of a pack is: its header, a region's count, a span's place or length, a byte of a span, padding */
static void describe(const apack_game *game, const unsigned char *pack, size_t size, size_t offset, char *text,
	size_t text_size)
{
	size_t at = 12;

	if (offset < at)
	{
		snprintf(text, text_size, "the header (%s)", offset < 4 ? "magic" : offset < 8 ? "format" : "version");
		return;
	}
	for (int region = 0; region < game->regions && at + 4 <= size; region++)
	{
		const char *name = game->region[region].name;
		const uint32_t count = pack[at] | (uint32_t)pack[at + 1] << 8 | (uint32_t)pack[at + 2] << 16
			| (uint32_t)pack[at + 3] << 24;
		size_t bytes = 0, spans = at + 4, start;

		if (offset < at + 4)
		{
			snprintf(text, text_size, "the %s region's count of spans", name);
			return;
		}
		if (spans + 8u * (size_t)count > size)
			break;
		if (offset < spans + 8u * (size_t)count)
		{
			snprintf(text, text_size, "the %s region's span %zu (its %s)", name, (offset - spans) / 8u,
				(offset - spans) % 8u < 4 ? "place" : "length");
			return;
		}
		start = spans + 8u * (size_t)count;
		for (uint32_t index = 0; index < count; index++)
		{
			const unsigned char *span = pack + spans + 8u * index;
			const uint32_t place = span[0] | (uint32_t)span[1] << 8 | (uint32_t)span[2] << 16
				| (uint32_t)span[3] << 24;
			const uint32_t length = span[4] | (uint32_t)span[5] << 8 | (uint32_t)span[6] << 16
				| (uint32_t)span[7] << 24;

			if (offset < start + bytes + length)
			{
				snprintf(text, text_size, "the %s region's byte at %06X (span %u)", name,
					(unsigned)(place + (offset - start - bytes)), (unsigned)index);
				return;
			}
			bytes += length;
		}
		at = start + bytes + (4u - bytes % 4u) % 4u;
		if (offset < at)
		{
			snprintf(text, text_size, "the %s region's padding", name);
			return;
		}
	}
	snprintf(text, text_size, "past the pack's regions");
}

int apack_same_packs(const apack_game *game, const char *one_path, const char *other_path)
{
	size_t one_size = 0, other_size = 0, at = 0;
	unsigned char *one = read_whole(one_path, &one_size), *other = read_whole(other_path, &other_size);
	int same;

	if (!one || !other)
	{
		printf("  %s cannot be read\n", one ? other_path : one_path);
		free(one);
		free(other);
		return 0;
	}
	while (at < one_size && at < other_size && one[at] == other[at])
		at++;
	same = one_size == other_size && at == one_size;
	if (same)
		printf("  %s = %s: %zu bytes, the same\n", one_path, other_path, one_size);
	else
	{
		char where[256];

		describe(game, one, one_size, at, where, sizeof(where));
		printf("  %s (%zu bytes) and %s (%zu bytes) differ: the first difference at %zu, %s\n", one_path, one_size,
			other_path, other_size, at, where);
	}
	free(one);
	free(other);
	return same;
}

static void make_folder(const char *path)
{
#ifdef _WIN32
	_mkdir(path);
#else
	mkdir(path, 0777);
#endif
}

static int written(const char *what, const char *problem, const char *path, clock_t started)
{
	if (problem)
	{
		fprintf(stderr, "%s: %s\n", what, problem);
		return 0;
	}
	printf("%s: %s, in %.1f s\n", what, path, seconds_since(started));
	return 1;
}

int apack_check_main(int argc, char **argv, const apack_check *check)
{
	const char *folder = check->assets, *rom = check->rom, *out = check->out, *layout = NULL, *problem;
	const apack_game *game = check->game;
	char folder_pack[PATH_SIZE], again_pack[PATH_SIZE], rom_pack[PATH_SIZE];
	int write_layout_mode = 0, same;
	clock_t started;

	for (int index = 1; index < argc; index++)
	{
		const int has_value = index + 1 < argc;

		if (!strcmp(argv[index], "--assets") && has_value)
			folder = argv[++index];
		else if (!strcmp(argv[index], "--rom") && has_value)
			rom = argv[++index];
		else if (!strcmp(argv[index], "--out") && has_value)
			out = argv[++index];
		else if (!strcmp(argv[index], "--write-layout"))
			write_layout_mode = 1;
		else if (write_layout_mode && !layout && argv[index][0] != '-')
			layout = argv[index];
		else
		{
			fprintf(stderr, "Usage: %s [--assets FOLDER] [--rom ROM_SET] [--out FOLDER]\n"
				"       %s --write-layout [--assets FOLDER] [FILE]\n", game->check_tool, game->check_tool);
			return 2;
		}
	}
	if (write_layout_mode)
	{
		problem = check->load_folder(folder, check->into);
		if (problem)
		{
			fprintf(stderr, "The assets in %s cannot be read: %s\n", folder, problem);
			return 1;
		}
		return apack_layout_write(check->load, check->layout, layout ? layout : check->layout_path);
	}
	make_folder(out);
	snprintf(folder_pack, sizeof(folder_pack), "%s/assets_folder.assets", out);
	snprintf(again_pack, sizeof(again_pack), "%s/assets_again.assets", out);
	snprintf(rom_pack, sizeof(rom_pack), "%s/assets_rom.assets", out);
	printf("this build's assets: version %08X\n", (unsigned)apack_version(game));

	started = clock();
	problem = check->load_folder(folder, check->into);
	if (!problem)
		problem = apack_pack_write(check->load, folder_pack);
	if (!written("the folder's pack", problem, folder_pack, started))
		return 1;

	started = clock();
	problem = apack_pack_load(check->load, game, folder_pack, check->into);
	if (!problem)
		problem = apack_pack_write(check->load, again_pack);
	if (!written("the folder's pack loaded and written again", problem, again_pack, started))
		return 1;

	started = clock();
	problem = check->load_rom(rom, check->into);
	if (!problem)
		problem = apack_pack_write(check->load, rom_pack);
	if (!written("the ROM set's pack", problem, rom_pack, started))
		return 1;

	same = apack_same_packs(game, folder_pack, again_pack);
	same &= apack_same_packs(game, folder_pack, rom_pack);
	printf(same ? "the packs are the same\n" : "the packs differ\n");
	return same ? 0 : 1;
}
