/**
 *    Name:        apack.h
 *    Description: a game's assets as one file, the pack: the board's regions, what a load gave of each (its spans),
 *                 the pack written from that and loaded in its place, and the same load straight from the player's
 *                 ROM set through the game's layout
 *    Version:     0.1.0
 *    Created:     10-12-2026
 *    Modified:    10-12-2026
 *    Author:      Sebastian Toyos
 *
 *    license:BSD-3-Clause
 *    For the devices, which take no assets folder (the Switch's romfs, Android's APK, the Anbernic's folder): the
 *    pack is made on the player's computer, from the player's ROM set or assets, and never shared. Nothing here is
 *    a game's: a game gives its regions (apack_game), its pack's mark and its layout, and says where the bytes of
 *    each span come from.
 *    A load (the folder's, the pack's, the ROM set's) begins (the memories cleared, what was given before
 *    forgotten), gives its bytes a stretch at a time (apack_give) and ends (apack_end). A region is a memory (the
 *    stretches given, merged: apack_loaded_spans) or pieces (each give kept as a piece, by the place the program
 *    knows it by: apack_piece_at). So all three leave the same state when they give the same bytes at the same
 *    places. The layout (a build's assets_layout.c, apack_tool.h writes it) is those spans of a folder's load:
 *    places and lengths, no byte of the ROM.
 *    The pack (little endian, its parts 4-byte aligned): the game's mark (4 bytes), u32 the pack's format, u32 the
 *    version (apack_version: the layout's spans and the game's own part, apack_game.version_more), then each region in
 *    the game's order: u32 the count of its spans, each span's place and length (u32 each), and the spans' bytes
 *    one after another (then zeros to the next 4). A pack of another version is refused: its build reads other
 *    places.
 */
#ifndef APACK_H
#define APACK_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

#define APACK_REGIONS_MOST  16
#define APACK_PROBLEM_SIZE  512

/* A stretch of a region: its first byte's place and its length */
typedef struct
{
	uint32_t place, length;
} apack_span;

/* Where a region's bytes go: 'memory', the region's size, and 'given', the same size or NULL: a 1 at every byte a
   load gives. A region kept as pieces may have no memory (NULL); a memory region needs it */
typedef struct
{
	uint8_t *memory;
	uint8_t *given;
} apack_memory;

typedef enum
{
	APACK_MEMORY,               /* a memory of the board: the stretches given, merged */
	APACK_PIECES                /* data kept as the pieces given, by the places the program knows them by */
} apack_kind;

typedef struct
{
	const char *name;           /* "program", "tiles"...: for the messages, and the layout's array names */
	size_t size;
	apack_kind kind;
	const char *about;          /* what its spans are: the comment above them in the layout's file */
} apack_region;

/* A region's spans in a layout, as apack_loaded_spans gives them after a load of the assets folder */
typedef struct
{
	const apack_span *spans;
	uint32_t count;
} apack_layout_region;

/* What a game says of its assets */
typedef struct
{
	const char *magic;                          /* the pack's first 4 bytes, the game's own */
	int regions;                                /* how many (1 to APACK_REGIONS_MOST) */
	const apack_region *region;                 /* each one, in the pack's order */
	const apack_layout_region *layout;          /* the build's layout (assets_layout.c), one per region */
	uint32_t (*version_more)(uint32_t hash);    /* the game's own part of the version (the places its C reads
	                                               tables by), or NULL */
	const char *check_tool;                     /* the game's check, for the messages ("..._assets_check") */
} apack_game;

/* A piece of a region kept as pieces */
typedef struct
{
	uint32_t place, length;
	uint8_t *data;
} apack_piece;

/* What a region's load gave (private) */
typedef struct
{
	apack_piece *pieces;                        /* a region of pieces: in the order of their places */
	size_t pieces_count, pieces_capacity;
	apack_span *spans;                          /* the spans, in order and (a memory's) apart */
	size_t count, capacity;
	size_t last;                                /* the piece last found */
} apack_list;

/* The state of the last load: a game declares one, zeroed (static) */
typedef struct
{
	const apack_game *game;
	apack_memory into[APACK_REGIONS_MOST];
	apack_list list[APACK_REGIONS_MOST];
	int loaded;                                 /* the last load is over, and gave all it had to */
	char problem[APACK_PROBLEM_SIZE];
} apack_load;

/* The FNV-1a that the version is made of (apack_game.version_more adds to it with these) */
uint32_t apack_hash(uint32_t hash, const void *bytes, size_t size);
uint32_t apack_hash32(uint32_t hash, uint32_t value);

/* ---- a load ---- */

/* A load begins into 'into' (one per region): the memories cleared, what was given forgotten. NULL, or what is wrong
   (a memory region with no memory) */
const char *apack_begin(apack_load *load, const apack_game *game, const apack_memory *into);

/* 'length' bytes of 'data' at 'place' of a region, copied to its memory if it has one (a loader that has written
   them there passes its own bytes) and marked given: 1, or 0 (apack_problem says why) */
int apack_give(apack_load *load, int region, uint32_t place, const uint8_t *data, size_t length);

/* Each stretch of 'mark' (the region's size, a 1 at every byte given) given from 'bytes', the region's size: for a
   loader that writes a region as it reads and marks what it wrote. 1, or 0 */
int apack_give_marked(apack_load *load, int region, const uint8_t *bytes, const uint8_t *mark);

/* The load is over: NULL, or what is wrong with what it gave (two pieces at one place) */
const char *apack_end(apack_load *load);

/* What the last thing that failed said */
const char *apack_problem(const apack_load *load);

/* What the last load gave of a region (none until one has ended well): a memory's stretches, in order and apart; the
   pieces, in order. 'spans' points to the list, until the next load */
size_t apack_loaded_spans(const apack_load *load, int region, const apack_span **spans);

/* The byte of a region of pieces at 'place' (its piece from there on), or NULL where no piece is; 'left', if not
   NULL, the bytes of that piece from there on (a record read whole is within them) */
const uint8_t *apack_piece_at(apack_load *load, int region, uint32_t place, uint32_t *left);

/* ---- the pack ---- */

/* The version of a build's assets: the layout's spans and the game's own part */
uint32_t apack_version(const apack_game *game);

/* The bytes of span 'index' of a region of the layout, from wherever a pack is made of (NULL: they are not there) */
typedef const uint8_t *(*apack_source)(void *context, int region, size_t index, const apack_span *span);

/* The pack of the layout's spans, their bytes from 'source', in memory (the caller frees it), its size in 'size':
   NULL, or 'problem' says why */
uint8_t *apack_pack_make(const apack_game *game, apack_source source, void *context, size_t *size, char *problem,
	size_t problem_size);

/* The pack of what the last load gave, written to 'path' (the memories it filled still holding it): NULL, or what
   failed (a load of another layout than the build's is not written) */
const char *apack_pack_write(apack_load *load, const char *path);

/* Whether 'path' is a file that starts as the game's pack does */
int apack_is_pack(const apack_game *game, const char *path);

/* A pack into 'into': already read whole (a device's own assets, which are no files), or from a file. All of it is
   checked before anything is given. NULL, or what failed */
const char *apack_pack_load_bytes(apack_load *load, const apack_game *game, const uint8_t *bytes, size_t size,
	const apack_memory *into);
const char *apack_pack_load(apack_load *load, const apack_game *game, const char *path, const apack_memory *into);

/* ---- the ROM set through the layout ---- */

/* The player's ROM set, which the game has read into 'rom' (each region as the board has it), loaded into 'into'
   through the build's layout: only what the layout's spans cover is given, as the assets folder gives it, and the
   regions of 'rom' that are not 'into''s memories are cleared. NULL, or what failed */
const char *apack_rom_load(apack_load *load, const apack_game *game, uint8_t *const *rom, const apack_memory *into);

#ifdef __cplusplus
}
#endif

#endif
