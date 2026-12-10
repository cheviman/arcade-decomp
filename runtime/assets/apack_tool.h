/**
 *    Name:        apack_tool.h
 *    Description: the development side of the assets pack (apack.h): the layout's file written, two packs compared,
 *                 and the games' check program
 *    Version:     0.1.0
 *    Created:     10-12-2026
 *    Modified:    10-12-2026
 *    Author:      Sebastian Toyos
 *
 *    license:BSD-3-Clause
 *    A game's check (its ports/headless/assets_check.c) gives apack_check_main its loads and gets this program:
 *      NAME [--assets FOLDER] [--rom ROM_SET] [--out FOLDER]
 *      NAME --write-layout [--assets FOLDER] [FILE]
 *    The check loads the assets folder as the game loads it and writes its pack (OUT/assets_folder.assets); loads
 *    that pack back and writes it again (OUT/assets_again.assets); loads the ROM set through the layout and writes
 *    its pack (OUT/assets_rom.assets); and compares the three byte for byte, saying where the first difference is
 *    (the region, and the place in it). 0 when the three are the same.
 *    --write-layout loads the folder and writes the game's assets_layout.c from what the load gave
 *    (apack_loaded_spans): places and lengths alone, no byte of the ROM. The file is written only when its spans
 *    change. A development tool: the game's executables do not carry it.
 */
#ifndef APACK_TOOL_H
#define APACK_TOOL_H

#include "apack.h"

#ifdef __cplusplus
extern "C" {
#endif

/* What a game's layout file says besides its spans */
typedef struct
{
	const char *header;     /* the file's comment, whole, from its '/' to its closing mark and the line's end, with
	                           "@TODAY@" where the date it is written goes (dd-mm-yyyy) */
	const char *include;    /* the header the file includes: "assets_layout.h" */
	const char *array;      /* the array it defines: "assets_layout[GAME_ASSETS_REGIONS]" */
} apack_layout_file;

/* The layout's file written to 'path' from what the last load gave, a region's spans in 'NAME_spans' (its name
   apack_region.name, "{ NULL, 0 }" where it gave none), only when its spans change: 0, or 1 with why on stderr */
int apack_layout_write(const apack_load *load, const apack_layout_file *file, const char *path);

/* Two packs byte for byte: 1 when they are the same; else 0, saying on stdout where they first differ */
int apack_same_packs(const apack_game *game, const char *one_path, const char *other_path);

/* What a game gives its check */
typedef struct
{
	const apack_game *game;
	apack_load *load;                   /* the game's load, which load_folder and load_rom fill */
	const apack_memory *into;           /* the game's memories, one per region */
	const apack_layout_file *layout;
	const char *layout_path;            /* "runtime/src/assets_layout.c" */
	const char *assets;                 /* the folder by default: "assets" */
	const char *rom;                    /* the ROM set by default: "rom/ssriders.zip" */
	const char *out;                    /* the packs' folder by default: "build" */
	/* the game's loads into 'into': NULL, or what failed */
	const char *(*load_folder)(const char *folder, const apack_memory *into);
	const char *(*load_rom)(const char *source, const apack_memory *into);
} apack_check;

/* The check program (above): its exit status */
int apack_check_main(int argc, char **argv, const apack_check *check);

#ifdef __cplusplus
}
#endif

#endif
