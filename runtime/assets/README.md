# runtime/assets: a game's assets as one file, the pack

A port's first run takes the assets out of the player's ROM set, and its devices (Switch, Android, iOS, Anbernic)
load one file. This folder is that part, shared by the ports: the pack's format, the record of what a load gave (its
spans), the pack written, read and checked, the load straight from the ROM set through the game's layout, the writer of
that layout's file, and the check program. It knows no game: a game gives its regions, its pack's mark, its layout and
where the bytes come from.

The pieces:

| File | What it is |
|---|---|
| `apack.h`, `apack.c` | the load, the pack and the ROM set's load, which a game's runtime links |
| `apack_tool.h`, `apack_tool.c` | the layout's writer, two packs compared, and the check program: for the check only |
| `assets.cmake` | the libraries `arcade_assets` and `arcade_assets_tool` |

## How a game uses it

`include(${CMAKE_SOURCE_DIR}/tools/core/runtime/assets/assets.cmake)`, the game's library links `arcade_assets`, its
check `arcade_assets_tool`. In the game's runtime:

1. **Its regions** (`apack_region`): a name, a size and a kind. `APACK_MEMORY` is a memory of the board (tiles,
   sprites, samples, a program's region kept as an image): the bytes given, as merged stretches. `APACK_PIECES` is
   data kept as the pieces given, by the places the program knows them by (`apack_piece_at`).
2. **Its game** (`apack_game`): the 4-byte mark of its pack, the regions, its layout (`assets_layout.c`),
   `version_more` (hashes the names and places of the tables its C reads, so a build that reads other places refuses
   a pack made for another) and the name of its check, for the messages.
3. **Its folder load**: `apack_begin`, `apack_give` (or `apack_give_marked`, for a loader that writes a region as it
   reads and marks what it wrote), `apack_end`. After it, `apack_loaded_spans` is the layout.
4. **The pack and the ROM set**: `apack_pack_write`, `apack_is_pack`, `apack_pack_load`, `apack_pack_load_bytes` and
   `apack_rom_load` (the game reads its ROM set into its regions first).
5. **Its check** (`ports/headless/assets_check.c`): an `apack_check` for `apack_check_main`, with the folder's and the
   ROM set's loads and the text above the layout's spans (`apack_layout_file`).

The layout's spans are what the folder's load gave; `GAME_assets_check --write-layout` writes them as C, places and
lengths only, no byte of the ROM. Write it again whenever what the assets give changes; the check says when the folder
no longer matches it. It is empty before the first write (the game loads the folder and refuses to write a pack).

## The pack

Little endian, its parts 4-byte aligned:

| Offset | Bytes | What |
|---|---|---|
| 0 | 4 | the game's mark (`SRAP` Sunset Riders; The Simpsons' own is `SMAP`) |
| 4 | 4 | the pack's format (1) |
| 8 | 4 | the version: FNV-1a over each region's span count and spans, then the game's `version_more` |
| 12 | | for each region in the game's order: u32 count, then count (u32 place, u32 length), then the spans' bytes one after another, then zeros to the next 4 |

A pack is checked whole before anything is given; one of another version, mark or shape is refused. The version is
computed as The Simpsons' port computes it today: with the same layout and tables, its players' packs stay valid when
that port moves to this module.
