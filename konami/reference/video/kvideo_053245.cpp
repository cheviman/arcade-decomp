/**
 *    Name:        kvideo_053245.cpp
 *    Description: reference video of Sunset Riders' board: MAME's K052109, K053244/K053245 and K053251 drawing
 *                 the board model's frames, as MAME's tmnt2.cpp draws ssriders'
 *    Version:     0.2.0
 *    Created:     28-11-2026
 *    Modified:    29-11-2026
 *    Author:      Sebastian Toyos
 *
 *    license:BSD-3-Clause
 *    MAME's files are compiled here, unchanged, inside a namespace of their own (kv), over the stand-ins of
 *    this folder (emu.h, screen.h, memarray.h, logmacro.h): util/palette and util/bitmap, emu/drawgfx and
 *    emu/tilemap, the K052109, the K053244/K053245 and the K053251, and konami_helper. What tmnt2.cpp adds to
 *    them for ssriders is written below as tmnt2.cpp has it (MAME 0.289, Nicola Salmoria, BSD-3-Clause): its
 *    tile callback (tmnt2_base_state's), its sprite callback (lgtnfght's), its palette (2048 colors, xBGR 555,
 *    shadows and highlights), its video_start (no Z rejection) and its screen update (lgtnfght's, between the
 *    shadow mode and the palette's dimming).
 *    kv_uses_start (kref --graphics-uses) marks what the frames show: the tiles through tmnt2.cpp's tile
 *    callback, which the tilemaps call for a tile they draw in the visible area once it changed, and the sprite
 *    cells by k053244_device::sprites_draw's walk of the buffer (use_sprites), with the palettes they show with
 *    and the palettes' colors when they settle or a fade peaks; without it nothing of that runs.
 */
#include "kvideo_053245.h"

#include "game/data.h"
#include "ssriders/machine.h"

#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdarg>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <functional>
#include <list>
#include <memory>
#include <new>
#include <stdexcept>
#include <string>
#include <type_traits>
#include <utility>
#include <vector>

namespace kv
{
#include "emu.h"
#include "../mame/util/palette.cpp"
#include "../mame/util/bitmap.cpp"
#include "../mame/emu/drawgfx.cpp"
#include "../mame/emu/tilemap.cpp"
#include "../mame/konami/k052109.cpp"
#include "../mame/konami/konami_helper.cpp"
#include "../mame/konami/k053244_k053245.cpp"
#include "../mame/konami/k053251.cpp"
}

namespace
{

constexpr int kScreenWidth = 384;        // the screen's raw size and visible area (tmnt2.cpp: set_raw)
constexpr int kScreenHeight = 264;
constexpr int kVisibleLeft = 16;
constexpr int kVisibleTop = SSRIDERS_VBLANK_END;
constexpr int kColors = 2048;

struct video
{
	video()
	{
		// the K053244's sprite ROM is its own region, which it keeps to itself: given before it is made
		kv::set_host_region("k053245", game_sprites, GAME_SPRITES_SIZE);
	}

	kv::device_t owner{ 0, "ssriders", "ssriders", nullptr, SSRIDERS_VIDEO_CLOCK };
	kv::device_palette_interface palette{ owner, kColors };
	kv::k052109_device k052109{ 0, "k052109", &owner, SSRIDERS_VIDEO_CLOCK };
	kv::k053244_device k053245{ 0, "k053245", &owner, SSRIDERS_VIDEO_CLOCK };
	kv::k053251_device k053251{ 0, "k053251", &owner, 0 };
	kv::bitmap_ind16 bitmap{ kScreenWidth, kScreenHeight };
	// tmnt2.cpp's: the layers' and the sprites' color bases and the layers' priorities, from the K053251, and
	// ssriders' contrast of each 256 colors
	int layer_colorbase[3] = { 0, 0, 0 };
	int sprite_colorbase = 0;
	int layerpri[3] = { 0, 0, 0 };
	double lastdim[8] = { };
};

video *g_video = nullptr;
std::vector<uint32_t> g_frame(KV_WIDTH * KV_HEIGHT);

// kref --graphics-uses: the codes shown so far, a bit a palette (and the layers a tile showed on), the palettes'
// colors as they stand and as they last settled, and the lines not taken yet
constexpr size_t kTiles = GAME_TILES_SIZE / 32;
constexpr size_t kCells = GAME_SPRITES_SIZE / 128;
constexpr int kPalettes = kColors / 16;

struct uses
{
	std::vector<std::array<uint64_t, 2>> tile_palettes = std::vector<std::array<uint64_t, 2>>(kTiles);
	std::vector<uint8_t> tile_layers = std::vector<uint8_t>(kTiles);
	std::vector<std::array<uint64_t, 2>> cell_palettes = std::vector<std::array<uint64_t, 2>>(kCells);
	std::vector<int8_t> tile_blank = std::vector<int8_t>(kTiles, -1), cell_blank = std::vector<int8_t>(kCells, -1);
	uint16_t colors[kPalettes][16] = { }, settled[kPalettes][16] = { };
	int same[kPalettes] = { };
	bool ever_settled[kPalettes] = { };
	// a fade's brightest colors: the sum of the 16 colors' parts as it was, whether it was rising, and its peak
	int brightness[kPalettes] = { };
	bool rising[kPalettes] = { };
	uint16_t peak[kPalettes][16] = { };
	std::string lines, taken;
};

uses *g_uses = nullptr;

// A tile or cell is blank when all its pens are 0: when all its bytes are 0, whatever the planes' order
bool blank(std::vector<int8_t> &known, size_t code, const uint8_t *region, size_t size)
{
	if (known[code] < 0)
		known[code] = int8_t(std::all_of(region + code * size, region + (code + 1) * size, [](uint8_t b) { return b == 0; }));
	return known[code] != 0;
}

// A (code, palette) pair the frame shows: true the first time
bool first_use(std::array<uint64_t, 2> &palettes, int palette)
{
	uint64_t &word = palettes[size_t(palette >> 6) & 1];
	const uint64_t bit = uint64_t(1) << (palette & 63);
	if (word & bit)
		return false;
	word |= bit;
	return true;
}

void use_tile(int layer, int code, int palette)
{
	const size_t tile = size_t(code) % kTiles;
	if (blank(g_uses->tile_blank, tile, game_tiles, 32))
		return;
	const bool new_layer = (g_uses->tile_layers[tile] & (1 << layer)) == 0;
	g_uses->tile_layers[tile] |= uint8_t(1 << layer);
	if (first_use(g_uses->tile_palettes[tile], palette) || new_layer)
	{
		char line[48];
		std::snprintf(line, sizeof(line), "tile %04zX %d %d\n", tile, layer, palette);
		g_uses->lines += line;
	}
}

// The sprite cells of the K053244's buffer whose places touch the visible area: k053244_device::sprites_draw's
// walk (MAME 0.289, Nicola Salmoria, BSD-3-Clause), on the board model's buffer and registers, which load_chips
// gave the chip, with tmnt2.cpp's sprite callback's color, its offsets (none) and Z rejection (0)
void use_sprites(const kv::rectangle &cliprect)
{
	const uint16_t *buffer = ssriders_board.k053245_buffer;
	const uint8_t *regs = ssriders_board.k053244;
	const int flipscreenX = regs[5] & 0x01, flipscreenY = regs[5] & 0x02;
	const int spriteoffsX = (regs[0] << 8) | regs[1], spriteoffsY = (regs[2] << 8) | regs[3];
	constexpr int z_rejection = 0;
	bool drawn[128] = { };      // as its sorted list, the chip draws the first sprite of each priority code only
	for (int offs = 0; offs < SSRIDERS_K053245_RAM_SIZE; offs += 8)
	{
		const int pri_code = buffer[offs];
		if (!(pri_code & 0x8000) || (offs && (pri_code & 0x7f) == z_rejection) || drawn[pri_code & 0x7f])
			continue;
		drawn[pri_code & 0x7f] = true;
		int code = buffer[offs + 1];
		code = ((code & 0xffe1) + ((code & 0x0010) >> 2) + ((code & 0x0008) << 1)
			+ ((code & 0x0004) >> 1) + ((code & 0x0002) << 2));
		const int palette = g_video->sprite_colorbase + (buffer[offs + 6] & 0x1f);
		const int size = (buffer[offs] & 0x0f00) >> 8;
		const int w = 1 << (size & 0x03), h = 1 << ((size >> 2) & 0x03);
		int zoomy = buffer[offs + 4], zoomx;
		if (zoomy > 0x2000)
			continue;
		zoomy = zoomy ? (0x400000 + zoomy / 2) / zoomy : 2 * 0x400000;
		if ((buffer[offs] & 0x4000) == 0)
		{
			zoomx = buffer[offs + 5];
			if (zoomx > 0x2000)
				continue;
			zoomx = zoomx ? (0x400000 + zoomx / 2) / zoomx : 2 * 0x400000;
		}
		else
			zoomx = zoomy;
		int ox = buffer[offs + 3] + spriteoffsX - 96, oy = buffer[offs + 2];
		int flipx = buffer[offs] & 0x1000, flipy = buffer[offs] & 0x2000;
		const int mirrorx = buffer[offs + 6] & 0x0100, mirrory = buffer[offs + 6] & 0x0200;
		if (mirrorx)
			flipx = 0;
		if (flipscreenX)
		{
			ox = 320 - ox;
			if (!mirrorx)
				flipx = !flipx;
		}
		if (flipscreenY)
		{
			oy = -oy;
			if (!mirrory)
				flipy = !flipy;
		}
		ox = (ox + 0x5d) & 0x3ff;
		if (ox >= 768)
			ox -= 1024;
		oy = (-(oy + spriteoffsY + 0x07)) & 0x3ff;
		if (oy >= 640)
			oy -= 1024;
		const kv::rectangle clip = kv::rectangle{ ox - 0x200, ox + 0x1ff, oy - 0x100, oy + 0xff } & cliprect;
		ox -= (zoomx * w) >> 13;
		oy -= (zoomy * h) >> 13;
		for (int y = 0; y < h; y++)
		{
			const int sy = oy + ((zoomy * y + (1 << 11)) >> 12);
			const int zh = (oy + ((zoomy * (y + 1) + (1 << 11)) >> 12)) - sy;
			for (int x = 0; x < w; x++)
			{
				const int sx = ox + ((zoomx * x + (1 << 11)) >> 12);
				const int zw = (ox + ((zoomx * (x + 1) + (1 << 11)) >> 12)) - sx;
				int c = code;
				if (mirrorx)
					c += ((flipx == 0) ^ (2 * x < w)) ? w - x - 1 : x;
				else
					c += flipx ? w - 1 - x : x;
				if (mirrory)
					c += 8 * (((flipy == 0) ^ (2 * y >= h)) ? h - y - 1 : y);
				else
					c += 8 * (flipy ? h - 1 - y : y);
				c = (c & 0x3f) | (code & ~0x3f);
				// the cell's place: 16 x 16 unzoomed, zw x zh zoomed
				const bool unzoomed = zoomx == 0x10000 && zoomy == 0x10000;
				const int cw = unzoomed ? 16 : zw, ch = unzoomed ? 16 : zh;
				if (cw <= 0 || ch <= 0 || sx + cw <= clip.left() || sx > clip.right() || sy + ch <= clip.top()
					|| sy > clip.bottom())
					continue;
				const size_t cell = size_t(c) % kCells;
				if (blank(g_uses->cell_blank, cell, game_sprites, 128) || !first_use(g_uses->cell_palettes[cell], palette))
					continue;
				char line[40];
				std::snprintf(line, sizeof(line), "sprite %04zX %d\n", cell, palette);
				g_uses->lines += line;
			}
		}
	}
}

// A palette's colors as a line, unless they are the ones it was last written with
void write_palette(int palette, const uint16_t *colors)
{
	if (g_uses->ever_settled[palette] && std::memcmp(colors, g_uses->settled[palette], 16 * sizeof(uint16_t)) == 0)
		return;
	std::memcpy(g_uses->settled[palette], colors, 16 * sizeof(uint16_t));
	g_uses->ever_settled[palette] = true;
	char line[16 * 5 + 24];
	int length = std::snprintf(line, sizeof(line), "palette %d", palette);
	for (int pen = 0; pen < 16; pen++)
		length += std::snprintf(line + length, sizeof(line) - size_t(length), " %04X", colors[pen]);
	g_uses->lines += line;
	g_uses->lines += '\n';
}

// The palettes that settle (the same KV_PALETTE_SETTLES frames) and the fades' peaks (the colors a palette had when
// its brightness, rising, starts to fall: a picture that fades in and out without ever standing still), each time
// other than the colors last written
void use_palettes()
{
	for (int palette = 0; palette < kPalettes; palette++)
	{
		uint16_t now[16];
		int brightness = 0;
		for (int pen = 0; pen < 16; pen++)
		{
			const int entry = palette * 16 + pen;
			now[pen] = uint16_t(ssriders_board.palette[entry * 2] << 8 | ssriders_board.palette[entry * 2 + 1]);
			brightness += (now[pen] & 31) + (now[pen] >> 5 & 31) + (now[pen] >> 10 & 31);
		}
		if (std::memcmp(now, g_uses->colors[palette], sizeof(now)) != 0)
		{
			if (brightness > g_uses->brightness[palette])
			{
				g_uses->rising[palette] = true;
				std::memcpy(g_uses->peak[palette], now, sizeof(now));
			}
			else if (brightness < g_uses->brightness[palette])
			{
				if (g_uses->rising[palette])
					write_palette(palette, g_uses->peak[palette]);
				g_uses->rising[palette] = false;
			}
			g_uses->brightness[palette] = brightness;
			std::memcpy(g_uses->colors[palette], now, sizeof(now));
			g_uses->same[palette] = 0;
			continue;
		}
		if (++g_uses->same[palette] == KV_PALETTE_SETTLES - 1)
		{
			g_uses->rising[palette] = false;
			write_palette(palette, now);
		}
	}
}

// The board's memories and registers into MAME's devices: what the program wrote since the last copy
void load_chips()
{
	kv::k052109_device &k052109 = g_video->k052109;
	for (kv::offs_t offset = 0; offset < SSRIDERS_TILE_RAM_SIZE; offset++)
		if (k052109.read(offset) != ssriders_board.tile_ram[offset])
			k052109.write(offset, ssriders_board.tile_ram[offset]);

	// the K053244's buffer as the board model's register 6 left it: written into the chip's RAM, then the
	// registers (all but 6 and 7, whose accesses copy and clear), then register 6, which copies it into the
	// chip's buffer, the one it draws
	kv::k053244_device &k053245 = g_video->k053245;
	for (kv::offs_t word = 0; word < SSRIDERS_K053245_RAM_SIZE; word++)
		k053245.k053245_word_w(word, ssriders_board.k053245_buffer[word]);
	for (kv::offs_t reg = 0; reg < 16; reg++)
		if (reg != 6 && reg != 7)
			k053245.k053244_w(reg, ssriders_board.k053244[reg]);
	k053245.k053244_w(6, ssriders_board.k053244[6]);
	k053245.bankselect(ssriders_board.sprite_bank);

	for (int reg = 0; reg < 16; reg++)
		g_video->k053251.write(kv::offs_t(reg), ssriders_board.k053251[reg]);
}

// The palette RAM's colors: 2048 xBGR 555 entries, big endian (the 68000's bus)
void load_palette()
{
	for (int entry = 0; entry < kColors; entry++)
	{
		const uint16_t raw = uint16_t(ssriders_board.palette[entry * 2] << 8 | ssriders_board.palette[entry * 2 + 1]);
		g_video->palette.set_pen_color(kv::pen_t(entry),
			kv::rgb_t(kv::pal5bit(uint8_t(raw)), kv::pal5bit(uint8_t(raw >> 5)), kv::pal5bit(uint8_t(raw >> 10))));
	}
}

// tmnt2.cpp's lgtnfght_state::screen_update_lgtnfght
void draw_layers()
{
	static const int k053251_ci[3] = { kv::k053251_device::CI2, kv::k053251_device::CI4, kv::k053251_device::CI3 };
	kv::screen_device &screen = kv::the_screen();
	const kv::rectangle &cliprect = screen.visible_area();
	kv::bitmap_ind16 &bitmap = g_video->bitmap;
	kv::k052109_device &k052109 = g_video->k052109;
	kv::k053251_device &k053251 = g_video->k053251;

	const int bg_colorbase = k053251.get_palette_index(kv::k053251_device::CI0);
	g_video->sprite_colorbase = k053251.get_palette_index(kv::k053251_device::CI1);
	for (int i = 0; i < 3; i++)
	{
		const int prev_colorbase = g_video->layer_colorbase[i];
		g_video->layer_colorbase[i] = k053251.get_palette_index(kv::u8(k053251_ci[i]));
		if (g_video->layer_colorbase[i] != prev_colorbase)
			k052109.mark_tilemap_dirty(kv::u8(i));
	}

	int layer[3]{};
	for (int i = 0; i < 3; i++)
	{
		layer[i] = i;
		g_video->layerpri[i] = k053251.get_priority(kv::u8(k053251_ci[i]));
	}
	kv::konami_sortlayers3(layer, g_video->layerpri);

	screen.priority().fill(0, cliprect);
	bitmap.fill(kv::u16(16 * bg_colorbase), cliprect);
	k052109.tilemap_draw(screen, bitmap, cliprect, layer[0], 0, 1);
	k052109.tilemap_draw(screen, bitmap, cliprect, layer[1], 0, 2);
	k052109.tilemap_draw(screen, bitmap, cliprect, layer[2], 0, 4);

	g_video->k053245.sprites_draw(bitmap, cliprect, screen.priority());
	if (g_uses)
		use_sprites(cliprect);
}

// tmnt2.cpp's ssriders_state::screen_update: the shadow mode (1C0200 bit 4, DIMPOL), the layers and sprites,
// then the dimming of the palette's banks of 256 colors that layer 1, layer 2 and the sprites take
// (1C0300 bits 4-6, DIM0-DIM2, and DIMMOD), unless the K053251's register 5 is 3E
void draw()
{
	const int dim_c = ssriders_board.dim_c;
	const int dim_v = ssriders_board.dim_v;
	g_video->palette.set_shadow_mode((~dim_c >> 4) & 1);

	draw_layers();

	const int enable = g_video->k053251.get_priority(5);
	int dimpal = 0;
	if (enable != 0x3e)
	{
		// layer 1 (CI4)
		dimpal |= 1 << (g_video->layer_colorbase[1] >> 4 & 7);

		// sprites (CI1), layer 2 (CI3)
		if (!((enable >> 4) & 1))
		{
			for (int i = 0; i < 2; i++)
				dimpal |= 1 << ((g_video->sprite_colorbase >> 4 | i) & 7);
			dimpal |= 1 << (g_video->layer_colorbase[2] >> 4 & 7);
		}
	}

	const int factor = dim_v | ((~dim_c & 0x10) >> 1);
	const double brt = 1.0 - (1.0 - kv::device_palette_interface::DEFAULT_SHADOW_FACTOR) * factor / 8;
	for (int i = 0; i < 8; i++)
	{
		const double dim = ((dimpal >> i) & 1) ? brt : 1.0;
		if (dim != g_video->lastdim[i])
		{
			for (int j = 0; j < 0x100; j++)
				g_video->palette.set_pen_contrast(kv::pen_t(i * 0x100 + j), dim);
			g_video->lastdim[i] = dim;
		}
	}

	const kv::pen_t *pens = g_video->palette.pens();
	for (int y = 0; y < KV_HEIGHT; y++)
		for (int x = 0; x < KV_WIDTH; x++)
			g_frame[size_t(y) * KV_WIDTH + x] = pens[g_video->bitmap.pix(kVisibleTop + y, kVisibleLeft + x)] & 0x00FFFFFFu;
}

} // namespace

extern "C" void kv_attach(void)
{
	g_video = new video();
	kv::screen_device &screen = kv::the_screen();
	screen.set_visible_area(kVisibleLeft, kVisibleLeft + KV_WIDTH - 1, kVisibleTop, kVisibleTop + KV_HEIGHT - 1);
	screen.priority().allocate(kScreenWidth, kScreenHeight);

	kv::k052109_device &k052109 = g_video->k052109;
	k052109.set_palette_interface(g_video->palette);
	k052109.set_gfx_region(game_tiles, GAME_TILES_SIZE);
	// tmnt2.cpp's tmnt2_base_state::tile_callback
	k052109.set_tile_callback([](int layer, int bank, int &code, int &color, int &flags, int &priority) {
		(void)flags; (void)priority;
		code |= ((color & 0x03) << 8) | ((color & 0x10) << 6) | ((color & 0x0c) << 9) | (bank << 13);
		color = g_video->layer_colorbase[layer] + ((color & 0xe0) >> 5);
		// --graphics-uses: the tilemap asks for a tile when it draws it in the visible area, after it changed
		if (g_uses)
			use_tile(layer, code, color);
	});

	kv::k053244_device &k053245 = g_video->k053245;
	k053245.set_palette_interface(g_video->palette);
	k053245.set_gfx_region(game_sprites, GAME_SPRITES_SIZE);
	// tmnt2.cpp's tmnt2_k053245_base_state::lgtnfght_sprite_callback
	k053245.set_sprite_callback([](int &code, int &color, int &priority) {
		(void)code;
		const int pri = 0x20 | ((color & 0x60) >> 2);
		const int *layerpri = g_video->layerpri;
		if (pri <= layerpri[2])
			priority = 0;
		else if (pri > layerpri[2] && pri <= layerpri[1])
			priority = 0xf0;
		else if (pri > layerpri[1] && pri <= layerpri[0])
			priority = 0xf0 | 0xcc;
		else
			priority = 0xf0 | 0xcc | 0xaa;
		color = g_video->sprite_colorbase + (color & 0x1f);
	});

	k052109.start();
	k053245.start();
	g_video->k053251.start();
	k052109.reset();
	k053245.reset();
	g_video->k053251.reset();
	// lgtnfght_state::video_start
	k053245.set_z_rejection(0);
}

extern "C" void kv_vblank_end(void)
{
	load_chips();
	kv::the_screen().vblank(false);
}

extern "C" void kv_vblank_start(bool draw_frame)
{
	load_chips();
	if (draw_frame)
	{
		load_palette();
		draw();
		if (g_uses)
			use_palettes();
	}
	kv::the_screen().vblank(true);
}

extern "C" const uint32_t *kv_frame(void)
{
	return g_frame.data();
}

extern "C" void kv_uses_start(void)
{
	if (!g_uses)
		g_uses = new uses();
	// a tile already in a tilemap's pixmap is not asked for again until it changes: every tile anew
	if (g_video)
		for (int layer = 0; layer < 3; layer++)
			g_video->k052109.mark_tilemap_dirty(kv::u8(layer));
}

extern "C" const char *kv_uses_take(void)
{
	if (!g_uses)
		return "";
	g_uses->taken.swap(g_uses->lines);
	g_uses->lines.clear();
	return g_uses->taken.c_str();
}

extern "C" uint64_t kv_frame_hash(void)
{
	uint64_t hash = 0xcbf29ce484222325ull;
	for (uint32_t pixel : g_frame)
		for (int shift = 16; shift >= 0; shift -= 8)
			hash = (hash ^ ((pixel >> shift) & 0xff)) * 0x100000001b3ull;
	return hash;
}
