/**
 *    Name:        kvideo_053245.cpp
 *    Description: reference video of Sunset Riders' board: MAME's K052109, K053244/K053245 and K053251 drawing
 *                 the board model's frames, as MAME's tmnt2.cpp draws ssriders'
 *    Version:     0.1.0
 *    Created:     28-11-2026
 *    Modified:    28-11-2026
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
 */
#include "kvideo_053245.h"

#include "game/data.h"
#include "ssriders/machine.h"

#include <algorithm>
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
	}
	kv::the_screen().vblank(true);
}

extern "C" const uint32_t *kv_frame(void)
{
	return g_frame.data();
}

extern "C" uint64_t kv_frame_hash(void)
{
	uint64_t hash = 0xcbf29ce484222325ull;
	for (uint32_t pixel : g_frame)
		for (int shift = 16; shift >= 0; shift -= 8)
			hash = (hash ^ ((pixel >> shift) & 0xff)) * 0x100000001b3ull;
	return hash;
}
