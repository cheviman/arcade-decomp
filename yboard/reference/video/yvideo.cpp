/**
 *    Name:        yvideo.cpp
 *    Description: the Y-Board's picture on MAME's code (yvideo.h)
 *    Version:     0.1.0
 *    Created:     22-12-2026
 *    Modified:    22-12-2026
 *    Author:      Sebastian Toyos
 *
 *    license:BSD-3-Clause
 *    MAME's files are compiled here, unchanged, inside a namespace of their own over the stand-in emu.h:
 *    video/sprite.cpp, sega16sp.cpp (the System 16B and the Y-Board sprites) and segaic16.cpp (the rotation
 *    and the palette). screen_update is segaybd.cpp's (MAME 0.289, Aaron Giles, BSD-3-Clause).
 */
#include "yvideo.h"

#include "game/data.h"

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
#include <map>
#include <memory>
#include <new>
#include <stdexcept>
#include <string>
#include <type_traits>
#include <utility>
#include <vector>

namespace yv
{
#include "emu.h"
#include "../../../konami/reference/mame/util/palette.cpp"
#include "../../../konami/reference/mame/util/bitmap.cpp"
#include "../../../konami/reference/mame/emu/drawgfx.cpp"
#include "../../../konami/reference/mame/emu/tilemap.cpp"
#include "../mame/video/sprite.cpp"
#include "../mame/sega/sega16sp.cpp"
#include "../mame/sega/segaic16.cpp"
}

namespace
{

yv::machine_config g_config{};
constexpr size_t kPaletteEntries = 0x2000;

// segaybd_state, as far as its picture goes
class yboard_video : public yv::sega_16bit_common_base
{
public:
	explicit yboard_video(const yv_memories &memories)
		: yv::sega_16bit_common_base(g_config, "yboard", "yboard")
		, m_gfxdecode(g_config, "gfxdecode", this)
		, m_palette_chip(g_config, "palette", this, kPaletteEntries * 2)
		, m_bsprites(g_config, "bsprites", this)
		, m_ysprites(g_config, "ysprites", this)
		, m_segaic16vid(g_config, "segaic16vid", this, 0, "gfxdecode")
		, m_bitmap(512, 512)
	{
		m_paletteram.set_target(memories.palette, kPaletteEntries * 2);
		memshare("paletteram")->m_bytes = kPaletteEntries * 2;
		m_palette.set_target(&m_palette_chip);
		m_segaic16vid.m_rotateram.set_target(memories.rotate, 0x800);
		m_bsprites.set_spriteram(memories.bsprites, 0x1000);
		m_ysprites.set_spriteram(memories.ysprites, 0x10000);
		static_cast<yv::device_t &>(m_bsprites).start();
		static_cast<yv::device_t &>(m_ysprites).start();

		yv::screen_device &screen = yv::the_screen();
		screen.priority().allocate(512, 512);
		screen.set_visible_area(0, YV_WIDTH - 1, 0, YV_HEIGHT - 1);
		screen.m_partial_update = [this](int line) { update_partial(line); };

		m_segaic16vid.rotate_init(0, yv::segaic16_video_device::ROTATE_YBOARD, 0x000);
		std::fill_n(m_segaic16vid.m_rotate[0].buffer.get(), 0x400, uint16_t(0));
		m_ysprites.set_rotate_ptr(m_segaic16vid.m_rotate);
		for (uint32_t entry = 0; entry < kPaletteEntries; entry++)
			palette_write(entry, 0, 0xFFFF);
	}

	void palette_write(uint32_t offset, uint16_t data, uint16_t mask) { paletteram_w(m_space, offset, data, mask); }

	// MAME's screen_device::update_partial: the lines not drawn yet, down to 'line'
	void update_partial(int line)
	{
		if (line < m_next_line)
			return;
		const yv::rectangle clip(0, YV_WIDTH - 1, m_next_line, std::min(line, YV_HEIGHT - 1));
		if (clip.min_y > clip.max_y)
			return;
		screen_update(yv::the_screen(), m_bitmap, clip);
		const yv::pen_t *pens = m_palette_chip.pens();
		for (int y = clip.min_y; y <= clip.max_y; y++)
			for (int x = 0; x < YV_WIDTH; x++)
			{
				const uint16_t pen = m_bitmap.pix(y, x);
				m_picture[y * YV_WIDTH + x] = pen < kPaletteEntries * 2 ? pens[pen] & 0xFFFFFF : 0;
			}
		m_next_line = line + 1;
	}

	void finish_picture()
	{
		update_partial(YV_HEIGHT - 1);
		m_next_line = 0;
	}

	yv::segaic16_video_device &chip() { return m_segaic16vid; }
	const uint32_t *picture() const { return m_picture; }

private:
	uint32_t screen_update(yv::screen_device &screen, yv::bitmap_ind16 &bitmap, const yv::rectangle &cliprect)
	{
		// if no drawing is happening, fill with black and get out
		if (!m_segaic16vid.m_display_enable)
		{
			bitmap.fill(m_palette->black_pen(), cliprect);
			return 0;
		}

		// start the sprites drawing
		yv::rectangle yboard_clip(0, 511, 0, 511);
		m_ysprites.bitmap().fill(0xffff);
		m_ysprites.draw_async(yboard_clip);

		m_bsprites.draw_async(cliprect);

		// apply rotation
		m_segaic16vid.rotate_draw(0, bitmap, cliprect, screen.priority(), m_ysprites.bitmap());

		// mix in 16B sprites
		yv::bitmap_ind16 &sprites = m_bsprites.bitmap();
		m_bsprites.iterate_dirty_rects(
				cliprect,
				[this, &screen, &bitmap, &sprites] (yv::rectangle const &rect)
				{
					for (int y = rect.min_y; y <= rect.max_y; y++)
					{
						uint16_t *const dest = &bitmap.pix(y);
						uint16_t const *const src = &sprites.pix(y);
						uint8_t const *const pri = &screen.priority().pix(y);

						for (int x = rect.min_x; x <= rect.max_x; x++)
						{
							// only process written pixels
							uint16_t const pix = src[x];
							if (pix != 0xffff)
							{
								// compare sprite priority against tilemap priority
								int const priority = (pix >> 11) & 0x1e;

								if (priority < (pri[x] & 0x1f))
								{
									// if the color is set to maximum, shadow pixels underneath us
									if ((pix & 0xf) == 0xe)
										dest[x] += m_palette_entries;

									// otherwise, just add in sprite palette base
									else
										dest[x] = 0x800 | (pix & 0x7ff);
								}
							}
						}
					}
				});
		return 0;
	}

	yv::gfxdecode_device m_gfxdecode;
	yv::palette_device m_palette_chip;
	yv::sega_sys16b_sprite_device m_bsprites;
	yv::sega_yboard_sprite_device m_ysprites;
	yv::segaic16_video_device m_segaic16vid;
	yv::bitmap_ind16 m_bitmap;
	yv::address_space m_space;
	int m_next_line = 0;
	uint32_t m_picture[YV_WIDTH * YV_HEIGHT] = {};
};

std::unique_ptr<yboard_video> g_video;
std::vector<uint16_t> g_bsprite_rom;
std::vector<uint64_t> g_ysprite_rom;

// a big-endian region as the host's words
template <typename Word>
void load_region(std::vector<Word> &words, const uint8_t *bytes, size_t size)
{
	words.assign(size / sizeof(Word), 0);
	for (size_t index = 0; index < size; index++)
		words[index / sizeof(Word)] = Word(words[index / sizeof(Word)] << 8 | bytes[index]);
}

} // namespace

void yv_start(const yv_memories &memories)
{
	load_region(g_bsprite_rom, game_bsprites, GAME_BSPRITES_SIZE);
	load_region(g_ysprite_rom, game_ysprites, GAME_YSPRITES_SIZE);
	yv::set_host_region("bsprites", g_bsprite_rom.data(), GAME_BSPRITES_SIZE);
	yv::set_host_region("ysprites", g_ysprite_rom.data(), GAME_YSPRITES_SIZE);
	g_video = std::make_unique<yboard_video>(memories);
}

void yv_palette_write(uint32_t offset, uint16_t data, uint16_t mask) { g_video->palette_write(offset, data, mask); }
uint16_t yv_rotate_control_read() { return g_video->chip().rotate_control_r(); }

void yv_display_enable(bool enable, int line)
{
	yv::the_screen().m_vpos = line;
	g_video->chip().set_display_enable(enable);
}

void yv_finish_picture() { g_video->finish_picture(); }
const uint32_t *yv_picture() { return g_video->picture(); }
const uint16_t *yv_rotate_copy() { return g_video->chip().m_rotate[0].buffer.get(); }
bool yv_display_enabled() { return g_video->chip().m_display_enable != 0; }
