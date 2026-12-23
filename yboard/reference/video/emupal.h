/**
 *    Name:        emupal.h
 *    Description: stand-in for MAME's emupal.h: the palette device, on the Konami stand-in's palette
 *    Version:     0.1.0
 *    Created:     22-12-2026
 *    Modified:    22-12-2026
 *    Author:      Sebastian Toyos
 *
 *    license:BSD-3-Clause
 */
#pragma once

class palette_device : public device_t, public device_palette_interface
{
public:
	palette_device(const machine_config &config, const char *tag, device_t *owner, u32 entries)
		: device_t(config, "palette", tag, owner, 0), device_palette_interface(static_cast<device_t &>(*this), entries) {}

	using device_palette_interface::set_pen_color;
	void set_pen_color(pen_t pen, u8 red, u8 green, u8 blue) { set_pen_color(pen, rgb_t(red, green, blue)); }
	// (MAME's is the pen after the palette's own: a black the host's picture shows as black)
	pen_t black_pen() const { return entries(); }
};
