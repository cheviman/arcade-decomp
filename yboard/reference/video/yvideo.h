/**
 *    Name:        yvideo.h
 *    Description: the Y-Board's picture on MAME's code: the two sprite generators, the rotated layer, the mix and\n *                 the palette
 *    Version:     0.1.0
 *    Created:     22-12-2026
 *    Modified:    22-12-2026
 *    Author:      Sebastian Toyos
 *
 *    license:BSD-3-Clause
 */
#ifndef YVIDEO_H
#define YVIDEO_H

#include <cstdint>

#define YV_WIDTH    320
#define YV_HEIGHT   224

/* The board's video memories, in words of the host's order */
struct yv_memories
{
	uint16_t *rotate;         /* 0x400 words */
	uint16_t *bsprites;       /* 0x800 words */
	uint16_t *ysprites;       /* 0x8000 words */
	uint16_t *palette;        /* 0x2000 words */
};

/* The sprites' graphics are game/data.h's */
void yv_start(const yv_memories &memories);
void yv_palette_write(uint32_t offset, uint16_t data, uint16_t mask);
/* A read of 198000: the rotation RAM changes places with the copy the picture is drawn from */
uint16_t yv_rotate_control_read();
/* The display's enable, on the line the beam is on: what is above keeps the old one */
void yv_display_enable(bool enable, int line);
/* VBLANK starts: the rest of the picture */
void yv_finish_picture();
/* The last picture, 0x00RRGGBB */
const uint32_t *yv_picture();
/* The rotation's copy (0x400 words) and the display's enable */
const uint16_t *yv_rotate_copy();
bool yv_display_enabled();

#endif
