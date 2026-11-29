/**
 *    Name:        kvideo_053245.h
 *    Description: reference video of Sunset Riders' board: MAME's K052109, K053244/K053245 and K053251 drawing
 *                 the board model's frames, as MAME's tmnt2.cpp draws ssriders'
 *    Version:     0.1.0
 *    Created:     28-11-2026
 *    Modified:    28-11-2026
 *    Author:      Sebastian Toyos
 *
 *    license:BSD-3-Clause
 *    A development tool, never part of the game: the frames the game's own video has to match. The board model
 *    (ssriders/machine.h) is the only state: at each of the screen's VBLANK edges the chips' memories and
 *    registers are copied from ssriders_board into MAME's devices, and the edge reaches them as MAME's screen
 *    sends it. As in MAME, a frame is drawn when VBLANK starts; the sprites are the K053244's buffer, which the
 *    program fills when it touches the chip's register 6 (the board model keeps it), and the K052109 takes its
 *    scroll registers when VBLANK ends. The same calls as kvideo.h's, for kref.
 */
#ifndef KONAMI_REFERENCE_VIDEO_053245_H
#define KONAMI_REFERENCE_VIDEO_053245_H

#include <stdbool.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* tmnt2.cpp's screen: 288 x 224 of the raw 384 x 264, from column 16 and line 16 */
#define KV_WIDTH   288
#define KV_HEIGHT  224

/* The video chips, their graphics decoded from game/data.h's tile and sprite ROMs (after the ROM set is read) */
void kv_attach(void);

/* The screen's VBLANK ends (line 16) */
void kv_vblank_end(void);

/* The screen's VBLANK starts (line 240): the frame is drawn when 'draw' says so */
void kv_vblank_start(bool draw);

/* The last frame drawn: KV_WIDTH x KV_HEIGHT pixels, 0x00RRGGBB */
const uint32_t *kv_frame(void);

/* FNV-1a hash of the last frame's pixels (red, green, blue of each) */
uint64_t kv_frame_hash(void);

#ifdef __cplusplus
}
#endif

#endif
