/**
 *    Name:        ysound.h
 *    Description: the Y-Board's sound board on MAME's code: the Z80, the YM2151 (ymfm) and the 315-5218's samples
 *    Version:     0.1.0
 *    Created:     22-12-2026
 *    Modified:    22-12-2026
 *    Author:      Sebastian Toyos
 *
 *    license:BSD-3-Clause
 *    Times are the board's: cycles of the 68000s. Nothing of the sound board goes back to them, so it runs
 *    behind and catches up when something of theirs reaches it.
 */
#ifndef YSOUND_H
#define YSOUND_H

#include <cstddef>
#include <cstdint>
#include <vector>

/* The Z80's program and the samples are game/data.h's; 'clock': the 68000s' cycles a second */
void ys_start(uint64_t clock);
/* The decompiled sound program's time (ysound.cpp), from the table tools/decompile_sound.py writes; before anything runs.
   False if there is no table there */
bool ys_use_timing(const char *path);
/* The board's reset at 'time': the Z80 (which ys_hold_reset then holds) */
void ys_reset(uint64_t time);
/* What the main CPU does to it at 'time': a command in the latch (the Z80's NMI), the Z80's reset line, the mute */
void ys_latch_write(uint64_t time, uint8_t data);
void ys_hold_reset(uint64_t time, bool held);
void ys_mute(uint64_t time, bool on);

/* A frame ends at 'time': its samples are ready */
void ys_end_frame(uint64_t time);
/* Hashes of the frame's samples (the YM2151's, the 315-5218's) and of the Z80's RAM at its end */
uint64_t ys_fm_hash();
uint64_t ys_pcm_hash();
uint64_t ys_ram_hash();
// bytes of the RAM that its hash takes as 0
void ys_leave_out(uint32_t first, uint32_t count);
const uint8_t *ys_ram();
/* The frame mixed, left and right interleaved, at ys_mix_rate() */
const int16_t *ys_frame_mix(size_t *count);
uint32_t ys_mix_rate();

/* One bit per address the Z80 has run an instruction at (0x2000 bytes) */
const uint8_t *ys_executed();
/* The Z80's data reads of its ROM, when asked for before the run: instruction << 16 | address, sorted */
void ys_record_rom_reads();
const uint32_t *ys_rom_reads(size_t *count);

/* What the Z80 writes to its chips, when asked for before the run: the seconds since the start, 'Y' (the YM2151, a
   register) or 'P' (the 315-5218, an address of its RAM) and the value */
struct ys_chip_write
{
	double seconds;
	char chip;
	uint8_t where;
	uint8_t data;
};
void ys_record_chip_writes();
const std::vector<ys_chip_write> &ys_chip_writes();

#endif
