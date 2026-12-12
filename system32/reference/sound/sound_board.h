/**
 *    Name:        sound_board.h
 *    Description: where the reference finds the sound board's model (its banks, its chips and its interrupt line)
 *    Version:     0.1.0
 *    Created:     12-12-2026
 *    Modified:    12-12-2026
 *    Author:      Sebastian Toyos
 *
 *    license:BSD-3-Clause
 *    In the board's own (s32_board, s32/machine.h), or, for a game whose sound has no board in it, in one kept for the
 *    comparison: reference.cmake's S32_SOUND_BOARD_HEADER, which defines the model as sound_bus and s32_sound_requested,
 *    which the game's requests go to.
 */
#ifndef S32_REFERENCE_SOUND_BOARD_H
#define S32_REFERENCE_SOUND_BOARD_H

#ifdef S32_SOUND_BOARD_HEADER
#include S32_SOUND_BOARD_HEADER
#define S32_SOUND_BOARD sound_bus
#else
#define S32_SOUND_BOARD s32_board
#endif

#endif
