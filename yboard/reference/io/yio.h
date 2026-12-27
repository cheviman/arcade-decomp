/**
 *    Name:        yio.h
 *    Description: the Y-Board's I/O and arithmetic chips on MAME's code: the 315-5296, the MSM6253, the MB3773, and\n *                 a 315-5248 multiplier and a 315-5249 divider for each 68000
 *    Version:     0.1.0
 *    Created:     22-12-2026
 *    Modified:    24-12-2026
 *    Author:      Sebastian Toyos
 *
 *    license:BSD-3-Clause
 */
#ifndef YIO_H
#define YIO_H

#include <cstdint>

/* What the chips' outputs do, given by the host */
struct yio_host
{
	void (*cabinet_output)(uint8_t data);      /* port D: the motors */
	void (*misc_output)(uint8_t data);         /* port E: display enable, watchdog, resets, the ADC's multiplexer */
	void (*lamp_output)(uint8_t data);         /* port H: the start lamp, the sound's mute */
	uint64_t (*now)();                         /* the present, in cycles of the 68000s */
	uint64_t clock;                            /* cycles a second */
};

void yio_start(const yio_host &host);
/* The chips as they come out of a reset (their outputs go to 0, through the host's functions) */
void yio_reset();

uint16_t yio_multiplier_read(int cpu, uint32_t offset);
void yio_multiplier_write(int cpu, uint32_t offset, uint16_t data, uint16_t mask);
uint16_t yio_divider_read(int cpu, uint32_t offset);
void yio_divider_write(int cpu, uint32_t offset, uint16_t data, uint16_t mask);
/* offsets in words from 100000 */
uint8_t yio_ports_read(uint32_t offset);
void yio_ports_write(uint32_t offset, uint8_t data);
uint8_t yio_adc_read();
void yio_adc_select(uint32_t offset);
/* The watchdog's clock line, and whether nobody moved it for as long as it waits */
void yio_watchdog_clock(int state);
bool yio_watchdog_expired(uint64_t now);
/* The arithmetic chips' registers and the ports' latches, for the state's hash */
uint64_t yio_state_hash(uint64_t hash);
/* What the game says to the cabinet, for a game without chips: the seat's command and the lamps */
uint64_t yio_outputs_hash(uint64_t hash);

#endif
