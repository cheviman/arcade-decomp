/**
 *    Name:        resnet.h
 *    Description: the levels a resistor network gives its bits, as MAME's video/resnet.h names it
 *    Version:     0.1.0
 *    Created:     22-12-2026
 *    Modified:    22-12-2026
 *    Author:      Sebastian Toyos
 *
 *    license:BSD-3-Clause
 *    Written from the circuit: each bit drives the output through its resistor, the others pull it down, and the
 *    levels are scaled so that all of them on give the top of the range. Only what segaic16.cpp's palette asks
 *    for is here: one network, no pull-up or pull-down of its own, the scale worked out from the network.
 */
#pragma once

inline double compute_resistor_weights(int minimum, int maximum, double scaler,
	int count_1, const int *resistances_1, double *weights_1, int pulldown_1, int pullup_1,
	int count_2, const int *, double *, int, int, int count_3, const int *, double *, int, int)
{
	if (scaler >= 0 || pulldown_1 || pullup_1 || count_2 || count_3)
		fatalerror("resnet.h: a network this stand-in does not have\n");
	double total = 0;
	for (int bit = 0; bit < count_1; bit++)
	{
		// the conductance up through this bit's resistor, and down through the rest's
		double up = 1e-12, down = 1e-12;
		for (int other = 0; other < count_1; other++)
			if (resistances_1[other])
				(other == bit ? up : down) += 1.0 / resistances_1[other];
		weights_1[bit] = std::clamp((maximum - minimum) * up / (up + down) + minimum, double(minimum), double(maximum));
		total += weights_1[bit];
	}
	const double scale = maximum / total;
	for (int bit = 0; bit < count_1; bit++)
		weights_1[bit] *= scale;
	return scale;
}

template <typename... Bits>
inline int combine_weights(const double *weights, Bits... bits)
{
	double sum = 0.5;
	size_t index = 0;
	((sum += weights[index++] * bits), ...);
	return int(sum);
}
