/**
 *    Name:        yio.cpp
 *    Description: the Y-Board's I/O and arithmetic chips on MAME's code (yio.h)
 *    Version:     0.1.0
 *    Created:     22-12-2026
 *    Modified:    24-12-2026
 *    Author:      Sebastian Toyos
 *
 *    license:BSD-3-Clause
 *    MAME's files are compiled here, unchanged, inside a namespace of their own over the stand-in emu.h. The
 *    connections are segaybd.cpp's yboard() (MAME 0.289, Aaron Giles, BSD-3-Clause).
 */
#include "yio.h"

#include "yboard/inputs.h"

#include <algorithm>
#include <array>
#include <cstring>
#include <functional>
#include <initializer_list>
#include <map>
#include <memory>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace yi
{
#include "emu.h"
#include "../mame/sega/315_5296.cpp"
#include "../mame/sega/segaic16_m.cpp"
#include "../mame/machine/msm6253.cpp"
#include "../mame/machine/mb3773.cpp"
}

namespace
{

yi::machine_config g_config;
yio_host g_host;
uint8_t g_misc = 0;          // port E's last value: D1-D0 pick the ADC's fourth channel

struct chips
{
	yi::sega_315_5296_device ports{ g_config, "io", nullptr, 0 };
	yi::msm6253_device adc{ g_config, "adc", nullptr, 0 };
	yi::mb3773_device watchdog{ g_config, "watchdog", nullptr, 0 };
	std::unique_ptr<yi::sega_315_5248_multiplier_device> multiplier[3];
	std::unique_ptr<yi::sega_315_5249_divider_device> divider[3];
};
std::unique_ptr<chips> g_chips;
uint64_t g_watchdog_changes = 0, g_watchdog_deadline = UINT64_MAX;

void watch_the_watchdog()
{
	const yi::emu_timer &timer = static_cast<yi::device_t &>(g_chips->watchdog).timer(0);
	if (timer.changes() == g_watchdog_changes)
		return;
	g_watchdog_changes = timer.changes();
	g_watchdog_deadline = g_host.now() + uint64_t(timer.seconds() * double(g_host.clock));
}

template <typename Device> yi::device_t &device(Device &chip)
{
	return static_cast<yi::device_t &>(chip);
}

} // namespace

void yio_start(const yio_host &host)
{
	g_host = host;
	yi::analog_ports()["ADC.0"] = []() { return yboard_controls.analog[0]; };
	yi::analog_ports()["ADC.1"] = []() { return yboard_controls.analog[1]; };
	yi::analog_ports()["ADC.2"] = []() { return yboard_controls.analog[2]; };
	g_chips = std::make_unique<chips>();
	yi::sega_315_5296_device &ports = g_chips->ports;
	ports.in_pa_callback().set([]() { return yboard_controls.p1; });
	ports.in_pb_callback().set([]() { return yboard_controls.general; });
	ports.in_pc_callback().set([]() { return yboard_controls.limits; });
	ports.out_pd_callback().set([](uint8_t data) { g_host.cabinet_output(data); });
	ports.out_pe_callback().set([](uint8_t data) { g_misc = data; g_host.misc_output(data); });
	ports.in_pf_callback().set([]() { return yboard_controls.dsw; });
	ports.in_pg_callback().set([]() { return yboard_controls.coinage; });
	ports.out_ph_callback().set([](uint8_t data) { g_host.lamp_output(data); });
	g_chips->adc.set_input_tag<0>("ADC.0");
	g_chips->adc.set_input_tag<1>("ADC.1");
	g_chips->adc.set_input_tag<2>("ADC.2");
	// (analog_mux: Galaxy Force 2 has nothing on the multiplexer's four inputs, which read 80)
	g_chips->adc.set_input_cb<3>(std::function<yi::ioport_value ()>([]() { return yi::ioport_value(0x80); }));
	for (int cpu = 0; cpu < 3; cpu++)
	{
		g_chips->multiplier[cpu] = std::make_unique<yi::sega_315_5248_multiplier_device>(g_config, "multiplier", nullptr);
		g_chips->divider[cpu] = std::make_unique<yi::sega_315_5249_divider_device>(g_config, "divider", nullptr);
		device(*g_chips->multiplier[cpu]).start();
		device(*g_chips->divider[cpu]).start();
	}
	device(ports).start();
	device(g_chips->adc).start();
	device(g_chips->watchdog).start();
}

void yio_reset()
{
	for (int cpu = 0; cpu < 3; cpu++)
	{
		device(*g_chips->multiplier[cpu]).reset();
		device(*g_chips->divider[cpu]).reset();
	}
	device(g_chips->watchdog).reset();
	watch_the_watchdog();
	device(g_chips->ports).reset();
}

uint16_t yio_multiplier_read(int cpu, uint32_t offset) { return g_chips->multiplier[cpu]->read(offset); }
void yio_multiplier_write(int cpu, uint32_t offset, uint16_t data, uint16_t mask) { g_chips->multiplier[cpu]->write(offset, data, mask); }
uint16_t yio_divider_read(int cpu, uint32_t offset) { return g_chips->divider[cpu]->read(offset); }
void yio_divider_write(int cpu, uint32_t offset, uint16_t data, uint16_t mask) { g_chips->divider[cpu]->write(offset, data, mask); }
uint8_t yio_ports_read(uint32_t offset) { return g_chips->ports.read(offset); }
void yio_ports_write(uint32_t offset, uint8_t data) { g_chips->ports.write(offset, data); }

uint8_t yio_adc_read()
{
	static yi::address_space space;
	return g_chips->adc.d7_r(space);
}

void yio_adc_select(uint32_t offset) { g_chips->adc.address_w(offset, 0); }

void yio_watchdog_clock(int state)
{
	g_chips->watchdog.write_line_ck(state);
	watch_the_watchdog();
}

bool yio_watchdog_expired(uint64_t now) { return now >= g_watchdog_deadline; }

uint64_t yio_state_hash(uint64_t hash)
{
	auto add = [&hash](unsigned value) { hash = (hash ^ (value & 0xFF)) * 0x100000001b3ull; hash = (hash ^ (value >> 8)) * 0x100000001b3ull; };
	for (int cpu = 0; cpu < 3; cpu++)
	{
		for (uint32_t offset = 0; offset < 4; offset++)
			add(yio_multiplier_read(cpu, offset));
		for (uint32_t offset = 0; offset < 8; offset++)
			add(yio_divider_read(cpu, offset));
	}
	for (uint32_t port = 0; port < 8; port++)
		add(g_chips->ports.debug_peek_output(port));
	return hash;
}

uint64_t yio_outputs_hash(uint64_t hash)
{
	hash = (hash ^ uint8_t(g_chips->ports.debug_peek_output(3))) * 0x100000001b3ull;
	return (hash ^ uint8_t(g_chips->ports.debug_peek_output(7))) * 0x100000001b3ull;
}
