/**
 *    Name:        ysound.cpp
 *    Description: the Y-Board's sound board on MAME's code (ysound.h)
 *    Version:     0.2.0
 *    Created:     22-12-2026
 *    Modified:    23-12-2026
 *    Author:      Sebastian Toyos
 *
 *    license:BSD-3-Clause
 *    MAME's Z80 (system32/reference's copy) and segapcm.cpp are compiled here, unchanged, inside a namespace of
 *    their own over the stand-in emu.h; the YM2151 is ymfm's (konami/reference/ymfm). The map, the clocks, the
 *    latch and the levels are segaybd.cpp's (MAME 0.289, Aaron Giles, BSD-3-Clause). The way the Z80 and the
 *    YM2151's timers take turns is konami/reference/sound/ksound.cpp's.
 *
 *    With ys_use_timing the Z80 runs on the decompiled sound program's time instead (ksound.cpp's timing model, the
 *    table tools/decompile_sound.py writes): what a basic block reads and writes happens as it starts, its cycles pass
 *    after it, and what the main CPU does and the YM2151's timers are looked at only there. If the table says where the
 *    program waits ('wait'), nothing it does takes any time: the YM2151 is never busy, and at the wait it is at once when
 *    the timer runs out. A note that begins on a channel at the moment its last one is let go, which the chip would take
 *    for the same one, begins a sample later.
 */
#include "ysound.h"

#include "game/data.h"
#include "ymfm_opm.h"

#include <algorithm>
#include <bit>
#include <cassert>
#include <cmath>
#include <cstdarg>
#include <cstdio>
#include <cstring>
#include <fstream>
#include <functional>
#include <list>
#include <map>
#include <memory>
#include <ostream>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <type_traits>
#include <utility>
#include <vector>

namespace ys
{
#include "emu.h"
#include "logmacro.h"
#include "z80.cpp"
#include "z80dasm.cpp"
#include "../mame/sound/segapcm.cpp"
}

namespace
{

constexpr uint64_t kSoundClock = 32215900 / 8;    // the Z80, the YM2151 and the 315-5218
constexpr uint64_t kFmCycles = 64;                // Z80 cycles a sample
constexpr uint64_t kPcmCycles = 128;
constexpr uint32_t kRamSize = 0x800;
constexpr uint32_t kStackStart = 0x790;           // the program's variables end there: the stack comes down from the end

uint64_t g_board_clock = 1;

// the first Z80 cycle at or after a time of the board's
uint64_t z80_time(uint64_t time)
{
	return (time * kSoundClock + g_board_clock - 1) / g_board_clock;
}

uint64_t samples_before(uint64_t cycle, uint64_t period)
{
	return (cycle + period - 1) / period;
}

// ---- time: the Z80's cycles, and while it runs, where its slice started and how long it is ----

uint64_t g_time = 0;
bool g_running = false;
uint64_t g_slice_start = 0;
int g_slice_budget = 0;
uint64_t g_now_override = UINT64_MAX;       // while a timer fires, its own time

// ---- the timing model ----

constexpr int kCommandCycles = 11;          // the NMI's acknowledge
constexpr int kRepeatCycles = 21;           // another round of a block move

struct block_timing
{
	int cycles;
	uint16_t last;                          // the block's last instruction
	uint8_t length;                         // its length
	int extra;                              // its condition's longer way
};

struct
{
	bool on = false;
	std::map<uint16_t, block_timing> blocks;
	std::set<uint16_t> repeats;
	uint64_t clock = 0;                     // where the next block starts
	uint64_t access = 0;                    // when the current block's accesses happen
	uint64_t until = 0;
	bool stop = false;                      // the hook stopped the core at a block's start
	int stopped_at = -1;                    // and the block, which has not started
	bool command = false;                   // the NMI, until the Z80 takes it
	int previous = -1;                      // the instruction before this one
	int wait = -1;                          // the block that waits for the timer, if nothing takes time
	const block_timing *current = nullptr;
} g_model;

class sound_cpu : public ys::z80_device
{
public:
	explicit sound_cpu(const ys::machine_config &config) : ys::z80_device(config, "soundcpu", nullptr, uint32_t(kSoundClock)) {}
	int cycles_done() const { return g_slice_budget - cycles_left(); }
	// end the running slice early, with no more than 'left' cycles to go: how many it took off
	int cut_slice(int left)
	{
		const int taken = cycles_left() - left;
		if (taken <= 0)
			return 0;
		m_icount -= taken;
		m_cut += taken;
		return taken;
	}
	int run_slice(int cycles)
	{
		m_cut = 0;
		const int done = run(cycles);
		return done - m_cut;
	}

	// the timing model takes the NMI itself, as the core's take_nmi does
	void command_to(uint16_t handler)
	{
		m_sp.w = uint16_t(m_sp.w - 1);
		space(ys::AS_PROGRAM).write(m_sp.w, m_pc.b.h);
		m_sp.w = uint16_t(m_sp.w - 1);
		space(ys::AS_PROGRAM).write(m_sp.w, m_pc.b.l);
		m_pc.w = handler;
		m_iff1 = false;
		m_r++;
	}
	// back to the start of the instruction whose opcode the core was about to read as the slice ended (ksound.cpp's)
	void restart_at(uint16_t address)
	{
		m_pc.w = address;
		m_ref = 0xffff00;
	}

private:
	int m_cut = 0;
};

ys::machine_config g_config;
std::unique_ptr<sound_cpu> g_z80;
bool g_held = false;                // the Z80's reset line
uint8_t g_ram[kRamSize];
std::vector<uint32_t> g_left_out;            // the bytes of it that the hash takes as 0 (ys_leave_out)
uint8_t g_latch = 0;
bool g_latch_pending = false;
uint8_t g_executed[0x10000 / 8];
uint16_t g_instruction = 0;
bool g_record_rom_reads = false;
std::set<uint32_t> g_rom_read_set;
std::vector<uint32_t> g_rom_reads;

uint64_t now()
{
	if (g_now_override != UINT64_MAX)
		return g_now_override;
	if (g_model.on)
		return g_model.access;
	return g_running ? g_slice_start + uint64_t(g_z80->cycles_done()) : g_time;
}

// ---- a source's samples of the frame, left and right interleaved ----

struct samples
{
	uint64_t period;
	std::vector<float> data;
	uint64_t first = 0;             // the number of the first one in 'data'
	uint64_t made = 0;
	float last[2] = { 0, 0 };       // the last sample of the frames before

	void push(float left, float right)
	{
		data.push_back(left);
		data.push_back(right);
		made++;
	}
	float at(uint64_t cycle, int side) const
	{
		const uint64_t index = cycle / period;
		if (index < first || (index - first) * 2 >= data.size())
			return last[side];
		return data[size_t(index - first) * 2 + size_t(side)];
	}
	void next_frame()
	{
		if (!data.empty())
		{
			last[0] = data[data.size() - 2];
			last[1] = data[data.size() - 1];
		}
		first = made;
		data.clear();
	}
};
samples g_fm_samples{ kFmCycles };
samples g_pcm_samples{ kPcmCycles };

// ---- the YM2151, whose IRQ is the Z80's ----

class fm_chip : public ymfm::ymfm_interface
{
public:
	fm_chip() : m_chip(*this) { m_chip.reset(); }
	void catch_up(uint64_t cycle)
	{
		ymfm::ym2151::output_data output;
		for (const uint64_t due = samples_before(cycle, kFmCycles); g_fm_samples.made < due;)
		{
			m_chip.generate(&output);
			g_fm_samples.push(float(output.data[0]) * (1.0f / 32768.0f), float(output.data[1]) * (1.0f / 32768.0f));
			begin_notes();
		}
	}
	uint8_t read(int offset) { catch_up(now()); return m_chip.read(uint32_t(offset)); }
	void write(int offset, uint8_t data)
	{
		catch_up(now());
		if (offset == 0)
			m_register = data;
		else if (m_register == kKeyOn && g_model.wait >= 0 && put_off(data))
			return;
		m_chip.write(uint32_t(offset), data);
	}
	bool timer_done() { return (m_chip.read_status() & 1) != 0; }
	uint64_t next_timer() const { return std::min(m_deadline[0], m_deadline[1]); }
	void fire(uint64_t cycle)
	{
		while (next_timer() <= cycle)
		{
			const int number = m_deadline[0] <= m_deadline[1] ? 0 : 1;
			const uint64_t when = m_deadline[number];
			m_deadline[number] = UINT64_MAX;
			catch_up(when);
			g_now_override = when;
			m_engine->engine_timer_expired(uint32_t(number));
			g_now_override = UINT64_MAX;
		}
	}

	// ymfm_interface
	void ymfm_set_timer(uint32_t number, int32_t clocks) override
	{
		if (clocks < 0)
		{
			m_deadline[number] = UINT64_MAX;
			return;
		}
		m_deadline[number] = now() + uint64_t(clocks);
		// a running Z80 stops by then, for the timer to run out on time
		if (!g_model.on && g_running && g_now_override == UINT64_MAX && m_deadline[number] < g_slice_start + uint64_t(g_slice_budget))
		{
			const uint64_t at = g_slice_start + uint64_t(g_z80->cycles_done());
			g_slice_budget -= g_z80->cut_slice(m_deadline[number] > at ? int(m_deadline[number] - at) : 0);
		}
	}
	void ymfm_set_busy_end(uint32_t clocks) override { m_busy_until = now() + clocks; }
	bool ymfm_is_busy() override { return g_model.wait < 0 && now() < m_busy_until; }
	void ymfm_update_irq(bool asserted) override
	{
		if (!g_model.on)    // (the program never lets it in)
			g_z80->set_input_line(ys::INPUT_LINE_IRQ0, asserted ? ys::ASSERT_LINE : ys::CLEAR_LINE);
	}

private:
	static constexpr uint8_t kKeyOn = 8;
	// a note that begins in the sample its channel's last one was let go in: kept for the next one
	bool put_off(uint8_t data)
	{
		const size_t channel = data & 7;
		m_begins[channel] = 0;
		if ((data & 0x78) == 0)
			m_let_go[channel] = g_fm_samples.made;
		else if (m_let_go[channel] == g_fm_samples.made)
			m_begins[channel] = data;
		return m_begins[channel] != 0;
	}
	void begin_notes()
	{
		for (uint8_t &data : m_begins)
			if (data != 0)
			{
				m_chip.write(0, kKeyOn);
				m_chip.write(1, data);
				m_chip.write(0, m_register);
				data = 0;
			}
	}

	uint8_t m_register = 0;
	uint8_t m_begins[8] = {};
	uint64_t m_let_go[8] = { UINT64_MAX, UINT64_MAX, UINT64_MAX, UINT64_MAX, UINT64_MAX, UINT64_MAX, UINT64_MAX, UINT64_MAX };
	ymfm::ym2151 m_chip;
	uint64_t m_deadline[2] = { UINT64_MAX, UINT64_MAX };
	uint64_t m_busy_until = 0;
};
std::unique_ptr<fm_chip> g_fm;

// ---- the 315-5218, its stream pulled up to the present before each change ----

class pcm_chip : public ys::sega_315_5218_device
{
public:
	pcm_chip() : ys::sega_315_5218_device(g_config, "pcm", nullptr, uint32_t(kSoundClock)), m_map(this)
	{
		set_bank(BANK_12M | BANK_MASKF8);
		map(m_map);
		stream().m_before_change = [this]() { catch_up(now()); };
	}
	void catch_up(uint64_t cycle)
	{
		const uint64_t due = samples_before(cycle, kPcmCycles);
		if (due <= g_pcm_samples.made)
			return;
		const int count = int(due - g_pcm_samples.made);
		generate(count);
		for (int index = 0; index < count; index++)
			g_pcm_samples.push(stream().m_outputs[0][size_t(index)], stream().m_outputs[1][size_t(index)]);
	}
	uint8_t read(uint32_t offset) const { return m_map.read(offset); }
	void write(uint32_t offset, uint8_t data) const { m_map.write(offset, data); }

private:
	ys::address_map m_map;
};
std::unique_ptr<pcm_chip> g_pcm;

// ---- the Z80's map (sound_map and sound_portmap) ----

// what the Z80 writes to the chips, when asked for: the YM2151's register (or the 315-5218's address) and its value
std::vector<ys_chip_write> g_chip_writes;
bool g_record_chip_writes = false;
uint8_t g_fm_register = 0;

void note_chip_write(char chip, uint8_t where, uint8_t data)
{
	if (g_record_chip_writes)
		g_chip_writes.push_back({ double(now()) / double(kSoundClock), chip, where, data });
}

uint8_t memory_read(ys::offs_t address)
{
	address &= 0xFFFF;
	if (address < 0xF000)
		return game_sound[address];
	return address < 0xF800 ? g_pcm->read(address & 0xFF) : g_ram[address & 0x7FF];
}

uint8_t memory_data_read(ys::offs_t address)
{
	if (g_record_rom_reads && (address & 0xFFFF) < 0xF000)
		g_rom_read_set.insert(uint32_t(g_instruction) << 16 | (address & 0xFFFF));
	return memory_read(address);
}

void memory_write(ys::offs_t address, uint8_t data)
{
	address &= 0xFFFF;
	if (address >= 0xF800)
		g_ram[address & 0x7FF] = data;
	else if (address >= 0xF000)
	{
		note_chip_write('P', uint8_t(address), data);
		g_pcm->write(address & 0xFF, data);
	}
}

// (generic_latch_8_device: the NMI is up while a command waits to be read)
void set_latch_pending(bool pending)
{
	if (pending == g_latch_pending)
		return;
	g_latch_pending = pending;
	if (g_model.on)
	{
		g_model.command = g_model.command || pending;
		return;
	}
	g_z80->set_input_line(ys::INPUT_LINE_NMI, pending ? ys::ASSERT_LINE : ys::CLEAR_LINE);
}

uint8_t port_read(ys::offs_t port)
{
	port &= 0xFF;
	if (port < 0x40)
		return g_fm->read(int(port & 1));
	if (port < 0x80)
	{
		set_latch_pending(false);
		return g_latch;
	}
	return 0xFF;
}

void port_write(ys::offs_t port, uint8_t data)
{
	if ((port & 0xFF) >= 0x40)
		return;
	if (port & 1)
		note_chip_write('Y', g_fm_register, data);
	else
		g_fm_register = data;
	g_fm->write(int(port & 1), data);
}

// ---- the timing model's hook ----

void note_executed(uint16_t pc)
{
	g_executed[pc >> 3] |= uint8_t(1u << (pc & 7));
	g_instruction = pc;
}

// a block starts at 'pc': the timers due, the main CPU's command if one came in, then the block's time; or, at the
// time the main CPU is known to, the board takes over, and the block starts when the Z80 goes on
void start_block(uint16_t pc)
{
	for (;;)
	{
		if (g_model.clock >= g_model.until)
		{
			g_model.stop = true;
			g_model.stopped_at = pc;
			g_model.previous = -1;
			g_slice_budget -= g_z80->cut_slice(0);
			return;
		}
		g_fm->fire(g_model.clock);
		if (!g_model.command)
		{
			if (pc != g_model.wait || g_fm->timer_done())
				break;
			g_model.clock = std::min(g_fm->next_timer(), g_model.until);
			continue;
		}
		g_model.command = false;
		pc = 0x0066;
		g_z80->command_to(pc);
		note_executed(pc);
		g_model.previous = pc;
		g_model.clock += g_model.wait < 0 ? kCommandCycles : 0;
	}
	const auto found = g_model.blocks.find(pc);
	if (found == g_model.blocks.end())
		throw std::runtime_error("the Z80 starts a block the timing model does not have");
	g_model.current = &found->second;
	g_model.access = g_model.clock;
	g_model.clock += uint64_t(found->second.cycles);
}

void on_instruction(ys::offs_t address)
{
	const uint16_t pc = uint16_t(address);
	note_executed(pc);
	if (!g_model.on)
		return;
	const int previous = g_model.previous;
	g_model.previous = pc;
	if (previous == pc && g_model.repeats.count(pc))
	{
		g_model.clock += kRepeatCycles;
		return;
	}
	if (!g_model.blocks.count(pc))
		return;
	// the way the last block left: its condition's longer way adds its extra cycles
	const block_timing *last = g_model.current;
	if (last != nullptr && previous == last->last && pc != uint16_t(last->last + last->length))
		g_model.clock += uint64_t(last->extra);
	g_model.current = nullptr;
	start_block(pc);
}

// ---- running ----

// the timing model: every block that starts before 'until'
void run_model(uint64_t until)
{
	if (g_held)
		g_model.clock = std::max(g_model.clock, until);
	while (g_model.clock < until)
	{
		g_model.until = until;
		g_model.stop = false;
		if (g_model.stopped_at >= 0)
			g_z80->restart_at(uint16_t(g_model.stopped_at));
		g_model.stopped_at = -1;
		while (!g_model.stop)
		{
			g_slice_start = g_model.clock;
			g_slice_budget = 1 << 20;
			g_running = true;
			g_z80->run_slice(g_slice_budget);
			g_running = false;
		}
	}
	g_fm->fire(until);
}

// the Z80 begins again
void reset_z80(uint64_t cycle)
{
	g_z80->reset();
	g_model.command = false;
	g_model.previous = g_model.stopped_at = -1;
	g_model.current = nullptr;
	g_model.clock = std::max(g_model.clock, cycle);
}

void run_to(uint64_t until)
{
	if (g_model.on)
	{
		run_model(until);
		return;
	}
	while (g_time < until)
	{
		g_fm->fire(g_time);
		const uint64_t end = std::min(until, std::max(g_fm->next_timer(), g_time + 1));
		if (g_held)
		{
			g_time = end;
			continue;
		}
		g_slice_start = g_time;
		g_slice_budget = int(end - g_time);
		g_running = true;
		const int done = g_z80->run_slice(g_slice_budget);
		g_running = false;
		g_time += uint64_t(std::max(done, 0));
	}
	g_fm->fire(g_time);
}

struct mute_change
{
	uint64_t cycle;
	bool on;
};
std::vector<mute_change> g_mute_changes;    // the frame's
bool g_muted = false;                       // at the frame's start, then as it is
bool g_mute_line = false;

uint64_t g_fm_hash = 0, g_pcm_hash = 0;
std::vector<int16_t> g_mix;

uint64_t hash_bytes(const void *data, size_t size)
{
	uint64_t hash = 0xcbf29ce484222325ull;
	const uint8_t *bytes = static_cast<const uint8_t *>(data);
	for (size_t index = 0; index < size; index++)
		hash = (hash ^ bytes[index]) * 0x100000001b3ull;
	return hash;
}

} // namespace

void ys_start(uint64_t clock)
{
	g_board_clock = clock;
	ys::set_region("pcm", game_pcm, GAME_PCM_SIZE);
	g_z80 = std::make_unique<sound_cpu>(g_config);
	g_z80->space(ys::AS_PROGRAM).read = memory_read;
	g_z80->space(ys::AS_PROGRAM).write = memory_write;
	g_z80->space(ys::AS_PROGRAM).data_read = memory_data_read;
	g_z80->space(ys::AS_IO).read = port_read;
	g_z80->space(ys::AS_IO).write = port_write;
	g_z80->irq_vector = []() { return 0xff; };
	g_z80->instruction_hook = on_instruction;
	g_z80->start();
	g_z80->reset();
	g_fm = std::make_unique<fm_chip>();
	g_pcm = std::make_unique<pcm_chip>();
	static_cast<ys::device_t &>(*g_pcm).start();
}

void ys_reset(uint64_t time)
{
	run_to(z80_time(time));
	reset_z80(z80_time(time));
}

bool ys_use_timing(const char *path)
{
	std::ifstream file(path);
	std::string line;
	while (std::getline(file, line))
	{
		std::istringstream words(line);
		std::string kind;
		unsigned address = 0;
		words >> kind >> std::hex >> address;
		if (kind == "repeat")
			g_model.repeats.insert(uint16_t(address));
		else if (kind == "wait")
			g_model.wait = int(address);
		else if (kind == "block")
		{
			block_timing block{};
			unsigned last = 0, length = 0;
			words >> std::dec >> block.cycles >> std::hex >> last >> std::dec >> length >> block.extra;
			block.last = uint16_t(last);
			block.length = uint8_t(length);
			g_model.blocks[uint16_t(address)] = block;
		}
	}
	return g_model.on = !g_model.blocks.empty();
}

void ys_latch_write(uint64_t time, uint8_t data)
{
	run_to(z80_time(time));
	g_latch = data;
	set_latch_pending(true);
}

void ys_hold_reset(uint64_t time, bool held)
{
	run_to(z80_time(time));
	if (g_held && !held)
		reset_z80(z80_time(time));
	g_held = held;
}

void ys_mute(uint64_t time, bool on)
{
	if (on != g_mute_line)
		g_mute_changes.push_back({ z80_time(time), on });
	g_mute_line = on;
}

void ys_end_frame(uint64_t time)
{
	const uint64_t cycle = z80_time(time);
	run_to(cycle);
	g_fm->catch_up(cycle);
	g_pcm->catch_up(cycle);
	g_fm_hash = hash_bytes(g_fm_samples.data.data(), g_fm_samples.data.size() * sizeof(float));
	g_pcm_hash = hash_bytes(g_pcm_samples.data.data(), g_pcm_samples.data.size() * sizeof(float));

	// the mix at the YM2151's rate: 0.30 of it and 0.70 of the samples, on the side they are on
	g_mix.clear();
	size_t change = 0;
	for (size_t index = 0; index < g_fm_samples.data.size() / 2; index++)
	{
		const uint64_t at = (g_fm_samples.first + index) * kFmCycles;
		while (change < g_mute_changes.size() && g_mute_changes[change].cycle <= at)
			g_muted = g_mute_changes[change++].on;
		for (int side = 0; side < 2; side++)
		{
			const float mixed = 0.30f * g_fm_samples.data[index * 2 + size_t(side)] + 0.70f * g_pcm_samples.at(at, side);
			g_mix.push_back(g_muted ? int16_t(0) : int16_t(std::clamp(int(mixed * 32768.0f), -32768, 32767)));
		}
	}
	g_mute_changes.clear();
	g_muted = g_mute_line;
	g_fm_samples.next_frame();
	g_pcm_samples.next_frame();
}

uint64_t ys_fm_hash() { return g_fm_hash; }
void ys_record_chip_writes() { g_record_chip_writes = true; }
const std::vector<ys_chip_write> &ys_chip_writes() { return g_chip_writes; }

uint64_t ys_pcm_hash() { return g_pcm_hash; }
// (on the decompiled program's time, without the Z80's stack, which its C does not have)
uint64_t ys_ram_hash()
{
	static uint8_t ram[kRamSize];
	std::copy(std::begin(g_ram), std::end(g_ram), ram);
	for (const uint32_t place : g_left_out)
		ram[place] = 0;
	return hash_bytes(ram, g_model.on ? kStackStart : kRamSize);
}

void ys_leave_out(uint32_t first, uint32_t count)
{
	for (uint32_t index = 0; index < count; index++)
		g_left_out.push_back((first + index) % kRamSize);
}
const uint8_t *ys_ram() { return g_ram; }

const int16_t *ys_frame_mix(size_t *count)
{
	*count = g_mix.size();
	return g_mix.data();
}

uint32_t ys_mix_rate() { return uint32_t(kSoundClock / kFmCycles); }
const uint8_t *ys_executed() { return g_executed; }
void ys_record_rom_reads() { g_record_rom_reads = true; }

const uint32_t *ys_rom_reads(size_t *count)
{
	g_rom_reads.assign(g_rom_read_set.begin(), g_rom_read_set.end());
	*count = g_rom_reads.size();
	return g_rom_reads.data();
}
