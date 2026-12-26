/**
 *    Name:        yref.cpp
 *    Description: reference of Sega's Y-Board: the original programs of its three 68000s and its Z80 on MAME's
 *                 cores, a hash of the state, the picture and the sound a frame, and what the programs did
 *    Version:     0.1.0
 *    Created:     22-12-2026
 *    Modified:    26-12-2026
 *    Author:      Sebastian Toyos
 *
 *    license:BSD-3-Clause
 *    The board is segaybd.cpp's (MAME 0.289, Aaron Giles, BSD-3-Clause): its maps, interrupts, resets, latch and
 *    watchdog, written here; its chips are MAME's own code (io/yio.cpp, video/yvideo.cpp, sound/ysound.cpp). The
 *    68000s are MAME's cycle by cycle core (konami/reference/mame/m68000); MAME's own driver runs this board on
 *    Musashi's, which counts whole instructions, so the two may take their turns some cycles apart.
 *
 *    Time is counted in cycles of the 68000s (12.5 MHz) from power on; a frame is 262 lines at 60 Hz. The three
 *    CPUs take turns of --quantum cycles (2083, MAME's 6000 turns a second, by default), of 4 cycles during the
 *    50 microseconds after an interrupt, and what the main CPU does to the others (their resets, the sound's
 *    latch) ends its turn, as MAME synchronizes them. Frame N ends as VBLANK starts (line 223): there its state is
 *    hashed; its picture is drawn on line 224. The script's events of frame N + 1 come after it: MAME's ports
 *    change there too, and the main CPU reads them on lines 223 and 261.
 *
 *    --hashes writes "FRAME MAIN SUBX SUBY SHARED VIDEO IO" a frame (the work RAM of each 68000, the shared RAM,
 *    the video memories, the I/O and arithmetic chips); --video-hashes "FRAME PICTURE"; --sound-hashes "FRAME
 *    YM2151 PCM RAM". --dump writes the memories at the end of those frames, a file each, big endian;
 *    --video-dump those pictures as PNG; --sound-wav the sound mixed.
 *    --trace DIR writes for main, subx, suby and sound the addresses they ran (DIR/main.txt...), and for the
 *    68000s those a call reached (DIR/main_calls.txt) and where each computed jump went (main_jumps.txt: FROM TO),
 *    and how many cycles each instruction took (main_cycles.txt).
 *    --rom-reads DIR writes the bytes of its ROM each program reads as data (DIR/main_reads.txt...): "PC FIRST-LAST";
 *    the 68000s' vectors, which the CPU reads by itself, are left out.
 *    --shared FILE writes who reads and writes the shared RAM: "FIRST-LAST READERS WRITERS" with m, x and y for
 *    the CPUs, and then, by CPU and instruction, what it reads and writes there.
 *    --watch CPU FIRST-LAST prints that CPU's writes there. --sound-commands writes "FRAME COMMAND" lines;
 *    --sound-writes what the Z80 writes to its chips. --sound-timing FILE runs the Z80 on the decompiled sound program's
 *    time (build/sound/timing.txt), and leaves its stack out of the RAM's hash. --instructions CPU FIRST-LAST prints the instructions that CPU
 *    runs in those frames, "CYCLE PC". --mame-cycles gives some instructions the cycles MAME's driver gives them, to
 *    compare with MAME: a frame's work then ends where MAME's does.
 *    --timing frames runs the programs as the decompiled game does (game/timing.h, the game's): instructions take no
 *    time, and the board moves on only where the three programs wait; the hashes leave their stacks out. --stacks
 *    says how far down each stack went. --unread FILE leaves out of the hashes the bytes it lists, which the programs write and
 *    never read ("CPU FIRST COUNT EVERY TIMES" a line, hexadecimal).
 */
#include "emu.h"
#include "m68000.h"

#include "io/yio.h"
#include "sound/ysound.h"
#include "video/yvideo.h"

#include "game/data.h"
#include "game/extract.h"
#include "game/timing.h"
#include "yboard/inputs.h"
#include "yboard/script.h"

#include <algorithm>
#include <array>
#include <cinttypes>
#include <cstdio>
#include <cstring>
#include <fstream>
#include <functional>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <vector>

namespace {

enum { MAIN, SUBX, SUBY, CPUS };
constexpr const char *kCpuNames[CPUS] = { "main", "subx", "suby" };

constexpr uint64_t kClock = 12500000;
constexpr uint64_t kFrameRate = 60;
constexpr int kLines = 262;
constexpr int kTimerLine = 170;                             // the level 2 interrupt's
constexpr int kVblankLine = 223;                            // the level 4 one's
constexpr uint64_t kQuantum = kClock / 6000;
constexpr uint64_t kInterruptQuantum = 4;
constexpr uint64_t kInterruptQuantumCycles = kClock / 20000;    // 50 us
constexpr uint32_t kAddressMask = 0x1FFFFF;

// ---- the board's memories, in words of the host's order ----

struct board_memories
{
	std::array<std::vector<uint16_t>, CPUS> rom;
	uint16_t shared[0x8000];
	uint16_t main_ram[0x8000];
	uint16_t subx_ram[0x4000];      // 1F8000-1FFFFF: from 1FC000 on it is the one kept by battery
	uint16_t suby_ram[0x8000];
	uint16_t ysprites[0x8000];
	uint16_t rotate[0x400];
	uint16_t bsprites[0x800];
	uint16_t palette[0x2000];
};
board_memories g_board;

// ---- time ----

uint64_t g_time = 0;                    // where the three CPUs are, all of them
uint64_t g_quantum = kQuantum;
uint64_t g_short_turns_until = 0;
uint64_t g_frame = 0;
bool g_frame_timing = false;              // --timing frames

// the first cycle of a line, counting from power on
uint64_t line_start(uint64_t line)
{
	return (line * kClock + kLines * kFrameRate - 1) / (kLines * kFrameRate);
}

// ---- the CPUs ----

class board_cpu : public m68000_device
{
public:
	board_cpu() : m68000_device(m_config, "cpu", nullptr, uint32_t(kClock)) {}
	uint32_t pc() const { return m_ipc & 0xFFFFFF; }

	// runs 'cycles' from 'start', or until end_turn: how many it ran. A turn ends between two instructions, as with a
	// core that counts them whole: the one that goes over the end is finished, and the next turn is that much shorter
	uint64_t turn(uint64_t start, uint64_t cycles)
	{
		if (m_over >= cycles)
		{
			m_over -= cycles;
			return cycles;
		}
		const uint64_t already = m_over;
		m_start = start + already;
		m_turn = cycles - already;
		m_budget = int(m_turn) + kLongestInstruction;
		m_over = 0;
		m_running = true;
		try
		{
			run(m_budget);
		}
		catch (const turn_done &)
		{
		}
		m_running = false;
		return already + m_turn;
	}
	bool running() const { return m_running; }
	uint64_t present() const { return m_start + elapsed(); }
	void end_turn() { m_turn = std::min(m_turn, elapsed()); }
	// an instruction is about to start: not if the turn is over
	void before_instruction()
	{
		if (m_running && elapsed() >= m_turn)
		{
			m_over = elapsed() - m_turn;
			throw turn_done();
		}
	}
	void forget_turn() { m_over = 0; }

	// frame timing: runs until pause(), which an instruction that is about to start calls; false if it never comes
	bool run_to_pause()
	{
		m_budget = 200000000;
		m_paused = false;
		m_running = true;
		try
		{
			run(m_budget);
		}
		catch (const turn_done &)
		{
		}
		m_running = false;
		return m_paused;
	}
	void pause()
	{
		m_paused = true;
		throw turn_done();
	}
	// the interrupt whose line has just gone up comes before the instruction it is paused at
	void take_interrupt_first()
	{
		if (m_int_next_state)
			m_inst_state = m_next_state = m_int_next_state;
	}
	int mask() const { return m_sr >> 8 & 7; }
	uint32_t stack_pointer() const { return m_da[m_sp] & 0xFFFFFF; }

	// --mame-cycles: this instruction's cycles as MAME's driver counts them, with Musashi's core. Of what these
	// programs run, it gives less to addq.w on an address register and to the shifts of a data register
	// (nothing for each bit), and more to tas in memory and to bset, bclr and bchg on a register's low word
	void take_musashi_cycles(uint16_t opcode, uint16_t next)
	{
		if ((opcode & 0xF1F8) == 0x5048)
			m_icount += 4;
		else if ((opcode & 0xF000) == 0xE000 && (opcode & 0x00C0) != 0x00C0)
		{
			const int field = (opcode >> 9) & 7;
			m_icount += 2 * int((opcode & 0x20) ? m_da[field] & 63 : (field ? field : 8));
		}
		else if ((opcode & 0xFFC0) == 0x4AC0 && (opcode & 0x38) != 0)
			m_icount -= 4;
		else if (((opcode & 0xFF38) == 0x0800 && (opcode & 0xC0) != 0 && (next & 31) < 16)
			|| ((opcode & 0xF138) == 0x0100 && (opcode & 0xC0) != 0 && (m_da[(opcode >> 9) & 7] & 31) < 16))
			m_icount -= 2;
	}

private:
	static inline machine_config m_config;
	static constexpr int kLongestInstruction = 1000;    // and more: with its exception, or a reset
	struct turn_done {};
	uint64_t elapsed() const { return uint64_t(m_budget - m_icount); }
	uint64_t m_start = 0;
	uint64_t m_turn = 0;    // its cycles, the last instruction's rest left out
	uint64_t m_over = 0;    // what the last turn's last instruction took of the next one
	int m_budget = 0;
	bool m_running = false;
	bool m_paused = false;
};

struct cpu_state
{
	board_cpu cpu;
	bool held = false;                              // its reset line
	int irq_level = 0;
	uint32_t previous_pc = 0xFFFFFFFF;
	uint64_t instructions = 0;
	uint64_t previous_cycle = 0;
	// frame timing
	int wait = GAME_NO_WAIT;                        // where it stopped; no wait: it can go on
	int let_through = 0;                            // the instruction it stopped at goes on now, so many times
	int waiting_at = GAME_NO_WAIT;                  // the wait it is at, and the frame it came to it
	uint64_t waiting_since = 0;
	int handling = 0;                               // the interrupt's level it is taking
	uint32_t deepest = 0x1000000;                   // its stack
	std::map<uint32_t, std::map<uint32_t, uint64_t>> cycles;    // --trace: by address, how long it took and how many times
	std::vector<uint8_t> executed = std::vector<uint8_t>((kAddressMask + 1) / 8);
	std::vector<uint8_t> called = std::vector<uint8_t>((kAddressMask + 1) / 8);
	std::set<std::pair<uint32_t, uint32_t>> jumps;
	std::unordered_set<uint64_t> rom_reads;         // pc << 24 | address
	std::set<std::pair<uint32_t, uint32_t>> unmapped;    // pc, address
};
cpu_state *g_cpus = nullptr;

uint64_t present()
{
	return !g_frame_timing && g_cpus && g_cpus[MAIN].cpu.running() ? g_cpus[MAIN].cpu.present() : g_time;
}

// what the main CPU does to the rest of the board waits for them to reach the moment it did it
std::vector<std::function<void ()>> g_pending;

void synchronize(std::function<void ()> action)
{
	// (with frame timing the others are at a wait of theirs)
	if (!g_frame_timing && g_cpus && g_cpus[MAIN].cpu.running())
	{
		g_pending.push_back(std::move(action));
		g_cpus[MAIN].cpu.end_turn();
	}
	else
		action();
}

// ---- the I/O chip's outputs ----

std::vector<std::pair<uint64_t, uint8_t>> g_sound_commands;

void hold_reset(int cpu, bool held)
{
	cpu_state &state = g_cpus[cpu];
	if (state.held && !held)
	{
		state.cpu.reset();
		state.cpu.forget_turn();
		state.wait = GAME_NO_WAIT;
		state.let_through = 0;
		state.handling = 0;
	}
	state.held = held;
}

void cabinet_output(uint8_t) {}

void misc_output(uint8_t data)
{
	const uint64_t line = present() * kLines * kFrameRate / kClock;
	yv_display_enable(data & 0x80, int(line % kLines));
	yio_watchdog_clock((data >> 5) & 1);
	const uint64_t when = present();
	synchronize([data, when]() {
		ys_hold_reset(when, !(data & 0x10));
		hold_reset(SUBX, data & 0x08);
		hold_reset(SUBY, data & 0x04);
	});
}

void lamp_output(uint8_t data)
{
	ys_mute(present(), !(data & 0x80));
}

// ---- the maps ----

std::unordered_set<uint64_t> g_shared_uses;     // --shared: cpu << 40 | write << 39 | pc << 16 | word
bool g_record_shared = false;
bool g_record_rom_reads = false;
int g_watch_cpu = -1;
uint32_t g_watch_first = 0, g_watch_last = 0;

void note_shared(int cpu, bool write, uint32_t address)
{
	if (g_record_shared)
		g_shared_uses.insert(uint64_t(cpu) << 40 | uint64_t(write) << 39 | uint64_t(g_cpus[cpu].cpu.pc()) << 16
			| ((address & 0xFFFF) >> 1));
}

uint16_t unmapped(int cpu, uint32_t address)
{
	if (g_cpus[cpu].unmapped.size() < 1000)
		g_cpus[cpu].unmapped.emplace(g_cpus[cpu].cpu.pc(), address);
	return 0xFFFF;
}

// the RAM of a CPU's own at an address, or null
template <int Cpu>
uint16_t *own_ram(uint32_t address)
{
	const uint32_t word = (address & 0xFFFF) >> 1;
	if constexpr (Cpu == MAIN)
		return address >= 0x1F0000 ? &g_board.main_ram[word] : nullptr;
	if constexpr (Cpu == SUBX)
	{
		if (address >= 0x1F8000)
			return &g_board.subx_ram[word & 0x3FFF];
		return address >= 0x180000 && address < 0x190000 ? &g_board.ysprites[word] : nullptr;
	}
	if constexpr (Cpu == SUBY)
	{
		if (address >= 0x1F0000)
			return &g_board.suby_ram[word];
		if (address >= 0x180000 && address < 0x188000)
			return &g_board.rotate[word & 0x3FF];
		if (address >= 0x188000 && address < 0x190000)
			return &g_board.bsprites[word & 0x7FF];
		return nullptr;
	}
}

template <int Cpu>
u16 bus_read(offs_t address, u16 mem_mask)
{
	address &= kAddressMask;
	if (address < (Cpu == MAIN ? 0x80000u : 0x40000u))
	{
		if (g_record_rom_reads && !g_reading_instructions && address >= 0x100)
		{
			const uint64_t pc = uint64_t(g_cpus[Cpu].cpu.pc()) << 24;
			if (mem_mask & 0xFF00)
				g_cpus[Cpu].rom_reads.insert(pc | address);
			if (mem_mask & 0x00FF)
				g_cpus[Cpu].rom_reads.insert(pc | (address + 1));
		}
		return address < 0x40000 ? g_board.rom[Cpu][address >> 1] : 0;
	}
	if (const uint16_t *ram = own_ram<Cpu>(address))
		return *ram;
	if (address >= 0xC0000 && address < 0xD0000)
	{
		note_shared(Cpu, false, address);
		return g_board.shared[(address & 0xFFFF) >> 1];
	}
	if (address >= 0x80000 && address < 0x82000)
		return yio_multiplier_read(Cpu, (address & 7) >> 1);
	if (address >= 0x84000 && address < 0x86000)
		return yio_divider_read(Cpu, (address & 0x1F) >> 1);
	if constexpr (Cpu == MAIN)
	{
		if (address >= 0x100000 && address < 0x100020)
			return u16(0xFF00 | ((mem_mask & 0x00FF) ? yio_ports_read((address & 0x1F) >> 1) : 0xFF));
		if (address >= 0x100040 && address < 0x100048)
			return u16(0xFF00 | ((mem_mask & 0x00FF) ? yio_adc_read() : 0xFF));
	}
	if constexpr (Cpu == SUBY)
	{
		if (address >= 0x190000 && address < 0x198000)
			return g_board.palette[(address & 0x3FFF) >> 1];
		if (address >= 0x198000 && address < 0x1A0000)
			return yv_rotate_control_read();
	}
	return unmapped(Cpu, address);
}

template <int Cpu>
void bus_write(offs_t address, u16 data, u16 mem_mask)
{
	address &= kAddressMask;
	if (Cpu == g_watch_cpu && address >= (g_watch_first & ~1u) && address <= g_watch_last)
		std::printf("frame %" PRIu64 " cycle %" PRIu64 " %s %06X: %06X = %04X mask %04X\n", g_frame,
			g_cpus[Cpu].cpu.present(), kCpuNames[Cpu], g_cpus[Cpu].cpu.pc(), address, data, mem_mask);
	if (uint16_t *ram = own_ram<Cpu>(address))
	{
		*ram = u16((*ram & ~mem_mask) | (data & mem_mask));
		return;
	}
	if (address >= 0xC0000 && address < 0xD0000)
	{
		note_shared(Cpu, true, address);
		uint16_t &word = g_board.shared[(address & 0xFFFF) >> 1];
		word = u16((word & ~mem_mask) | (data & mem_mask));
		return;
	}
	if (address >= 0x80000 && address < 0x82000)
		return yio_multiplier_write(Cpu, (address & 7) >> 1, data, mem_mask);
	if (address >= 0x84000 && address < 0x86000)
		return yio_divider_write(Cpu, (address & 0x1F) >> 1, data, mem_mask);
	if constexpr (Cpu == MAIN)
	{
		if (address >= 0x82000 && address < 0x84000 && (mem_mask & 0x00FF))
		{
			const uint64_t when = present();
			g_sound_commands.emplace_back(g_frame, uint8_t(data));
			// (nothing comes back from the sound board, so the other 68000s need not catch up)
			ys_latch_write(when, uint8_t(data));
			return;
		}
		if (address >= 0x100000 && address < 0x100020 && (mem_mask & 0x00FF))
			return yio_ports_write((address & 0x1F) >> 1, uint8_t(data));
		if (address >= 0x100040 && address < 0x100048 && (mem_mask & 0x00FF))
			return yio_adc_select((address & 7) >> 1);
	}
	if constexpr (Cpu == SUBY)
	{
		if (address >= 0x190000 && address < 0x198000)
			return yv_palette_write((address & 0x3FFF) >> 1, data, mem_mask);
	}
	unmapped(Cpu, address);
}

int g_turn_of = MAIN;                               // the CPU that runs, with frame timing

u16 acknowledge(offs_t address, u16)
{
	if (g_frame_timing)
		g_cpus[g_turn_of].handling = -g_cpus[g_turn_of].irq_level;
	return u16(0x18 + ((address >> 1) & 7));
}

// ---- what the programs run ----

void mark(std::vector<uint8_t> &bits, uint32_t address)
{
	address &= kAddressMask;
	bits[address >> 3] |= uint8_t(1u << (address & 7));
}

bool g_mame_cycles = false;
bool g_record_cycles = false;
int g_timed_cpu = -1;    // --instructions: the CPU and the frames whose instructions are printed
uint64_t g_timed_first = 0, g_timed_last = 0;

uint8_t read_byte(int cpu, uint32_t address)
{
	const u16 mask = (address & 1) ? 0x00FF : 0xFF00;
	const offs_t even = address & ~1u;
	const u16 word = cpu == MAIN ? bus_read<MAIN>(even, mask) : cpu == SUBX ? bus_read<SUBX>(even, mask) : bus_read<SUBY>(even, mask);

	return uint8_t((address & 1) ? word : word >> 8);
}

// with frame timing: a program stops where an interrupt's handler has gone back, and at a wait for what has not come
void stop_at_waits(int cpu, uint32_t pc)
{
	cpu_state &state = g_cpus[cpu];

	if (state.handling < 0)
	{
		// its handler's first instruction: one for each interrupt, so its line goes down here
		state.handling = -state.handling;
		state.let_through = 0;
		state.cpu.set_input_line(state.handling, CLEAR_LINE);
	}
	else if (state.handling && state.cpu.mask() < state.handling)
	{
		state.handling = 0;
		state.wait = GAME_NO_WAIT;
		state.cpu.pause();
	}
	else if (state.let_through)
		state.let_through--;
	else
	{
		const int wait = game_wait_at(cpu, pc);
		if (wait && wait != state.waiting_at)
		{
			state.waiting_at = wait;
			state.waiting_since = g_frame;
		}
		if (wait && game_wait_idle(cpu, wait, g_frame - state.waiting_since, read_byte))
		{
			state.wait = wait;
			state.cpu.pause();
		}
		if (wait)
			state.waiting_at = GAME_NO_WAIT;
	}
}

template <int Cpu>
void on_instruction(offs_t pc)
{
	cpu_state &state = g_cpus[Cpu];
	if (g_frame_timing)
		stop_at_waits(Cpu, pc & kAddressMask);
	else
		state.cpu.before_instruction();
	state.deepest = std::min(state.deepest, state.cpu.stack_pointer() ? state.cpu.stack_pointer() : 0x1000000u);
	state.instructions++;
	if (Cpu == g_timed_cpu && g_frame >= g_timed_first && g_frame <= g_timed_last)
		std::printf("%" PRIu64 " %06X\n", state.cpu.present(), pc & 0xFFFFFF);
	if (g_mame_cycles && pc < 0x40000)
		state.cpu.take_musashi_cycles(g_board.rom[Cpu][pc >> 1], g_board.rom[Cpu][(pc >> 1) + 1]);
	mark(state.executed, pc);
	const uint64_t cycle = state.cpu.present();
	if (g_record_cycles && state.previous_pc < 0x40000)
		state.cycles[state.previous_pc][uint32_t(cycle - state.previous_cycle)]++;
	state.previous_cycle = cycle;
	if (state.previous_pc < 0x40000)
	{
		const uint16_t opcode = g_board.rom[Cpu][state.previous_pc >> 1];
		if ((opcode & 0xFFC0) == 0x4E80 || (opcode & 0xFF00) == 0x6100)    // jsr, bsr
			mark(state.called, pc);
		// jmp or jsr through a register: (An), (d16,An), (d8,An,Xn), (d8,PC,Xn)
		const int mode = (opcode >> 3) & 7;
		if (((opcode & 0xFFC0) == 0x4E80 || (opcode & 0xFFC0) == 0x4EC0)
			&& (mode == 2 || mode == 5 || mode == 6 || (opcode & 0x3F) == 0x3B))
			state.jumps.emplace(state.previous_pc, pc & kAddressMask);
	}
	state.previous_pc = pc & kAddressMask;
}

// ---- running ----

void set_interrupt(int level)
{
	for (int cpu = 0; cpu < CPUS; cpu++)
	{
		cpu_state &state = g_cpus[cpu];
		if (state.irq_level)
			state.cpu.set_input_line(state.irq_level, CLEAR_LINE);
		if (level)
			state.cpu.set_input_line(level, ASSERT_LINE);
		state.irq_level = level;
	}
	if (level)
		g_short_turns_until = g_time + kInterruptQuantumCycles;
}

void run_to(uint64_t target)
{
	while (g_time < target)
	{
		const uint64_t quantum = g_time < g_short_turns_until ? std::min(kInterruptQuantum, g_quantum) : g_quantum;
		uint64_t cycles = std::min(target - g_time, quantum);
		cycles = g_cpus[MAIN].cpu.turn(g_time, cycles);
		for (int cpu : { SUBX, SUBY })
			if (!g_cpus[cpu].held && cycles)
				g_cpus[cpu].cpu.turn(g_time, cycles);
		g_time += cycles;
		std::vector<std::function<void ()>> actions;
		actions.swap(g_pending);
		for (const auto &action : actions)
			action();
	}
}

// ---- frame timing (game/timing.h) ----

void run_one(int cpu)
{
	g_turn_of = cpu;
	if (!g_cpus[cpu].cpu.run_to_pause())
	{
		char text[80];
		std::snprintf(text, sizeof(text), "%s goes on without waiting, at %06X", kCpuNames[cpu], g_cpus[cpu].cpu.pc());
		throw std::runtime_error(text);
	}
}

// the programs, until the three wait for something that has not come
void run_to_waits()
{
	for (bool went_on = true; went_on;)
	{
		went_on = false;
		for (int cpu = 0; cpu < CPUS; cpu++)
		{
			cpu_state &state = g_cpus[cpu];
			if (state.held || (state.wait && game_wait_idle(cpu, state.wait, g_frame - state.waiting_since, read_byte)))
				continue;
			run_one(cpu);
			went_on = true;
		}
	}
}

// an interrupt's handlers, one program after the other
void interrupt(int level)
{
	for (int cpu = 0; cpu < CPUS; cpu++)
	{
		cpu_state &state = g_cpus[cpu];
		if (state.held)
			continue;
		state.irq_level = level;
		state.cpu.set_input_line(level, ASSERT_LINE);
		// (it looks once more at what it waits for, and then the interrupt comes: but a time is not looked at)
		if (state.wait == GF2_LONG_TEST_WAIT)
			state.cpu.take_interrupt_first();
		else
			state.let_through = state.wait == GF2_STOP ? 2 : 1;     // (STOP, and then the wait it is itself)
		run_one(cpu);
		state.cpu.set_input_line(level, CLEAR_LINE);
		state.irq_level = 0;
	}
}

void reset_board()
{
	g_pending.clear();
	yio_reset();
	for (int cpu = 0; cpu < CPUS; cpu++)
	{
		g_cpus[cpu].cpu.reset();
		g_cpus[cpu].wait = GAME_NO_WAIT;
		g_cpus[cpu].handling = 0;
	}
	ys_reset(g_time);
}

// ---- what comes out ----

constexpr uint64_t kHashStart = 0xcbf29ce484222325ull;

uint64_t hash_words(const uint16_t *words, size_t count, uint64_t hash = kHashStart)
{
	for (size_t index = 0; index < count; index++)
	{
		hash = (hash ^ (words[index] >> 8)) * 0x100000001b3ull;
		hash = (hash ^ (words[index] & 0xFF)) * 0x100000001b3ull;
	}
	return hash;
}

std::vector<uint32_t> g_unread[CPUS];       // the bytes of each work RAM that no instruction reads (--unread)

// a program's work RAM: with frame timing, without its stack, which is at its end; and without those bytes
uint64_t hash_ram(int cpu, const uint16_t *words, size_t count)
{
	count = g_frame_timing ? count - (0x1000000u - game_stack_start(cpu)) / 2 : count;
	if (g_unread[cpu].empty())
		return hash_words(words, count);
	std::vector<uint16_t> kept(words, words + count);
	for (const uint32_t place : g_unread[cpu])
		if (place / 2 < count)
			kept[place / 2] &= place & 1 ? 0xFF00 : 0x00FF;
	return hash_words(kept.data(), count);
}

// the bytes of the work RAM that --unread leaves out: "CPU FIRST COUNT EVERY TIMES" a line, hexadecimal
bool read_unread(const std::string &path)
{
	std::ifstream file(path);
	std::string line;
	if (!file)
		return false;
	while (std::getline(file, line))
	{
		std::istringstream words(line);
		std::string name;
		uint32_t first, count, every, times;
		if (line.empty() || line[0] == '#')
			continue;
		if (!(words >> name >> std::hex >> first >> count >> every >> times))
			return false;
		const auto cpu = std::find(std::begin(kCpuNames), std::end(kCpuNames), name);
		if (cpu == std::end(kCpuNames))
			return false;
		for (uint32_t time = 0; time < times; time++)
			for (uint32_t index = 0; index < count; index++)
				g_unread[cpu - std::begin(kCpuNames)].push_back(first + time * every + index);
	}
	return true;
}

std::string state_hashes()
{
	uint64_t video = hash_words(g_board.ysprites, std::size(g_board.ysprites));
	video = hash_words(g_board.rotate, std::size(g_board.rotate), video);
	video = hash_words(yv_rotate_copy(), 0x400, video);
	video = hash_words(g_board.bsprites, std::size(g_board.bsprites), video);
	video = hash_words(g_board.palette, std::size(g_board.palette), video);
	char line[160];
	std::snprintf(line, sizeof(line), "%016" PRIx64 " %016" PRIx64 " %016" PRIx64 " %016" PRIx64 " %016" PRIx64 " %016" PRIx64,
		hash_ram(MAIN, g_board.main_ram, std::size(g_board.main_ram)), hash_ram(SUBX, g_board.subx_ram, std::size(g_board.subx_ram)),
		hash_ram(SUBY, g_board.suby_ram, std::size(g_board.suby_ram)), hash_words(g_board.shared, std::size(g_board.shared)),
		video, yio_state_hash(kHashStart ^ uint64_t(yv_display_enabled()), !g_frame_timing));   // (the C has * and /)
	return line;
}

void write_words(const std::string &path, const uint16_t *words, size_t count)
{
	std::vector<char> bytes(count * 2);
	for (size_t index = 0; index < count; index++)
	{
		bytes[index * 2] = char(words[index] >> 8);
		bytes[index * 2 + 1] = char(words[index]);
	}
	std::ofstream(path, std::ios::binary).write(bytes.data(), std::streamsize(bytes.size()));
}

void dump_frame(const std::string &folder)
{
	const struct { const char *name; const uint16_t *words; size_t count; } memories[] = {
		{ "main_ram", g_board.main_ram, std::size(g_board.main_ram) }, { "subx_ram", g_board.subx_ram, std::size(g_board.subx_ram) },
		{ "suby_ram", g_board.suby_ram, std::size(g_board.suby_ram) }, { "shared", g_board.shared, std::size(g_board.shared) },
		{ "ysprites", g_board.ysprites, std::size(g_board.ysprites) }, { "rotate", g_board.rotate, std::size(g_board.rotate) },
		{ "rotate_copy", yv_rotate_copy(), 0x400 }, { "bsprites", g_board.bsprites, std::size(g_board.bsprites) },
		{ "palette", g_board.palette, std::size(g_board.palette) } };
	for (const auto &memory : memories)
		write_words(folder + "/" + std::to_string(g_frame) + "_" + memory.name + ".bin", memory.words, memory.count);
}

// a PNG with its pixels stored, not compressed
void write_png(const std::string &path, const uint32_t *pixels)
{
	std::vector<uint8_t> file = { 0x89, 'P', 'N', 'G', 13, 10, 26, 10 };
	auto put32 = [](std::vector<uint8_t> &out, uint32_t value) { for (int shift = 24; shift >= 0; shift -= 8) out.push_back(uint8_t(value >> shift)); };
	auto chunk = [&](const char *type, const std::vector<uint8_t> &data) {
		put32(file, uint32_t(data.size()));
		const size_t start = file.size();
		file.insert(file.end(), type, type + 4);
		file.insert(file.end(), data.begin(), data.end());
		uint32_t crc = 0xFFFFFFFF;
		for (size_t index = start; index < file.size(); index++)
		{
			crc ^= file[index];
			for (int bit = 0; bit < 8; bit++)
				crc = (crc >> 1) ^ (0xEDB88320u & (0u - (crc & 1)));
		}
		put32(file, ~crc);
	};
	std::vector<uint8_t> header, raw, packed = { 0x78, 0x01 };
	put32(header, YV_WIDTH);
	put32(header, YV_HEIGHT);
	header.insert(header.end(), { 8, 2, 0, 0, 0 });
	for (int y = 0; y < YV_HEIGHT; y++)
	{
		raw.push_back(0);
		for (int x = 0; x < YV_WIDTH; x++)
			for (int shift : { 16, 8, 0 })
				raw.push_back(uint8_t(pixels[y * YV_WIDTH + x] >> shift));
	}
	uint32_t a = 1, b = 0;
	for (const uint8_t byte : raw)
	{
		a = (a + byte) % 65521;
		b = (b + a) % 65521;
	}
	for (size_t at = 0; at < raw.size();)
	{
		const size_t size = std::min<size_t>(raw.size() - at, 0xFFFF);
		packed.push_back(at + size == raw.size());
		for (const size_t value : { size, ~size })
		{
			packed.push_back(uint8_t(value));
			packed.push_back(uint8_t(value >> 8));
		}
		packed.insert(packed.end(), raw.begin() + ptrdiff_t(at), raw.begin() + ptrdiff_t(at + size));
		at += size;
	}
	put32(packed, b << 16 | a);
	chunk("IHDR", header);
	chunk("IDAT", packed);
	chunk("IEND", {});
	std::ofstream(path, std::ios::binary).write(reinterpret_cast<const char *>(file.data()), std::streamsize(file.size()));
}

void write_wav(const std::string &path, const std::vector<int16_t> &samples)
{
	const uint32_t rate = ys_mix_rate(), bytes = uint32_t(samples.size() * 2);
	std::vector<uint8_t> header;
	auto put = [&header](uint32_t value, int size) { for (int byte = 0; byte < size; byte++) header.push_back(uint8_t(value >> (8 * byte))); };
	auto text = [&header](const char *word) { header.insert(header.end(), word, word + 4); };
	text("RIFF"), put(36 + bytes, 4), text("WAVE"), text("fmt "), put(16, 4), put(1, 2), put(2, 2), put(rate, 4), put(rate * 4, 4),
		put(4, 2), put(16, 2), text("data"), put(bytes, 4);
	std::ofstream out(path, std::ios::binary);
	out.write(reinterpret_cast<const char *>(header.data()), std::streamsize(header.size()));
	out.write(reinterpret_cast<const char *>(samples.data()), std::streamsize(bytes));
}

void write_addresses(const std::string &path, const uint8_t *bits, uint32_t count, const char *title, int digits)
{
	std::ofstream out(path);
	out << "# " << title << ", one per line\n";
	char line[16];
	for (uint32_t address = 0; address < count; address++)
		if (bits[address >> 3] & (1u << (address & 7)))
		{
			std::snprintf(line, sizeof(line), "%0*X\n", digits, address);
			out << line;
		}
}

// 'pairs' (pc << shift | address), in order, as "PC FIRST-LAST" lines of consecutive bytes
template <typename Pairs>
void write_runs(const std::string &path, const Pairs &pairs, int shift, int digits, const char *title)
{
	std::ofstream out(path);
	out << "# " << title << ": PC FIRST-LAST\n";
	bool open = false;
	uint32_t pc = 0, first = 0, last = 0;
	auto flush = [&]() {
		char line[40];
		std::snprintf(line, sizeof(line), "%0*X %0*X-%0*X\n", digits, pc, digits, first, digits, last);
		if (open)
			out << line;
	};
	for (const uint64_t pair : pairs)
	{
		const uint32_t here_pc = uint32_t(pair >> shift), here = uint32_t(pair & ((uint64_t(1) << shift) - 1));
		if (open && here_pc == pc && here == last + 1)
		{
			last = here;
			continue;
		}
		flush();
		open = true;
		pc = here_pc;
		first = last = here;
	}
	flush();
}

void write_shared(const std::string &path)
{
	std::ofstream out(path);
	std::vector<uint8_t> uses(0x8000);    // bits 0-2 the readers, 3-5 the writers
	const std::set<uint64_t> sorted(g_shared_uses.begin(), g_shared_uses.end());
	for (const uint64_t use : sorted)
		uses[use & 0x7FFF] |= uint8_t(1u << ((use >> 40) + ((use >> 39 & 1) ? 3 : 0)));
	auto letters = [](int bits) {
		std::string text;
		for (int cpu = 0; cpu < CPUS; cpu++)
			if (bits & (1 << cpu))
				text += "mxy"[cpu];
		return text.empty() ? std::string("-") : text;
	};
	char line[64];
	out << "# the shared RAM: FIRST-LAST READERS WRITERS (m main, x sub X, y sub Y)\n";
	for (uint32_t word = 0; word < 0x8000;)
	{
		uint32_t end = word + 1;
		while (end < 0x8000 && uses[end] == uses[word])
			end++;
		if (uses[word])
		{
			std::snprintf(line, sizeof(line), "%06X-%06X %s %s\n", 0xC0000 + word * 2, 0xC0000 + end * 2 - 1,
				letters(uses[word] & 7).c_str(), letters(uses[word] >> 3).c_str());
			out << line;
		}
		word = end;
	}
	out << "# by instruction: CPU PC read|write FIRST-LAST\n";
	for (auto use = sorted.begin(); use != sorted.end();)
	{
		const uint64_t first = *use;
		uint64_t last = first;
		while (++use != sorted.end() && *use == last + 1 && (*use >> 16) == (first >> 16))
			last = *use;
		std::snprintf(line, sizeof(line), "%s %06X %s %06X-%06X\n", kCpuNames[first >> 40], unsigned(first >> 16 & 0x7FFFFF),
			(first >> 39 & 1) ? "write" : "read", unsigned(0xC0000 + (first & 0x7FFF) * 2), unsigned(0xC0000 + (last & 0x7FFF) * 2 + 1));
		out << line;
	}
}

} // namespace

extern "C" void yboard_poke(int cpu, uint32_t address, uint8_t value)
{
	const u16 data = u16(value << 8 | value), mask = (address & 1) ? 0x00FF : 0xFF00;
	address &= ~1u;
	if (cpu == MAIN)
		bus_write<MAIN>(address, data, mask);
	else if (cpu == SUBX)
		bus_write<SUBX>(address, data, mask);
	else
		bus_write<SUBY>(address, data, mask);
}

static int run(int argc, char **argv)
{
	const char *usage = "Usage: yref [--frames N] [--script FILE] [--rom SOURCE] [--quantum CYCLES] [--hashes FILE]"
		" [--video-hashes FILE] [--sound-hashes FILE] [--dump FRAME ... --dump-dir DIR] [--video-dump FRAME ... --video-dir DIR]"
		" [--sound-wav FILE] [--sound-commands FILE] [--trace DIR] [--rom-reads DIR] [--shared FILE] [--watch CPU FIRST-LAST]\n"
		" [--sound-writes FILE] [--instructions CPU FIRST-LAST] [--mame-cycles] [--timing frames|cycles] [--stacks] [--unread FILE]\n"
		" [--sound-timing FILE]\n";
	std::string rom = "rom", script_path, hashes_path, video_hashes_path, sound_hashes_path, dump_folder = ".", video_folder = ".", unread_path;
	std::string wav_path, commands_path, chip_writes_path, trace_folder, rom_reads_folder, shared_path, sound_timing_path;
	std::set<uint64_t> dump_frames, video_dump_frames;
	uint64_t frames = 600;
	bool frames_given = false, say_stacks = false;
	const std::pair<const char *, std::string *> texts[] = {
		{ "--script", &script_path }, { "--rom", &rom }, { "--hashes", &hashes_path }, { "--video-hashes", &video_hashes_path },
		{ "--sound-hashes", &sound_hashes_path }, { "--dump-dir", &dump_folder }, { "--video-dir", &video_folder },
		{ "--sound-wav", &wav_path }, { "--sound-commands", &commands_path }, { "--sound-writes", &chip_writes_path }, { "--trace", &trace_folder },
		{ "--rom-reads", &rom_reads_folder }, { "--shared", &shared_path },
		{ "--sound-timing", &sound_timing_path }, { "--unread", &unread_path } };

	for (int index = 1; index < argc; index++)
	{
		const std::string argument = argv[index];
		const bool has_value = index + 1 < argc;
		const auto text = std::find_if(std::begin(texts), std::end(texts), [&](const auto &each) { return argument == each.first; });
		if (text != std::end(texts) && has_value)
			*text->second = argv[++index];
		else if (argument == "--frames" && has_value)
		{
			frames = std::strtoull(argv[++index], nullptr, 10);
			frames_given = true;
		}
		else if (argument == "--quantum" && has_value)
			g_quantum = std::max<uint64_t>(1, std::strtoull(argv[++index], nullptr, 10));
		else if ((argument == "--dump" || argument == "--video-dump") && has_value)
			while (index + 1 < argc && argv[index + 1][0] != '-')
				(argument == "--dump" ? dump_frames : video_dump_frames).insert(std::strtoull(argv[++index], nullptr, 10));
		else if (argument == "--watch" && index + 2 < argc)
		{
			for (int cpu = 0; cpu < CPUS; cpu++)
				if (std::string(argv[index + 1]) == kCpuNames[cpu])
					g_watch_cpu = cpu;
			if (g_watch_cpu < 0 || std::sscanf(argv[index + 2], "%x-%x", &g_watch_first, &g_watch_last) != 2)
			{
				std::cerr << usage;
				return 1;
			}
			index += 2;
		}
		else if (argument == "--mame-cycles")
			g_mame_cycles = true;
		else if (argument == "--timing" && has_value)
			g_frame_timing = std::string(argv[++index]) == "frames";
		else if (argument == "--stacks")
			say_stacks = true;
		else if (argument == "--instructions" && index + 2 < argc)
		{
			for (int cpu = 0; cpu < CPUS; cpu++)
				if (std::string(argv[index + 1]) == kCpuNames[cpu])
					g_timed_cpu = cpu;
			if (g_timed_cpu < 0 || std::sscanf(argv[index + 2], "%" SCNu64 "-%" SCNu64, &g_timed_first, &g_timed_last) != 2)
			{
				std::cerr << usage;
				return 1;
			}
			index += 2;
		}
		else
		{
			std::cerr << usage;
			return 1;
		}
	}

	if (const char *problem = game_rom_set_load(rom.c_str()))
	{
		std::cerr << "The ROM set in " << rom << " cannot be read: " << problem << '\n';
		return 1;
	}
	const uint8_t *programs[CPUS] = { game_main, game_subx, game_suby };
	for (int cpu = 0; cpu < CPUS; cpu++)
		for (uint32_t word = 0; word < GAME_MAIN_SIZE / 2; word++)
			g_board.rom[cpu].push_back(uint16_t(programs[cpu][word * 2] << 8 | programs[cpu][word * 2 + 1]));

	yboard_inputs_reset();
	yboard_script *script = nullptr;
	if (!script_path.empty())
	{
		char error[256];
		if (!(script = yboard_script_load(script_path.c_str(), error, sizeof(error))))
		{
			std::cerr << error << '\n';
			return 1;
		}
		if (!frames_given && yboard_script_frames(script))
			frames = yboard_script_frames(script);
	}

	static cpu_state cpus[CPUS];
	g_cpus = cpus;
	u16 (*const readers[CPUS])(offs_t, u16) = { bus_read<MAIN>, bus_read<SUBX>, bus_read<SUBY> };
	void (*const writers[CPUS])(offs_t, u16, u16) = { bus_write<MAIN>, bus_write<SUBX>, bus_write<SUBY> };
	void (*const hooks[CPUS])(offs_t) = { on_instruction<MAIN>, on_instruction<SUBX>, on_instruction<SUBY> };
	for (int index = 0; index < CPUS; index++)
	{
		board_cpu &cpu = cpus[index].cpu;
		for (int space : { int(AS_PROGRAM), int(AS_OPCODES), int(m68000_base_device::AS_CPU_SPACE) })
		{
			cpu.space(space).read16 = space == m68000_base_device::AS_CPU_SPACE ? acknowledge : readers[index];
			cpu.space(space).write16 = writers[index];
		}
		cpu.space(AS_OPCODES).instructions = true;
		cpu.instruction_hook = hooks[index];
		cpu.log_handler = [index](const std::string &message) { std::cerr << kCpuNames[index] << ": " << message; };
		cpu.start();
	}
	g_record_shared = !shared_path.empty();
	g_record_rom_reads = !rom_reads_folder.empty();
	if (g_record_rom_reads)
		ys_record_rom_reads();

	yv_start({ g_board.rotate, g_board.bsprites, g_board.ysprites, g_board.palette });
	ys_start(kClock);
	if (!unread_path.empty() && !read_unread(unread_path))
	{
		std::cerr << unread_path << " is not a list of bytes that nothing reads\n";
		return 1;
	}
	if (!sound_timing_path.empty() && !ys_use_timing(sound_timing_path.c_str()))
	{
		std::fprintf(stderr, "%s has no timing of the sound program\n", sound_timing_path.c_str());
		return 1;
	}
	yio_start({ cabinet_output, misc_output, lamp_output, present, kClock });
	reset_board();
	yboard_script_apply(script, 0);
	if (!chip_writes_path.empty())
		ys_record_chip_writes();
	g_record_cycles = !trace_folder.empty();

	std::ofstream hashes, video_hashes, sound_hashes;
	if (!hashes_path.empty())
		hashes.open(hashes_path);
	if (!video_hashes_path.empty())
		video_hashes.open(video_hashes_path);
	if (!sound_hashes_path.empty())
		sound_hashes.open(sound_hashes_path);
	std::vector<int16_t> sound;
	uint64_t watchdog_resets = 0;
	char line[128];

	for (g_frame = 0; g_frame < frames; g_frame++)
	{
		const uint64_t first_line = g_frame * kLines;
		if (g_frame_timing)
		{
			run_to_waits();
			g_time = line_start(first_line + kTimerLine);
			interrupt(2);
			run_to_waits();
			g_time = line_start(first_line + kVblankLine);
		}
		else
		{
			run_to(line_start(first_line + kTimerLine));
			set_interrupt(2);
			run_to(line_start(first_line + kTimerLine + 1));
			set_interrupt(0);
			run_to(line_start(first_line + kVblankLine));
		}

		if (hashes.is_open())
			hashes << g_frame << ' ' << state_hashes() << '\n';
		if (dump_frames.count(g_frame))
			dump_frame(dump_folder);
		ys_end_frame(g_time);
		if (dump_frames.count(g_frame))
			std::ofstream(dump_folder + "/" + std::to_string(g_frame) + "_sound_ram.bin", std::ios::binary)
				.write(reinterpret_cast<const char *>(ys_ram()), 0x800);
		if (sound_hashes.is_open())
		{
			std::snprintf(line, sizeof(line), "%" PRIu64 " %016" PRIx64 " %016" PRIx64 " %016" PRIx64 "\n", g_frame, ys_fm_hash(),
				ys_pcm_hash(), ys_ram_hash());
			sound_hashes << line;
		}
		if (!wav_path.empty())
		{
			size_t count = 0;
			const int16_t *mix = ys_frame_mix(&count);
			sound.insert(sound.end(), mix, mix + count);
		}

		if (g_frame_timing)
		{
			interrupt(4);
			g_time = line_start(first_line + kVblankLine + 1);
		}
		else
		{
			set_interrupt(4);
			run_to(line_start(first_line + kVblankLine + 1));
			set_interrupt(0);
		}
		// (every frame is drawn: the screen sprites' generator writes its scratch words in their RAM)
		yv_finish_picture();
		if (video_hashes.is_open())
		{
			uint64_t hash = kHashStart;
			for (int pixel = 0; pixel < YV_WIDTH * YV_HEIGHT; pixel++)
				hash = (hash ^ yv_picture()[pixel]) * 0x100000001b3ull;
			std::snprintf(line, sizeof(line), "%" PRIu64 " %016" PRIx64 "\n", g_frame, hash);
			video_hashes << line;
		}
		if (video_dump_frames.count(g_frame))
			write_png(video_folder + "/" + std::to_string(g_frame) + ".png", yv_picture());
		if (yio_watchdog_expired(g_time))
		{
			std::printf("frame %" PRIu64 ": the watchdog resets the board\n", g_frame);
			watchdog_resets++;
			reset_board();
		}
		yboard_script_apply(script, g_frame + 1);
	}

	if (!wav_path.empty())
		write_wav(wav_path, sound);
	if (!chip_writes_path.empty())
	{
		std::ofstream out(chip_writes_path);
		out << "# the Z80's writes to the YM2151 (Y REGISTER VALUE) and the 315-5218 (P ADDRESS VALUE), after the SECONDS\n";
		char text[64];
		for (const ys_chip_write &write : ys_chip_writes())
		{
			std::snprintf(text, sizeof text, "%.7f %c %02X %02X\n", write.seconds, write.chip, write.where, write.data);
			out << text;
		}
	}
	if (!commands_path.empty())
	{
		std::ofstream out(commands_path);
		out << "# the main CPU's commands to the sound board: FRAME COMMAND\n";
		for (const auto &command : g_sound_commands)
		{
			std::snprintf(line, sizeof(line), "%" PRIu64 " %02X\n", command.first, command.second);
			out << line;
		}
	}
	for (int index = 0; index < CPUS; index++)
	{
		const cpu_state &state = cpus[index];
		const std::string name = kCpuNames[index];
		size_t addresses = 0;
		for (const uint8_t bits : state.executed)
			addresses += size_t(std::popcount(bits));
		std::printf("%s: %" PRIu64 " instructions, %zu addresses, at %06X\n", name.c_str(), state.instructions, addresses,
			state.previous_pc);
		if (say_stacks)
			std::printf("  its stack went down to %06X\n", state.deepest);
		if (!state.unmapped.empty())
		{
			std::printf("  %zu accesses to nothing, by instruction and address:", state.unmapped.size());
			size_t shown = 0;
			for (const auto &access : state.unmapped)
				if (shown++ < 8)
					std::printf(" %06X:%06X", access.first, access.second);
			std::printf("\n");
		}
		if (!trace_folder.empty())
		{
			write_addresses(trace_folder + "/" + name + ".txt", state.executed.data(), kAddressMask + 1, "addresses run by yref", 6);
			write_addresses(trace_folder + "/" + name + "_calls.txt", state.called.data(), kAddressMask + 1, "addresses yref's calls reached", 6);
			std::ofstream times(trace_folder + "/" + name + "_cycles.txt");
			times << "# the cycles each instruction took in yref, an interrupt after it included: ADDRESS CYCLES:TIMES...\n";
			for (const auto &[address, taken] : state.cycles)
			{
				std::snprintf(line, sizeof(line), "%06X", address);
				times << line;
				for (const auto &[count, times_taken] : taken)
					times << ' ' << count << ':' << times_taken;
				times << '\n';
			}
			std::ofstream out(trace_folder + "/" + name + "_jumps.txt");
			out << "# where each computed jump went in yref: FROM TO\n";
			for (const auto &jump : state.jumps)
			{
				std::snprintf(line, sizeof(line), "%06X %06X\n", jump.first, jump.second);
				out << line;
			}
		}
		if (g_record_rom_reads)
			write_runs(rom_reads_folder + "/" + name + "_reads.txt", std::set<uint64_t>(state.rom_reads.begin(), state.rom_reads.end()), 24, 6,
				"program ROM bytes read as data in yref");
	}
	if (!trace_folder.empty())
		write_addresses(trace_folder + "/sound.txt", ys_executed(), 0x10000, "addresses run by yref", 4);
	if (g_record_rom_reads)
	{
		size_t count = 0;
		const uint32_t *reads = ys_rom_reads(&count);
		write_runs(rom_reads_folder + "/sound_reads.txt", std::vector<uint64_t>(reads, reads + count), 16, 4,
			"sound program ROM bytes read as data in yref");
	}
	if (g_record_shared)
		write_shared(shared_path);
	std::printf("%" PRIu64 " frames, %zu sound commands, %" PRIu64 " watchdog resets\n", frames, g_sound_commands.size(), watchdog_resets);
	yboard_script_free(script);
	return 0;
}

int main(int argc, char **argv)
{
	try
	{
		return run(argc, argv);
	}
	catch (const std::exception &problem)
	{
		std::cerr << "frame " << g_frame << ": " << problem.what() << '\n';
		return 1;
	}
}
