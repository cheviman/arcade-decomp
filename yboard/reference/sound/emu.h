/**
 *    Name:        emu.h
 *    Description: stand-in for MAME's emu.h for the Y-Board's sound chips: the Konami boards' (konami/reference/sound/\n *                 emu.h) with an address map that keeps what a chip's own map says
 *    Version:     0.1.0
 *    Created:     22-12-2026
 *    Modified:    22-12-2026
 *    Author:      Sebastian Toyos
 *
 *    license:BSD-3-Clause
 *    The 315-5218 gives its registers as a map (sega_315_5218_device::map), which the host reads and writes
 *    through address_map::read and write. The names follow MAME 0.289 (BSD-3-Clause, Aaron Giles and others);
 *    MAME's terms are in ../mame/LICENSE.
 */
#pragma once

#define K_ADDRESS_MAP_GIVEN
#include "../../../konami/reference/sound/emu.h"

// a memory of a device's own map
template <typename T>
class required_shared_ptr
{
public:
	required_shared_ptr(device_t &, const char *) {}
	void allocate(size_t length) { m_memory.assign(length, T()); }
	size_t length() const { return m_memory.size(); }
	T &operator[](size_t index) { return m_memory[index]; }

private:
	std::vector<T> m_memory;
};

class address_map
{
public:
	class entry
	{
	public:
		entry(device_t *owner, offs_t start, offs_t end) : m_owner(owner), m_start(start), m_end(end) {}
		entry &mirror(offs_t) { return *this; }
		entry &select(offs_t bits) { m_select = bits; return *this; }
		entry &ram() { return *this; }
		entry &share(required_shared_ptr<u8> &memory)
		{
			memory.allocate(m_end - m_start + 1);
			m_read = [&memory](offs_t offset) { return memory[offset]; };
			m_write = [&memory](offs_t offset, u8 data) { memory[offset] = data; };
			return *this;
		}
		template <typename C>
		entry &rw(u8 (C::*reader)(offs_t), const char *, void (C::*writer)(offs_t, u8), const char *)
		{
			C *object = static_cast<C *>(m_owner);
			m_read = [object, reader](offs_t offset) { return (object->*reader)(offset); };
			m_write = [object, writer](offs_t offset, u8 data) { (object->*writer)(offset, data); };
			return *this;
		}
		template <typename... T> entry &w(T &&...) { return *this; }
		template <typename... T> entry &r(T &&...) { return *this; }
		template <typename... T> entry &rw(T &&...) { return *this; }

		bool has(offs_t address) const
		{
			const offs_t plain = address & ~m_select;
			return plain >= m_start && plain <= m_end;
		}
		u8 read(offs_t address) const { return m_read(address - m_start); }
		void write(offs_t address, u8 data) const { m_write(address - m_start, data); }

	private:
		device_t *m_owner;
		offs_t m_start, m_end, m_select = 0;
		std::function<u8 (offs_t)> m_read;
		std::function<void (offs_t, u8)> m_write;
	};

	explicit address_map(device_t *owner = nullptr) : m_owner(owner) {}
	entry &operator()(offs_t start, offs_t end) { m_entries.emplace_back(m_owner, start, end); return m_entries.back(); }

	// host API: the last entry that has the address answers, as in MAME
	u8 read(offs_t address) const { return find(address).read(address); }
	void write(offs_t address, u8 data) const { find(address).write(address, data); }

private:
	const entry &find(offs_t address) const
	{
		for (auto each = m_entries.rbegin(); each != m_entries.rend(); ++each)
			if (each->has(address))
				return *each;
		fatalerror("address_map: nothing at %X\n", address);
	}

	device_t *m_owner;
	std::list<entry> m_entries;
};
