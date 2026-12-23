/**
 *    Name:        emu.h
 *    Description: stand-in for MAME's emu.h for Sega's 16-bit video chips: the Konami boards' (konami/reference/\n *                 video/emu.h) and what sega16sp.cpp and segaic16.cpp use besides
 *    Version:     0.1.0
 *    Created:     22-12-2026
 *    Modified:    22-12-2026
 *    Author:      Sebastian Toyos
 *
 *    license:BSD-3-Clause
 *    The names and what they do follow MAME 0.289 (BSD-3-Clause, Aaron Giles and others); MAME's terms are in
 *    ../mame/LICENSE.
 */
#pragma once

#include "../../../konami/reference/video/emu.h"

class address_space {};

namespace util {

// the low 'width' bits of 'value', sign-extended (MAME's coretmpl.h)
template <typename T, typename U>
constexpr std::make_signed_t<T> sext(T value, U width)
{
	const unsigned shift = 8 * sizeof(T) - unsigned(width);
	return std::make_signed_t<T>(value << shift) >> shift;
}

} // namespace util

// the bits of 'value' named, the highest first, as a number (MAME's coretmpl.h)
template <unsigned Count, typename T, typename... Bits>
constexpr T bitswap(T value, Bits... bits)
{
	static_assert(sizeof...(bits) == Count);
	T result = 0;
	((result = T(result << 1 | ((value >> bits) & 1))), ...);
	return result;
}

// (the zoom tables of the boards whose sprites have one: none of them is drawn here)
struct memory_region
{
	const u8 *base() const { return nullptr; }
};
inline memory_region *memregion(const char *) { return nullptr; }

// a memory of the board another device finds by its tag: the host gives it
template <typename T>
class shared_ptr_finder
{
public:
	template <typename Owner> shared_ptr_finder(Owner &, const char *) {}
	void set_target(T *target, size_t bytes) { m_target = target; m_bytes = bytes; }
	bool found() const { return m_target != nullptr; }
	T *target() const { return m_target; }
	operator T *() const { return m_target; }
	size_t bytes() const { return m_bytes; }
	size_t length() const { return m_bytes / sizeof(T); }

private:
	T *m_target = nullptr;
	size_t m_bytes = 0;
};
template <typename T> using required_shared_ptr = shared_ptr_finder<T>;
template <typename T> using optional_shared_ptr = shared_ptr_finder<T>;

// the driver's base: its shares by name are the ones the host gives
class driver_device : public device_t
{
public:
	struct share
	{
		size_t m_bytes = 0;
		size_t bytes() const { return m_bytes; }
	};
	driver_device(const machine_config &config, device_type type, const char *tag) : device_t(config, type, tag, nullptr, 0) {}
	share *memshare(const char *tag) { return &m_shares[tag]; }

private:
	std::map<std::string, share> m_shares;
};
