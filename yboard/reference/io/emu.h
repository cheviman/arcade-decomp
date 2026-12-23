/**
 *    Name:        emu.h
 *    Description: stand-in for the parts of MAME's emu.h that the Y-Board's I/O and arithmetic chips use
 *    Version:     0.1.0
 *    Created:     22-12-2026
 *    Modified:    22-12-2026
 *    Author:      Sebastian Toyos
 *
 *    license:BSD-3-Clause
 *    The 315-5296, the MSM6253, the MB3773 and segaic16_m.cpp's chips compile over it unchanged (yio.cpp). The
 *    callbacks are functions the host sets, an analog port is one the host gives by its tag, and a timer keeps
 *    the time it runs out for the host to look at. The names and what they do follow MAME 0.289 (BSD-3-Clause,
 *    Aaron Giles and others); MAME's terms are in ../mame/LICENSE.
 */
#pragma once

using u8 = uint8_t;
using u16 = uint16_t;
using u32 = uint32_t;
using u64 = uint64_t;
using s8 = int8_t;
using s16 = int16_t;
using s32 = int32_t;
using s64 = int64_t;
using offs_t = uint32_t;
using ioport_value = uint32_t;

#define ATTR_COLD
#define NAME(x) x, #x
#define FUNC(x) &x, #x
#define COMBINE_DATA(varptr) (*(varptr) = (*(varptr) & ~mem_mask) | (data & mem_mask))
#define DECLARE_DEVICE_TYPE(Type, Class) extern const device_type Type;
#define DEFINE_DEVICE_TYPE(Type, Class, ShortName, FullName) const device_type Type = ShortName;
#define TIMER_CALLBACK_MEMBER(name) void name(s32 param)

enum { CLEAR_LINE = 0, ASSERT_LINE = 1 };
enum ioport_type { IPT_UNKNOWN, IPT_UNUSED, IPT_AD_STICK };

template <typename T, typename U>
constexpr T BIT(T x, U n)
{
	return (x >> n) & T(1);
}

class machine_config {};
class device_t;
using device_type = const char *;

class emu_fatalerror : public std::runtime_error
{
public:
	template <typename... Args> explicit emu_fatalerror(const char *format, Args...) : std::runtime_error(format) {}
};

// an array of callbacks of a device, as MAME's ::array<Count>
template <typename Callback, unsigned Count>
class callback_array : public std::array<Callback, Count>
{
public:
	template <typename Owner, typename... Rest>
	explicit callback_array(Owner &, Rest... rest) { for (Callback &each : *this) each = Callback(rest...); }
	void resolve_all() {}
};

// an input or an output of a device: a function the host sets, or nothing
class devcb_read8
{
public:
	template <unsigned Count> using array = callback_array<devcb_read8, Count>;
	explicit devcb_read8(u8 fallback = 0) : m_fallback(fallback) {}
	// (MAME's bind() gives a binder, which its "auto" accessors return by value)
	struct binder
	{
		devcb_read8 *target;
		void set(std::function<u8 ()> function) { target->m_function = std::move(function); }
	};
	binder bind() { return binder{ this }; }
	u8 operator()(offs_t) { return m_function ? m_function() : m_fallback; }

private:
	std::function<u8 ()> m_function;
	u8 m_fallback;
};

class devcb_write8
{
public:
	template <unsigned Count> using array = callback_array<devcb_write8, Count>;
	void set(std::function<void (u8)> function) { m_function = std::move(function); }
	struct binder
	{
		devcb_write8 *target;
		void set(std::function<void (u8)> function) { target->set(std::move(function)); }
	};
	binder bind() { return binder{ this }; }
	void operator()(offs_t, u8 data) { if (m_function) m_function(data); }

private:
	std::function<void (u8)> m_function;
};

class devcb_write_line
{
public:
	template <unsigned Count> using array = callback_array<devcb_write_line, Count>;
	devcb_write_line() = default;
	template <typename Owner> explicit devcb_write_line(Owner &) {}
	devcb_write_line &bind() { return *this; }
	void operator()(int) {}
};

template <typename Signature> class device_delegate;
template <typename R, typename... A>
class device_delegate<R (A...)>
{
public:
	template <unsigned Count> using array = callback_array<device_delegate, Count>;
	device_delegate() = default;
	template <typename C>
	device_delegate(R (C::*method)(A...), const char *, C *object)
		: m_function([object, method](A... args) { return (object->*method)(args...); }) {}
	template <typename C>
	void set(C &object, R (C::*method)(A...), const char *) { m_function = [&object, method](A... args) { return (object.*method)(args...); }; }
	void set(std::function<R (A...)> function) { m_function = std::move(function); }
	R operator()(A... args) const { return m_function(args...); }

private:
	std::function<R (A...)> m_function;
};
using timer_expired_delegate = device_delegate<void (s32)>;

// an analog port: the host gives the function that reads it by its tag
inline std::map<std::string, std::function<u8 ()>> &analog_ports()
{
	static std::map<std::string, std::function<u8 ()>> ports;
	return ports;
}

struct ioport_field
{
	bool is_analog() const { return true; }
	ioport_type type() const { return IPT_AD_STICK; }
};

class ioport_port
{
public:
	void set_tag(const char *tag) { m_tag = tag; }
	const char *tag() const { return m_tag; }
	bool found() const { return analog_ports().count(m_tag) != 0; }
	ioport_value read() const { return analog_ports().at(m_tag)(); }
	std::array<ioport_field, 1> &fields() { return m_fields; }
	ioport_port *operator->() { return this; }

private:
	const char *m_tag = "";
	std::array<ioport_field, 1> m_fields;
};

struct finder_base
{
	static constexpr const char *DUMMY_TAG = "";
};

template <unsigned Count>
class optional_ioport_array : public std::array<ioport_port, Count>
{
public:
	optional_ioport_array(device_t &, std::initializer_list<const char *>) {}
};

class address_space
{
public:
	u64 unmap() const { return ~u64(0); }    // (the board's maps: unmap_value_high)
};

struct attotime
{
	double seconds = 0;
	static attotime from_seconds(s32 count) { return attotime{ double(count) }; }
};

// a timer: the host asks how long it was given, and calls it when that time is up
class emu_timer
{
public:
	explicit emu_timer(timer_expired_delegate callback) : m_callback(std::move(callback)) {}
	void adjust(attotime duration) { m_seconds = duration.seconds; m_changes++; }
	double seconds() const { return m_seconds; }
	u64 changes() const { return m_changes; }
	void expire() { m_callback(0); }

private:
	timer_expired_delegate m_callback;
	double m_seconds = 0;
	u64 m_changes = 0;
};

struct scheduler_stub
{
	void synchronize(timer_expired_delegate callback, s32 param = 0) { callback(param); }
};

class running_machine
{
public:
	bool side_effects_disabled() const { return false; }
	const char *describe_context() const { return "I/O"; }
	scheduler_stub &scheduler() { return m_scheduler; }
	void schedule_soft_reset() { if (m_soft_reset) m_soft_reset(); }

	std::function<void ()> m_soft_reset;    // the host's

private:
	scheduler_stub m_scheduler;
};

inline running_machine &the_machine()
{
	static running_machine machine;
	return machine;
}

class device_t
{
public:
	device_t(const machine_config &, device_type, const char *tag, device_t *, u32 clock) : m_tag(tag), m_clock(clock) {}
	virtual ~device_t() = default;

	const char *tag() const { return m_tag; }
	u32 clock() const { return m_clock; }
	running_machine &machine() const { return the_machine(); }
	template <typename... Args> void logerror(const char *, Args...) const {}
	template <typename... T> void save_item(T &&...) {}
	template <typename... T> emu_timer *timer_alloc(T &&...args)
	{
		m_timers.push_back(std::make_unique<emu_timer>(timer_expired_delegate(std::forward<T>(args)...)));
		return m_timers.back().get();
	}

	// host API
	void start() { device_start(); }
	void reset() { device_reset(); }
	emu_timer &timer(size_t index) { return *m_timers[index]; }

protected:
	virtual void device_start() {}
	virtual void device_reset() {}

private:
	const char *m_tag;
	u32 m_clock;
	std::vector<std::unique_ptr<emu_timer>> m_timers;
};
