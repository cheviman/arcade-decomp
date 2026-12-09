"""
Name:        cpu.py
Description: what the decompiler's passes need to know about the processor whose code they work on
Version:     0.2.0
Created:     13-10-2026
Modified:    09-12-2026
Author:      Sebastian Toyos

The passes were written for the V60 and work on any code lifted to the same IR: a processor is its
registers (which are kept as variables, which one is the stack pointer, how wide an address is), its
flags, how big a return address is on its stack, the effects where interrupts may run, the register
a function's yes-or-no answer usually comes back in, and the order of the bytes of a value in memory
(byte_shift). use() makes a profile the current one and lets the modules that keep tables of it build them
again; V60 is the one in use until then.
"""
from dataclasses import dataclass


@dataclass(frozen=True)
class Profile:
    name: str
    registers: tuple            # the registers kept as variables (the stack pointer is not one)
    sp: int                     # the stack pointer
    address_bits: int           # of an address, a pointer and a stack slot holding one
    flags: tuple                # the flags the IR keeps
    return_address_bytes: int   # what a call pushes
    interrupt_effects: tuple    # Effects where interrupt handlers may run
    result_register: object     # where functions answer whether they did their job (None: no such habit)
    register_bits: dict         # the width of each register kept as a variable
    register_names: dict        # the C name of a register, where it is not rN
    flag_names: dict            # the C name of each flag
    variable_names: dict        # the base name of a register's variables, where it is not rN
    invalid_jump: str           # what a jump through a table calls for an entry the table does not have
    float_registers: tuple = () # registers that hold floating-point values (floats.py): a float or a double
    byte_order: str = "little"  # of a value in memory: "little", its lowest byte first, or "big"
    bus_bits: int = None        # the address lines the CPU drives, where fewer than address_bits (the 68000's 24)


V60 = Profile(
    name="v60",
    registers=tuple(range(31)) + (32, 33),    # 32: SP where the stack stays in memory (stack.MEMORY_SP);
                                              # 33: whether a call returned for its caller too (stack.LEFT_CALLER)
    sp=31,
    address_bits=32,
    flags=("z", "s", "ov", "cy"),
    return_address_bytes=4,
    interrupt_effects=("frame_wait", "take_interrupts"),
    result_register=0,
    register_bits={index: 32 for index in tuple(range(31)) + (32, 33)},
    register_names={29: "ap", 30: "fp", 33: "left_caller"},
    flag_names={"z": "zero", "s": "negative", "ov": "overflow", "cy": "carry"},
    variable_names={33: "left_caller"},
    invalid_jump="invalid_jump",
)

# tools/z80/lift.py: BC DE HL IX IY are 0-4, SP 5, A 6, and the other bank's BC DE HL A 7-10; B C D E H L
# 11-16 where a function uses a pair's bytes apart (tools/z80/pairs.py)
Z80 = Profile(
    name="z80",
    registers=(0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16),
    sp=5,
    address_bits=16,
    flags=("z", "s", "ov", "cy", "z_alt", "s_alt", "ov_alt", "cy_alt"),
    return_address_bytes=2,
    interrupt_effects=("z80_block",),
    result_register=None,
    register_bits={0: 16, 1: 16, 2: 16, 3: 16, 4: 16, 6: 8, 7: 16, 8: 16, 9: 16, 10: 8,
                   11: 8, 12: 8, 13: 8, 14: 8, 15: 8, 16: 8},
    register_names={0: "bc", 1: "de", 2: "hl", 3: "ix", 4: "iy", 5: "sp", 6: "a",
                    7: "bc_alt", 8: "de_alt", 9: "hl_alt", 10: "a_alt",
                    11: "b", 12: "c", 13: "d", 14: "e", 15: "h", 16: "l"},
    flag_names={"z": "zero", "s": "negative", "ov": "overflow", "cy": "carry",
                "z_alt": "zero_alt", "s_alt": "negative_alt", "ov_alt": "overflow_alt", "cy_alt": "carry_alt"},
    variable_names={0: "bc", 1: "de", 2: "hl", 3: "ix", 4: "iy", 6: "a", 7: "bc_alt", 8: "de_alt", 9: "hl_alt",
                    10: "a_alt", 11: "b", 12: "c", 13: "d", 14: "e", 15: "h", 16: "l"},
    invalid_jump="sound_invalid_jump",
)

# m68000/lift.py: D0-D7 are 0-7, A0-A6 8-14 and A7, the stack pointer, 15; 16 is the stack pointer of the
# other mode (the user's in supervisor mode, the supervisor's in user mode) and 17 the system byte of the
# status register (trace, supervisor, interrupt mask). Big endian; a call pushes its 32-bit return address
M68000 = Profile(
    name="m68000",
    registers=tuple(range(15)) + (16, 17),
    sp=15,
    address_bits=32,
    flags=("z", "s", "ov", "cy", "x"),
    return_address_bytes=4,
    interrupt_effects=("frame_wait", "take_interrupts"),
    result_register=None,
    register_bits={index: 32 for index in tuple(range(15)) + (16, 17)},
    register_names={**{index: f"d{index}" for index in range(8)}, **{8 + index: f"a{index}" for index in range(7)},
                    15: "sp", 16: "other_sp", 17: "sr_system"},
    flag_names={"z": "zero", "s": "negative", "ov": "overflow", "cy": "carry", "x": "extend"},
    variable_names={**{index: f"d{index}" for index in range(8)}, **{8 + index: f"a{index}" for index in range(7)},
                    16: "other_sp", 17: "sr_system"},
    invalid_jump="invalid_jump",
    byte_order="big",
    bus_bits=24,
)

current = V60


def variable_name(index):
    """The base name of the variables a register's values become, where nothing better names them."""
    return current.variable_names.get(index, f"r{index}")


def byte_shift(position, size, count=1):
    """How many bits up a value of 'size' bytes in memory holds its bytes position to position + count - 1:
    little endian the first byte is the lowest, big endian the highest."""
    if current.byte_order == "big":
        return 8 * (size - position - count)
    return 8 * position


def kept(index):
    """True for a register the passes keep as a variable."""
    return index in current.registers


def use(profile):
    """Makes 'profile' the processor the passes work on."""
    global current
    current = profile
    from . import dataflow
    dataflow.configure()
    flag_options(profile)


def flag_options(profile):
    """The game's profile's settings for the flags of the 68000, which stay as they were (all off) for any other
    processor and for a game that does not set them:
      FLAG_SHIFT_X            a shift or rotate reads X only where it uses it (m68000/lift.py)
      FLAG_COPIES             a flag set from another flag, the X a sum or a difference copies from C, takes what C
                              was set to where C is read by nothing else (conditions.py, fold_copies)
      FLAG_DIRECT_BRANCHES    a branch on a flag its own block set reads what the flag was set to where that is no
                              comparison (conditions.py, as DIRECT_FLAGS, but not for an overflow or a flag the C
                              would have to work out with a helper)
    The profile is the game's own (game_profile), looked up here so that the driver of the 68000 has nothing to say
    about them: a run with another processor, or with no game_profile, sets none."""
    import sys
    from . import conditions
    settings = sys.modules.get("game_profile") if getattr(profile, "name", None) == "m68000" else None
    asked = {name: bool(getattr(settings, name, False)) for name in
             ("FLAG_SHIFT_X", "FLAG_COPIES", "FLAG_DIRECT_BRANCHES")}
    conditions.FLAG_COPIES = asked["FLAG_COPIES"]
    conditions.PLAIN_DIRECT_FLAGS = asked["FLAG_DIRECT_BRANCHES"]
    try:
        from m68000 import lift
    except ImportError:     # (a core without the 68000)
        return
    lift.SHIFT_X_WHERE_USED = asked["FLAG_SHIFT_X"]
