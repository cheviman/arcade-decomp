"""
Name:        emit.py
Description: writes the decompiled functions as C: one C function per V60 function, registers as C
             variables, results through pointers
Version:     0.2.0
Created:     11-10-2026
Modified:    01-01-2027
Author:      Sebastian Toyos

Every function becomes "void name(parameters)", or returns the one value it hands back. Its parameters
are the values it takes (signatures.py), by value, then a pointer for each result: the function copies
the caller's value in when it starts and out when it returns, so a result it leaves alone on some path
keeps the caller's value, as the register did. Parameters and results take the names symbols.txt gives
them ("param" lines), and the callers' variables that go in or come back take the same names. The
context registers are global variables; the other registers, the flags, the stack slots and the
temporaries are local variables (variables.py), named for what they hold where something says it. A
function that reads its own return address (it hands it to a new object as the code to run next) takes
it as a parameter, and every call passes the address after the call, which is a constant. Calls
through memory slots and interrupts go through call_code(), which finds the C function for a V60
address in a table (game/support.h); a call through a table of code is a switch on the index, one call
per entry, and an entry that is only a jump to another function calls that one.

Memory is named as much as symbols.txt allows: variables, tables, fields of the game's structures (with
the family views of each object type), board registers; an access that covers several of them at once
is written per field where it means the same (a constant stored, the same fields copied, a test that
they are all 0), and bit operations on part of a field on the field that holds them. Addresses the code
uses as values print as NAME_ADDRESS, TEXT_CELL(column, row) or a place in one of the board's memories.
The control flow is the tree of structure.py; every value is computed at its V60 width, with the casts
that make the C exact on any compiler.
"""
import bisect
import math
import re
import threading

from v60 import ir

from . import block_numbers
from . import task_starts
from . import cpu
from . import cprint
from . import dataflow
from . import device_calls
from . import device_offsets, device_reads, device_scopes, slot_elements
from . import device_moves
from . import draw_copies
from . import device_places
from . import expressions
from . import floats
from . import link_temps
from . import held_records
from . import made_places
from . import memory
from . import object_host_slots
from . import pointers
from . import record_links
from . import block_calls
from . import draw_branches
from . import word_reads    # (step 9, v9j)
from . import word_arrays    # (step 9, v9j)
from . import native_halves    # (step 9, v9k)
from . import cell_records    # (step 9, t9e)
from . import host_records    # (step 9, v9k)
from . import packed_places    # (step 9, t9g)
from . import draw_calls
from . import text_sprites
from . import board_jumps
from . import draw_handed
from . import split_params
from . import ring_walks
from . import text_cells
from . import cell_reads, cell_words, cell_fills, cell_storage    # (step 9, t9h)
from . import field_counts
from . import handback_returns
from . import rom_copies
from . import signatures
from . import stack
from . import state_arrays
from . import state_places
from . import state_tables
from . import state_slices, string_ends
from . import structure
from . import table_places
from . import tested_calls
from . import variables
from . import field_values    # (step 9, r9g)

# the kind of a result that is where the next record of any kind starts (memory.ROM_NEXT_RECORDS): const void *
NEXT_RECORD = "next record"


class EmitError(Exception):
    pass


# A register set once and read once, by the call or the return after it, goes into that call or return
# ("x = 4u; f(x);" is "f(4u);"): an option of the games that turn it on (decompile.py), where the C
# reads better so and what the games share is left as it was.
INLINE_SINGLE_USE = False
INLINE_WHY = {}     # why a value was not put into its use, and how many times (plan_inlines)
INLINE_WHY_LOCK = threading.Lock()     # (the functions are written on threads)
SIMPLE_ASSIGNMENT = re.compile(r"(\w+) = (.+);")


def partial_keeps(statement):
    """True if a register write keeps bits of the register as they were: (r & keep) | value."""
    return bool(dataflow.partial_write(statement)[2])


def register_name(index):
    return cpu.current.register_names.get(index, f"r{index}")


def flag_name(flag):
    return cpu.current.flag_names[flag]


def inherited_flag_names(built, found, flow, given, live_after):
    """{(entry, flag): name}: the names symbols.txt's 'flag' lines give ('given'), and for a function with none the one
    every call that writes the flag there gives (its callees' flag: what the carry a routine hands back says, "found",
    "done"), of the calls whose flag something reads after them ('live_after': a sound queued drops its carry), when
    no other statement of it writes the flag; until none changes, so that a name goes up through the functions that
    only hand the flag on"""
    names = dict(given)
    flags = sorted({flag for _, flag in given})
    writers = {}
    for entry, function in built.items():
        for flag in flags:
            calls, other = [], False
            for block in function.blocks.values():
                for statement in block.statements + [block.end]:
                    if isinstance(statement, ir.SetFlag) and statement.name == flag:
                        other = True
                    elif isinstance(statement, ir.Effect) and ("f", flag) in flow.statement_writes(statement):
                        other = True
                    elif isinstance(statement, (ir.Call, ir.TailCall)):
                        live = live_after.get(entry, {}).get(id(statement)) if isinstance(statement, ir.Call) else None
                        if live is not None and not any(variable[0] == "f" and variable[1] == flag
                                                        for variable in live):
                            continue    # (a flag nothing reads after the call)
                        targets = [statement.target] if statement.target is not None \
                            else list(getattr(statement, "choices", ()))
                        calls += [target for target in targets
                                  if target in found and ("f", flag) in found[target].results]
            if calls and not other:
                writers[(entry, flag)] = calls
    changed = True
    while changed:
        changed = False
        for (entry, flag), calls in writers.items():
            if (entry, flag) in names:
                continue
            said = {names.get((target, flag)) for target in calls}
            if len(said) == 1 and None not in said:
                names[(entry, flag)] = said.pop()
                changed = True
    return names


def register_bits(index):
    return cpu.current.register_bits.get(index, 32)
PSW_INTERRUPTS = 1 << 18    # the processor status bit that lets interrupts in
# the "family" FunctionWriter.rom_field gives a variable's link (memory.ROM_FIELDS' global.NAME): HOST->NAME
GLOBAL_FIELD = type("GlobalField", (), {"__repr__": lambda self: "GLOBAL_FIELD"})()
# whether a function that hands back a value and ends in a block every way out of which returns (a switch on a state,
# each case returning, or the ifs around such switches) says that its end is never reached ("unreachable();",
# game/support.h): the compiler would take it for a way out with no value. Off by default; the 68000's (m68000/emit.py,
# the profile's UNREACHABLE_ENDS)
UNREACHABLE_ENDS = False
# whether a switch on the address of the code a table of the program's data holds (a call or a jump through a table of
# handlers, which the data decides) names each case after the function it runs (case NAME_ADDRESS:) rather than its
# address: off by default; the 68000's (m68000/emit.py, the profile's NAMED_CODE_CASES)
NAMED_CODE_CASES = False
# whether a number widened into a field's address (an index, a signed word, "(A4,D4.w)") leaves its variable no
# pointer, whatever else the function does with it: off by default; the 68000's (m68000/emit.py, SIGNED_OFFSETS)
INDEXES_NOT_POINTERS = False
# the structure whose fields a family of functions names its own way (symbols.txt "scoped" lines), and that a function
# of a family runs on in OWN_OBJECT: None, the games' objects (pointers.OBJECT); another program's (a sound driver's
# channels) gives its own
FAMILY_STRUCT = None
# whether that object, kept on the function's own stack and put back from there into a register, is still the one it
# runs on (own_object): off, a register is only while copies of it hold it (the V60's and the 68000's)
OWN_THROUGH_STACK = False
# whether a result the function works on through its pointer may be as narrow as its register (forward_results): off, only
# one of 32 bits; the 68000's and the Konami driver's, and the sound programs' of the profile's SOUND_NARROW_RESULTS
NARROW_RESULTS = False
# whether no local takes the name of a register of the CPU (local_name), which the parameters and the variables still named
# after one have: a field named y gives no local y on the Konami CPU, whose parameter in Y is that; off by default (a local may
# be named like one). On in the 68000's and the Konami driver's, and with the profile's SOUND_REGISTER_NAMES_KEPT in the sound's
REGISTER_NAMES_KEPT = False


def family_struct():
    """The structure whose fields the families name their own way (FAMILY_STRUCT)"""
    return FAMILY_STRUCT or pointers.OBJECT


# words of C and of the runtime (game/support.h) a local variable must not be called
LOCAL_CASE = None    # how a structure's or a field's name is written as a local variable's that points at one or holds
                     # a value read from one (local_hint, temp_hint): None, as it is (object, wait_timer); snake_case
                     # for a game whose structures and fields are CamelCase (Object, PosX: object, pos_x)


def snake_case(name):
    """A CamelCase name in a local's case: Object -> object, PosX -> pos_x, LvlData -> lvl_data, BObjHead ->
    b_obj_head, PosXfct8 -> pos_xfct8; one already in it stays (unk_3C, wait_timer)."""
    if re.fullmatch(r"[a-z_][a-z0-9_]*?(?:_[0-9A-F]+)?", name):
        return name
    return re.sub(r"(?<=[a-z0-9])(?=[A-Z])|(?<=[A-Z])(?=[A-Z][a-z])", "_", name).lower()


GLOBAL_WORDS = set("""auto break case char const continue default do double else enum extern float for goto if
inline int long register restrict return short signed sizeof static struct switch typedef union unsigned void
volatile while bool true false main psw ram rom entry_point return_address carry zero negative overflow
LINKED IN_PAGE OBJECT PLAYER RAM8 RAM16 RAM32 ROM8 ROM16 ROM32 AS8 AS16 AS32 AT8 AT16 AT32 s32_board game_code
interrupts_on interrupts_off divide_s8 divide_s16 divide_s32 divide_u8 divide_u16 divide_u32 remainder_s8
remainder_s16 remainder_s32 remainder_u8 remainder_u16 remainder_u32 shift_by shift_signed_by rotate_by
rotate_with_carry_by byte_swap32 mem_read8 mem_read16 mem_read32 mem_write8 mem_write16 mem_write32
call_code unknown_code invalid_jump invalid_operand frame_wait take_interrupts frame_end halt move_string game_trace game_trace_block
GAME_VARIABLES PLAYER_BLOCK WORK_RAM VIDEO_RAM SPRITE_RAM SPRITE_CONTROL PALETTE_RAM MIXER_REGISTERS SOUND_RAM IO_PORTS
INTERRUPT_CONTROL RANDOM_GENERATOR TEXT_LAYER TEXT_CELL RAM8S RAM16S RAM32S ROM8S ROM16S ROM32S move_bytes move_halfwords move_bytes_backward
move_halfwords_backward set_bytes set_halfwords move_bits_down move_bits_up search_bits_up search_bytes divx_pair
divux_pair""".split()) | set(rom_copies.HELPERS)


# the board's memories, as game/support.h names them (addresses the code computes into them)
REGIONS = [(0x300000, 0x320000, "VIDEO_RAM"), (0x400000, 0x420000, "SPRITE_RAM"),
           (0x500000, 0x500010, "SPRITE_CONTROL"), (0x600000, 0x610000, "PALETTE_RAM"),
           (0x610000, 0x620000, "MIXER_REGISTERS"), (0x700000, 0x702000, "SOUND_RAM"), (0xC00000, 0xC00080, "IO_PORTS"),
           (0xD00000, 0xD00010, "INTERRUPT_CONTROL"), (0xD80000, 0xD80010, "RANDOM_GENERATOR")]
OWN_OBJECT = (20, 23)    # what points at the object a function's code runs on when it starts (own_object)
BOARD_MEMORIES = {0x200000} | {start for start, _, _ in REGIONS}    # where the board's memories start
# whether a constant the code stores into a field symbols.txt types as a number, or compares with one, is a number
# whatever its value (an object's x, 0x13C00, is no address of the program's, though the program has data there):
# off, only how the code works the constant out says so (numbers()); the 68000's game profile turns it on
NUMBERS_BY_FIELD = False
COMPARISONS = ("eq", "ne", "lt", "le", "ult", "ule")
# whether a parameter or result symbols.txt gives no name takes one from what the function does with it, as a local
# does (FunctionWriter.entry_hints: the structure its fields are read through, or the name the functions it only
# passes the value on to give it, when they all agree; the driver works them out before the C is written, the
# 68000's m68000/decompile.py): off, the register's
PARAMS_BY_USE = False
# whether a variable nothing else names takes the name of the one field of a structure its values are stored into
# (OBJECT(object)->move_time = move_time): off, the register's
NAMES_BY_STORES = False
# whether a parameter nothing else names takes the name of the variables every caller passes in it, when they all
# have one and agree (PARAMS_BY_USE's last way): off, it does not
PARAMS_FROM_CALLERS = False
# {(address of a structure at a fixed address, a function's name or the start of its names): the family whose fields
# those functions read at that address}; none by default
INSTANCE_FAMILIES_BY_FUNCTION = {}
# whether a variable nothing else names takes the name of the one field of a structure it is compared with: off, not
NAMES_BY_COMPARISONS = False
# the instructions that count a loop down (the 68000's dbcc, from its driver): the variable they write is the loop's
# count, COUNTER_NAME; none by default
COUNTER_SITES = frozenset()
COUNTER_NAME = "count"
# whether a value the function only stores as it is, besides passing it on, still takes the name the calls it is passed
# to give it (fm_effect_02_pitch = pitch; set_fm_pitch(pitch, channel)): off, a store is a read of the function's own,
# which says more than the calls' names (passed_name)
NAMES_PAST_STORES = False
CONSTANT_PASSED = ("constant",)    # (passed_names: a constant passed in a register, which says nothing of its name)


def value_name(value):
    """C name of a signature value: ("r", n) or ("f", name)."""
    return register_name(value[1]) if value[0] == "r" else flag_name(value[1])


# where a register goes among a function's parameters, when it is not by its number: {register: place}
PARAMETER_PLACES = {}


def ordered(values):
    return sorted(values, key=lambda value: (0, PARAMETER_PLACES.get(value[1], value[1])) if value[0] == "r"
                  else (1, cpu.current.flags.index(value[1])))


def label_name(label):
    """L_0012AB for a block at that address; L_start_002FF1, L_exit_00C755_2... for the ones the
    decompiler makes."""
    if isinstance(label, tuple):
        return "L_" + "_".join(label_name(part)[2:] if isinstance(part, tuple)
                               else f"{part:06X}" if isinstance(part, int) else str(part) for part in label)
    return f"L_{label:06X}"


def variable_order(name):
    """r2 before r2_2 before r10, then the ones named for what they hold."""
    register, _, number = name[1:].partition("_")
    if name.startswith("r") and register.isdigit() and (not number or number.isdigit()):
        return 0, int(register), int(number or 1), ""
    return 1, 0, 0, name


def label_order(label):
    return (1, label[1], label[0]) if isinstance(label, tuple) else (0, label, "")


def reads_return_address(function):
    for block in function.blocks.values():
        for statement in block.statements + [block.end]:
            for expression in ir.statement_expressions(statement):
                for node in ir.walk(expression):
                    if isinstance(node, ir.Stack) and node.offset == 0:
                        return True
    return False


def word_table(address):
    """(base, index) where 'address' is base + index + index (the Z80's table reader: HL + A twice), else None."""
    terms, base = [], 0
    pending = [address]
    while pending:
        node = pending.pop()
        if isinstance(node, ir.Op) and node.name == "add":
            pending += list(node.args)
        elif isinstance(node, ir.Const):
            base += node.value
        else:
            terms.append(node)
    if len(terms) != 2 or terms[0] != terms[1]:
        return None
    return base & 0xFFFF, terms[0]


def stride_of(offset):
    """(index, stride) when 'offset' is index * stride: x + x * 2 is 3x, x + x is 2x."""
    if isinstance(offset, ir.Op):
        name, args = offset.name, offset.args
        if name == "add" and args[0] == args[1]:
            return args[0], 2
        if name == "add" and isinstance(args[1], ir.Op) and args[1].name == "mul" and args[1].args[0] == args[0] \
                and isinstance(args[1].args[1], ir.Const):
            return args[0], args[1].args[1].value + 1
        if name == "mul" and isinstance(args[1], ir.Const):
            return args[0], args[1].value
        if name == "shl" and isinstance(args[1], ir.Const):
            return args[0], 1 << args[1].value
    return None


# {address of a table of 16-bit code addresses: {index of an entry: the code it sends to}}: a jump through one, "ld
# h,0; add hl,hl; ld de,TABLE; add hl,de; ... jp (hl)", is a switch on the index (word_table_index), its cases the entries'
# numbers by the names of that code. None by default; the sound program's (decompile_sound.py, SOUND_SWITCH_ON_INDEX)
WORD_CODE_TABLES = {}
# whether a switch that goes by the code's address itself is on the value as it is read ("switch (channel->handler)")
# and not on a copy of it, where nothing else reads the copy (the default of a build for the checks does,
# CHECKED_JUMPS). Off by default; the sound program's (decompile_sound.py, SOUND_SWITCH_ON_VALUE)
SWITCH_ON_VALUE = False


def word_table_index(value, keys):
    """For a jump to an entry of one of WORD_CODE_TABLES, read at index * 2 + the table's address: (the index, {case
    address: [the numbers of the entries that hold it]}); or None."""
    if not (isinstance(value, ir.Load) and value.bits == 16):
        value = value.args[0] if isinstance(value, ir.Op) and value.name == "zext" else value
    if not (isinstance(value, ir.Load) and value.bits == 16 and isinstance(value.address, ir.Op)
            and value.address.name == "add"):
        return None
    left, right = value.address.args
    base, offset = (left, right) if isinstance(left, ir.Const) else (right, left)
    table = WORD_CODE_TABLES.get(base.value) if isinstance(base, ir.Const) else None
    found = stride_of(offset) if table is not None else None
    if found is None or found[1] != 2:
        return None
    numbers = {key: [number for number, target in table.items() if target == key] for key in keys}
    return (found[0], numbers) if all(numbers.values()) else None


def widened_stride(offset):
    """(index, stride) for an offset worked out at a narrower width and widened (the 68000's "(A0,D0.w)" of a
    byte shifted left by 2 in a word: zext(shl(zext(byte), 2))), when the narrow product cannot overflow: the
    index widened the same way, or None (WIDENED_INDEXES)."""
    if not (WIDENED_INDEXES and isinstance(offset, ir.Op) and offset.name in ("zext", "sext", "fits")):
        return None
    inner = offset.args[0] if offset.name != "fits" else offset.args[0]
    found = stride_of(inner) if isinstance(inner, ir.Op) else None
    if found is None:
        return None
    index, stride = found
    source = index
    signed = offset.name == "sext"
    while isinstance(source, ir.Op) and source.name in (("sext",) if signed else ("zext", "fits")):
        source = source.args[0]
    narrow = getattr(source, "bits", 32)
    if narrow > 8 or stride > 8 or (signed and source is index):
        return None    # (a byte times at most 8 fits the 16 bits it was worked out in)
    widen = ir.sext if signed else ir.zext
    return widen(source, offset.bits), stride


# whether switch_index takes an index worked out narrower and widened (widened_stride): the 68000's (m68000/decompile.py)
WIDENED_INDEXES = False
# whether a store over several named variables writes 0 to those whose bytes lie above a value widened from fewer bits
# (the Konami CPU's STD of a byte with A 0: unk_48F0 = 0u, not (uint8_t)(b >> 8u)); off, the shifted value
NARROW_STORE_PARTS = False
# whether a call whose flag nothing reads after it is written as the call alone, as one whose register nothing reads
# is (the Konami CPU's sound queue hands back its carry, which 337 callers drop: queue_sound(command), not carry =
# queue_sound(command)); off, the flag is assigned
DEAD_FLAG_RESULTS = False


def switch_index(value, keys, read32, read16=None):
    """For a jump through a table: (the index the table is read with, {case address: [index numbers]}),
    or None. Two kinds of table: code at base + index * stride (a run of branches), and code addresses
    read from base + index * 4 (read32 reads the program ROM); with memory.INDEX_SWITCHES and 'read16' (the
    sound program's), 16-bit code addresses read from base + index * 2 too."""
    if memory.INDEX_SWITCHES and read16 is not None and isinstance(value, ir.Load) and value.bits == 16:
        found = word_table(value.address)
        if found is not None:
            # (the table's run of entries that are the switch's cases, as the 32-bit tables': the first that is not
            # one ends it; playlist_command_table's 16, its index & 0xF)
            base, index = found
            numbers = {key: [] for key in keys}
            for number in range(1024):
                target = read16((base + number * 2) & 0xFFFF)
                if target not in numbers:
                    break
                numbers[target].append(number)
            if all(numbers.values()):
                return index, numbers
        return None
    if isinstance(value, ir.Op) and value.name == "add":
        left, right = value.args
        base, offset = (left, right) if isinstance(left, ir.Const) else (right, left)
        if isinstance(base, ir.Const):
            found = stride_of(offset)
            if found is not None:
                index, stride = found
                numbers = {}
                for key in keys:
                    distance = key - (base.value & 0xFFFFFF)
                    if distance < 0 or distance % stride:
                        return None
                    numbers[key] = [distance // stride]
                return index, numbers
    if isinstance(value, ir.Load) and value.bits == 32:
        address = value.address
        if isinstance(address, ir.Op) and address.name == "add":
            left, right = address.args
            base, offset = (left, right) if isinstance(left, ir.Const) else (right, left)
            found = (stride_of(offset) or widened_stride(offset)) if isinstance(base, ir.Const) else None
            if found is None and WIDENED_INDEXES and isinstance(base, ir.Const) and not isinstance(offset, ir.Const):
                # (an offset in bytes the code works out on its own: the switch is on it, its cases the offsets of
                # the table's entries)
                numbers = {key: [] for key in keys}
                for number in range(1024):
                    target = read32((base.value & 0xFFFFFF) + number * 4) & 0xFFFFFF
                    if target not in numbers:
                        break
                    numbers[target].append(number * 4)
                if all(numbers.values()):
                    return offset, numbers
            if found is not None and found[1] == 4:
                index, _ = found
                numbers = {key: [] for key in keys}
                for number in range(1024):
                    target = read32((base.value & 0xFFFFFF) + number * 4) & 0xFFFFFF
                    if target not in numbers:
                        break
                    numbers[target].append(number)
                if all(numbers.values()):
                    return index, numbers
    return None


# A jump through a table the original does not check the index of: the C's switch has the cases the table
# holds and no default, as the original's own source would (an index past the table is a jump the game
# never makes). A build for the checks (decompile.py --checks) has one, which stops the program with the
# address the original would have jumped to.
CHECKED_JUMPS = False
# The target sets a switch is known to be complete for (the game's code can put no other address in the register):
# a switch whose cases are one of them has no default even with CHECKED_JUMPS.
CLOSED_SWITCHES = set()


# a tail call's returned register that is a global variable of the C in the function that makes the jump, and a
# local in the one it goes on in: no result of the first, but what runs next reads it there (a scratch context
# register, signatures.GLOBAL_USERS). On, the value goes to that variable; off, it is dropped
TAIL_CALL_GLOBALS = False


# a function that hands back one flag among several results returns that flag (a yes or no, most of the time), and
# the rest through pointers. Off, only a function with one result returns it
RETURN_FLAG = False


# a flag a function returns is a bool (it is 0 or 1: a value of one bit), and set right before a return of it, the
# function returns the value itself. Off, it is a uint32_t, returned from its variable
RETURN_BOOL = False


def returned_directly(body, name):
    """'body' with "NAME = value; return NAME;" as "return value;" (NAME is a variable of the function: nothing reads
    it after), true and false for a constant's, and no braces around one that was with it the body of an if."""
    lines, at = [], 0
    while at < len(body):
        found = re.fullmatch(rf"(\t+){name} = (.*);", body[at])
        if found is None or at + 1 == len(body) or body[at + 1] != f"{found.group(1)}return {name};":
            lines.append(body[at])
            at += 1
            continue
        indent, value = found.groups()
        outer = indent[:-1]
        at += 2
        if len(lines) > 1 and lines[-1] == outer + "{" and at < len(body) and body[at] == outer + "}" \
                and re.match(rf"{outer}(?:if \(|else\b)", lines[-2]):
            lines.pop()
            at += 1
        lines.append(f"{indent}return {({'0u': 'false', '1u': 'true'}).get(value, value)};")
    return lines


# whether a function leaves out its copy of what a result pointer held when it started ("uint32_t x = *p_x;") where
# nothing uses that copy: what the liveness has as read there, and no variable holds, has no name either. Off, it
# is written, with None for a name where there is none
DROP_UNREAD_COPIES = False
# the data's addresses by name: a constant with a mark (ir.Mark, made by the lift where the listing names a data label
# in the operand, and kept by the folds) is printed by its label, NAME_ADDRESS, the offset added and its part taken, as
# an unsigned expression of the same value as the number it stands for (mark_text). Off, it is the number
MARK_NAMES = False


def mark_text(node):
    """C for a constant with a mark, with MARK_NAMES: 'NAME_ADDRESS' or '(NAME_ADDRESS + 0xKu)' for the whole
    address, '(... & 0xFFFFu)' for its low word, '(... >> 16)' for its top half, '(... & 0xFFFF0000u)' for its
    page; None for a plain one, or with MARK_NAMES off."""
    mark = getattr(node, "mark", None)
    if not MARK_NAMES or mark is None:
        return None
    text = f"{mark.label}_ADDRESS"
    if mark.offset:
        text = f"({text} {'+' if mark.offset > 0 else '-'} 0x{abs(mark.offset):X}u)"
    return {"whole": text, "low": f"({text} & 0xFFFFu)", "high": f"({text} >> 16)",
            "page": f"({text} & 0xFFFF0000u)"}[mark.part]


# what is no name in C: its own words, and what Python writes where a value is missing
C_WORDS = frozenset("""auto break case char const continue default do double else enum extern float for goto if inline
int long register restrict return short signed sizeof static struct switch typedef union unsigned void volatile while
bool true false NULL None True False""".split())


def name_faults(texts):
    """[(the function's C name, what is wrong)] of the names in the functions' C: each parameter and each variable
    declared has to be a name of C, once, and nothing in the C can be one of Python's values (None, True, False)."""
    faults = []
    for text in texts:
        code = re.sub(r"/\*.*?\*/", " ", text, flags=re.S)
        head, _, body = code.partition("\n{\n")
        head = head.strip().split("\n")[-1]
        function = re.fullmatch(r"(?:static )?\w[\w ]*?\**\s*\b(\w*)\((.*)\)", head)
        name = function.group(1) if function else ""
        found = []
        if not name or name in C_WORDS:
            faults.append((name or head, "its own name"))
        for one in (function.group(2) if function else "").split(","):
            if one.strip() not in ("", "void"):
                found.append(re.fullmatch(r"\s*(?:const )?(?:struct )?\w+\s+\**(.*?)\s*", one))
        for line in body.split("\n"):
            # (the declarations come first: a type, then the names with what they start at)
            declared = re.fullmatch(r"\t(?:const )?(?:struct )?(?:u?int\d+_t|bool|float|double|(?<=struct )\w+) (.*);", line)
            if declared is None:
                break
            for one in re.split(r", (?=\**\w* ?=|= )", declared.group(1)):
                found.append(re.match(r"\**(.*?) ?=", one) or re.match(r"\**(.*)", one))
        seen = set()
        for one in found:
            word = one.group(1) if one else ""
            if not re.fullmatch(r"[A-Za-z_]\w*", word) or word in C_WORDS:
                faults.append((name, f"'{word}' is declared"))
            elif word in seen:
                faults.append((name, f"{word} is declared twice"))
            seen.add(word)
        for word in sorted(set(re.findall(r"(?<![\w.>])(?:None|True|False)\b", body))):
            faults.append((name, f"{word} is in its code"))
    return faults


def checked_default(pad, target, keys=None):
    """The lines of a switch's default for a jump past its table: none, or the check (CHECKED_JUMPS), but for a
    switch that has every target it can have ('keys', its cases' addresses, in CLOSED_SWITCHES)."""
    if not CHECKED_JUMPS or keys is not None and frozenset(keys) in CLOSED_SWITCHES:
        return []
    return [pad + "default:", pad + f"\t{cpu.current.invalid_jump}({target});"]


def ends_in_switch(body):
    """True if the last statement of a function's 'body' (its lines, one tab in) is a switch with no default:
    every case of it returns, or the function would go on past it."""
    heads = [index for index, line in enumerate(body)
             if line.startswith("\t") and not line.startswith("\t\t") and line not in ("\t{", "\t}")
             and not line.startswith(("\tcase ", "\tdefault:"))]
    return bool(heads) and body[heads[-1]].startswith("\tswitch (") and body[-1] == "\t}" \
        and "\tdefault:" not in body[heads[-1]:]


def largest_value(node):
    """The largest value 'node' can have, from its own bits: a number, a read as wide as it is, a mask, a
    shift, a cut, a sum; None when nothing bounds it below its width."""
    width = (1 << getattr(node, "bits", 32)) - 1 if getattr(node, "bits", 32) <= 64 else None
    if isinstance(node, ir.Const):
        return node.value
    if isinstance(node, ir.Load):
        return width
    if isinstance(node, ir.Op):
        if node.name in ("zext", "fits", "trunc"):
            inner = largest_value(node.args[0])
            return min(inner, width) if inner is not None else width
        if node.name == "and":
            bounds = [largest_value(arg) for arg in node.args]
            known = [bound for bound in bounds if bound is not None]
            return min(known) if known else width
        if node.name == "shr" and isinstance(node.args[1], ir.Const):
            inner = largest_value(node.args[0])
            return inner >> node.args[1].value if inner is not None else None
        if node.name in ("or", "xor"):
            bounds = [largest_value(arg) for arg in node.args]
            if None not in bounds:
                return min((1 << max(bound.bit_length() for bound in bounds)) - 1, width)
        if node.name == "add":
            bounds = [largest_value(arg) for arg in node.args]
            if None not in bounds and sum(bounds) <= width:
                return sum(bounds)
    return None


# with the tables loaded from the game's assets (memory.LOADED_TABLES), a table is read by its name only where the
# read is known to end inside the length symbols.txt gives it (NAME[COUNT], or one element): anywhere else by the
# program's address, which the runtime checks (a table's copy ends where it does: past it the C would read whatever
# the host has there). Off, every read of a named table is by its name
CHECKED_TABLES = False
# ... and a table's offset is bounded by what the registers in it were set to as well (way = way & 3u, a statement
# before the read), not by the read's own expression alone. Off, as it was
BOUNDS_THROUGH_DEFINITIONS = False


def largest_offset(node):
    """largest_value, of a number of elements times their size too (a product or a left shift by a constant
    that stays inside its width); None when nothing bounds it."""
    found = largest_value(node) if not (isinstance(node, ir.Op) and node.name in ("add", "zext", "fits")) else None
    if found is not None or not isinstance(node, ir.Op):
        return found
    width = (1 << node.bits) - 1
    if node.name in ("zext", "fits"):
        inner = largest_offset(node.args[0])
        return largest_value(node) if inner is None else min(inner, width)
    if node.name == "add":
        bounds = [largest_offset(arg) for arg in node.args]
        return sum(bounds) if None not in bounds and sum(bounds) <= width else None
    if node.name in ("mul", "shl") and isinstance(node.args[1], ir.Const):
        inner = largest_offset(node.args[0])
        if inner is None or node.name == "shl" and node.args[1].value >= node.bits:
            return None
        found = inner * node.args[1].value if node.name == "mul" else inner << node.args[1].value
        return found if found <= width else None
    return None


def offset_range(node):
    """(lowest, highest) of 'node' read as a signed offset: true integers, one of which the value is mod 2^bits (so
    that x + FFFFFFFFh is x - 1); every value of its width where nothing says less (memory.TABLE_OFFSETS)."""
    top = (1 << node.bits) - 1
    every = (0, top)
    if isinstance(node, ir.Const):
        value = node.value & top
        value -= top + 1 if value > top >> 1 else 0
        return value, value
    if not isinstance(node, ir.Op):
        return every
    name, args = node.name, node.args
    if name in ("zext", "sext"):
        width = args[0].bits
        low, high = offset_range(args[0])
        if name == "zext":
            return (low, high) if low >= 0 else (0, (1 << width) - 1)
        half = 1 << (width - 1)
        return (low, high) if -half <= low and high < half else (-half, half - 1)
    if name in ("trunc", "fits"):
        low, high = offset_range(args[0])
        return (low, high) if 0 <= low and high <= top else every
    found = None
    if name == "add":
        ranges = [offset_range(arg) for arg in args]
        found = sum(low for low, _ in ranges), sum(high for _, high in ranges)
    elif name == "sub":
        (low, high), (less, more) = offset_range(args[0]), offset_range(args[1])
        found = low - more, high - less
    elif name == "and" and isinstance(args[1], ir.Const):
        found = 0, args[1].value & top
    elif name in ("mul", "shl", "shr") and isinstance(args[1], ir.Const) and (name == "mul" or args[1].value < node.bits):
        low, high = offset_range(args[0])
        if name == "mul":
            found = low * args[1].value, high * args[1].value
        elif name == "shl":
            found = low << args[1].value, high << args[1].value
        else:
            found = (low >> args[1].value, high >> args[1].value) if low >= 0 else (0, top >> args[1].value)
    # (a result that does not fit in its width wraps: every value)
    return found if found is not None and -(top >> 1) - 1 <= found[0] and found[1] <= top else every


LEADING_CASTS = re.compile(r"^(?:\((?:const )?(?:u?int(?:8|16|32|64)_t|bool)\))+")


def table_offset_text(text):
    """The offset of TABLE{bits}(NAME, offset) with no (uint32_t) in front of one term: the macro takes its offset
    as a uint32_t, so (uint32_t)(int8_t)x and (int8_t)x are the same offset (the C's operators are written with a
    space on each side: a term has none outside its parentheses)."""
    if not text.startswith("(uint32_t)"):
        return text
    rest = text[len("(uint32_t)"):]
    depth = 0
    for char in LEADING_CASTS.sub("", rest):
        depth += 1 if char in "([" else -1 if char in ")]" else 0
        if char == " " and depth == 0:
            return text
    return rest


def offset_switch(value, keys):
    """For code at base + offset with an offset that is no index times a stride: (the offset, {case address:
    its offset}), or None."""
    if isinstance(value, ir.Op) and value.name == "add":
        left, right = value.args
        base, offset = (left, right) if isinstance(left, ir.Const) else (right, left)
        if isinstance(base, ir.Const) and not isinstance(offset, ir.Const):
            start = base.value & 0xFFFFFF
            if all(key >= start for key in keys):
                return offset, {key: key - start for key in keys}
    return None


class Names:
    """How the printer spells the variables of one function."""

    def __init__(self, writer):
        self.writer = writer

    def float_kind(self, node):
        return self.writer.float_kind(node)

    def register(self, index):
        return self.writer.use(("r", index))

    def board_pointers(self, left, right):
        return self.writer.board_pointers(left, right)

    def board_step(self, node, bits):
        return self.writer.board_step(node, bits)

    def register_node(self, node):
        """(C name, bits of the variable) for a register an expression reads."""
        block_numbers.read(self.writer, node)    # (a variable that holds a record's number: only as the number)
        return self.writer.register_read(node)

    def flag(self, name):
        return self.writer.use(("f", name))

    def control(self, name):
        if name == TESTED_CALL:
            return self.writer.tested_text
        return self.writer.control(name)

    def temp(self, temp):
        if memory.ROM_TEMPS and self.writer.temp_kind(temp) is not None:
            return f"address_of({self.writer.temp_name(temp)})", 32    # (one that is a pointer, read as its address)
        return self.writer.temp_name(temp), temp.bits

    def slot(self, node):
        name = self.writer.slot_name(node)
        if node.offset != 0 and self.writer.slot_kind(node.offset) is not None:
            if pointers.SLOTS and self.writer.slot_record(node.offset)[1]:
                raise SystemExit(f"ROM_SLOTS: {self.writer.function.name}: {name}, a pointer into its record, read as "
                                 "a number")
            if memory.SLOT_ELEMENT_POINTERS:
                slot_elements.number_read(self.writer, name)    # (memory.SLOT_ELEMENT_POINTERS: refused)
            return f"address_of({name})", 32    # (a slot that holds a pointer, read as the address the original holds)
        if node.offset in self.writer.float_slots():
            name = f"float_to_bits({name})"     # (a float's slot read for its bits: floats.py reads it as a float)
        return name, (32 if node.offset == 0 else self.writer.slot_bits(node))

    def float_slot(self, node):
        """The C name of a stack slot that holds a float, or None (FunctionWriter.float_slots)."""
        return self.writer.slot_name(node) if node.offset in self.writer.float_slots() else None

    def pointer(self, node):
        """True if 'node' reads a variable the function reads fields through (FunctionWriter.typed_bases), or
        a register the C keeps a pointer in."""
        if self.writer.kept_node(node) is not None:
            return True
        return isinstance(node, ir.Reg) and self.writer.register_read(node)[0] in self.writer.pointer_names

    def moved_place(self, node, distance):
        """C for the address 'distance' bytes on from where 'node' points when it reads a pointer that walks
        its record (FunctionWriter.walk_steps), where a place of the record starts there
        (address_of(&group->item_list_offset)); None for any other node, or past the record."""
        writer = self.writer
        if not isinstance(node, ir.Reg):
            return state_tables.place(writer, node, distance)    # (memory.STATE_OFFSET_TABLES)
        if (memory.STATE_KEPT_PLACES or memory.STATE_BELOW) and (not writer.walks or (writer.kept_node(node) or
                                                                                    (None,))[0] not in writer.walks):
            return writer.kept_place(node, distance)
        if not writer.walks:
            return None
        found = writer.kept_node(node)
        if found is None or found[0] not in writer.walks:
            return None
        offset = writer.walk_offset(node.index) + distance
        if offset == 0:
            return f"address_of({found[0]})"
        size = pointers.STRUCTS[found[1]]
        if found[1] in pointers.ELEMENTS:
            if offset % size:
                return None
            count = offset // size    # (another of its values: the address of the pointer moved by values)
            return f"address_of({found[0]} {'+' if count > 0 else '-'} {abs(count)})"
        if offset > 0 and not offset % size and memory.BOARD_RECORD_ARRAYS \
                and found[1] in {block[2] for block in memory.board_record_arrays()}:
            # (a record of BOARD_RECORD_ARRAYS that many on: the address of the pointer moved by records)
            count = offset // size
            return f"address_of({found[0]} + {memory.record_distance(found[1], count) or count})"
        if not 0 < offset < size:
            return None
        member = writer.walk_member(found[1], offset)
        return f"address_of(&{found[0]}->{member})" if member is not None else None

    def kept(self, node):
        """The C name of a pointer the C keeps that 'node' reads, or None (one that walks its record, where
        it points past the start of the record: the address of a place in it)."""
        found = self.writer.kept_node(node)
        if found is not None and found[0] in self.writer.walks and self.writer.walk_offset(node.index):
            return None
        if found is None:
            # (a ROM field's: its pointer in the host part; a table of links': its element)
            return self.rom_field_pointer(node) or self.link_pointer(node)
        return found[0]

    def rom_field_pointer(self, node):
        """The C of the host part's pointer when 'node' reads a ROM field (memory.ROM_FIELDS) whole, else None."""
        writer = self.writer
        while isinstance(node, ir.Op) and node.name in ("zext", "fits") and node.bits >= 32:
            node = node.args[0]
        if not (writer.emitter.rom_fields or writer.emitter.record_fields or writer.emitter.global_fields) \
                or not isinstance(node, ir.Load) \
                or node.bits != 32:
            return None
        place = writer.memory(node.address, node.bits, id(node))
        field = writer.rom_field(place[0]) if place is not None else None
        return writer.rom_host(field[0], field[1], field[2]) if field is not None else None

    def link_pointer(self, node):
        """The C of the pointer 'node' reads whole out of a table of links (memory.ROM_LINK_TABLES) or of a
        native record's link member (memory.ROM_LINK_RECORDS), else None."""
        found = self.writer.link_element(node)
        return found[0] if found is not None else None

    def link_zero(self, node):
        """The same, for cprint's signed comparisons of a link with 0 (0 < link: link != NULL)."""
        return self.link_pointer(node)

    def board_member_zero(self, left, right):
        """The C of a native record's member that holds a pointer into an array of the board's areas
        (memory.BOARD_LINK_MEMBERS) when one side of a comparison reads it and the other is 0 (none: NULL), or None."""
        for one, other in ((left, right), (right, left)):
            while isinstance(one, ir.Op) and one.name in ("zext", "fits"):
                one = one.args[0]
            found = self.writer.board_member(one) if isinstance(other, ir.Const) \
                and other.value == self.writer.board_member_none(one) else None
            if found is not None:
                return found[1]
        return None

    def link_not_negative(self, node):
        """The same for 0 <= a link, or how far back its walk goes (FunctionWriter.back_link; none of them 0)."""
        kept = self.writer.kept_node(node) if self.writer.back_link(node) is not None else None
        return kept[0] if kept is not None else None

    def mixed_zero(self, node):
        """The C of the number of a field that holds a link or a number (memory.ROM_MIXED) that 'node' reads,
        for its test for 0 beside its pointer's, or None."""
        return self.writer.mixed_load_number(node)

    def link(self, load):
        """True if 'load' reads a field or variable that holds the low half of an object's address."""
        field = self.writer.fields.get(id(load))
        if field is not None and field[0] in pointers.STRUCTS:
            family = self.writer.field_family(field)
            found = pointers.SCOPED_TARGETS.get((field[0], family, field[1])) if family is not None else None
            if found is None:
                found = pointers.TARGETS.get((field[0], field[1]))
        elif isinstance(load.address, ir.Const):
            found = pointers.TARGETS.get(("global", load.address.value & 0xFFFFFF))
        else:
            found = None
        return found is not None and found[1] == 16

    def memory(self, load):
        """(C text, signed) for memory with a name, or None. A read of several fields' bytes at once is
        those fields put together (composed_read)."""
        seen = len(self.writer.new_marks)
        block_calls.read(self.writer, load)    # (memory.BLOCK_CALLS: the layer's values are never read)
        found = self.writer.memory(load.address, load.bits, id(load))
        if memory.TABLE_OFFSETS and (found is None or found[0].startswith(f"{memory.ROM_MACRO}{load.bits}(")):
            # (a read only: nothing a store writes to is a TABLE)
            place = self.writer.table_place(load.address, load.bits, found is None)
            if place is not None:
                return self.writer.table_offset(load.address, load.bits, place, seen), False
        if found is None and memory.ROM_QUEUES and self.writer.queue_place(load.address) is not None:
            raise SystemExit(f"ROM_QUEUES: {self.writer.function.name}: "
                             f"{self.writer.queue_place(load.address)[1]} read by its address")
        flags = self.writer.flags_load(load) if found is not None and self.writer.emitter.rom_flags else None
        if flags is not None:
            return flags[0], False    # (the bits beside a queue's link: flags_load has seen that only they are read)
        if found is not None and (self.writer.emitter.rom_fields or self.writer.emitter.record_fields
                                  or self.writer.emitter.global_fields) \
                and self.writer.rom_field(found[0]) is not None:
            linked = self.writer.mixed_board_link(found[0])
            if linked is not None:
                return f"address_of({linked[0]})", False    # (a number that is a pointer into the board's areas)
            number = self.writer.mixed_number(found[0])
            if number is not None:
                return number, False    # (a field that holds a number at times, read as one: the bytes')
            base_text, family, member = self.writer.rom_field(found[0])[:3]
            if self.writer.emitter.state_link(family, member):
                # (a state link read as the address the original holds: the pointer's)
                return f"address_of({self.writer.rom_host(base_text, family, member)})", False
            raise SystemExit(f"ROM_FIELDS: {self.writer.function.name}: {found[0]} read as a number")
        if found is not None and self.writer.emitter.board_link_tables:
            name = re.match(r"[A-Za-z_]\w*", found[0])
            if name is not None and name.group(0) in self.writer.emitter.board_link_tables:
                raise SystemExit(f"BOARD_LINK_TABLES: {self.writer.function.name}: {found[0]} read as a number")
        if found is not None and self.writer.board_link_load(load) is not None and not (
                isinstance(self.writer.current, ir.SetTemp) and self.writer.current.value is load
                and memory.ROM_TEMPS and self.writer.temp_kind(self.writer.current.temp) is not None):
            raise SystemExit(f"BOARD_LINK_WALKS: {self.writer.function.name}: {found[0]} read as a number")
        if found is not None and self.writer.board_member(load) is not None:
            raise SystemExit(f"BOARD_LINK_MEMBERS: {self.writer.function.name}: {found[0]} read as a number")
        if found is not None and self.writer.state_byte_member(load) is not None:
            raise SystemExit(f"STATE_BYTE_MEMBERS: {self.writer.function.name}: {found[0]} read as a number")
        if found is not None and self.writer.board_step_member(load) is not None:
            raise SystemExit(f"BOARD_STEP_MEMBERS: {self.writer.function.name}: {found[0]} read as a number of bytes")
        table = self.writer.link_table_of(found[0]) if found is not None else None
        if table is not None:
            pair = (self.writer.function.name, table)
            if pair in memory.ROM_LINK_NUMBERS and self.writer.link_element(load) is not None:
                self.writer.emitter.link_numbers_used.add(pair)
                return f"address_of({found[0]})", False
            raise SystemExit(f"ROM_LINK_TABLES: {self.writer.function.name}: {found[0]} read as a number")
        if found is not None and self.writer.emitter.link_elements and isinstance(load, ir.Load) \
                and self.writer.link_walked(load) is not None:
            raise SystemExit(f"ROM_LINK_TABLES: {self.writer.function.name}: {found[0]} read as a number")
        if found is not None and self.writer.emitter.link_records and isinstance(load, ir.Load) \
                and self.writer.link_record_member(load) is not None:
            # (a link member of a record the loader makes native: the number's name where it holds a number at
            # other times, memory.ROM_LINK_MIXED; else no number is there to read)
            number = self.writer.link_member_number(load, found[0])
            if number is not None:
                return number, found[1]
            raise SystemExit(f"ROM_LINK_RECORDS: {self.writer.function.name}: {found[0]} read as a number")
        field = self.writer.fields.get(id(load)) if self.writer.emitter.link_records else None
        if field is not None and any(what == "self" and offset == field[1] for _name, offset, what, _detail, _count
                                     in self.writer.emitter.link_records.get(field[0], ())):
            raise SystemExit(f"ROM_LINK_RECORDS: {self.writer.function.name}: how far from its place a link of "
                             f"{field[0]} leads, read as a number")
        if found is not None and self.writer.emitter.link_records and isinstance(load, ir.Load) \
                and self.writer.word_record(load) is not None:
            raise SystemExit(f"ROM_LINK_RECORDS: {self.writer.function.name}: {found[0]} and the byte on top of it read "
                             "as a number")
        if found is not None and found[0].startswith(("AS", "AT")) and cprint.part_read(found[0]) is None:
            composed = self.writer.composed_read(load.address, load.bits, id(load))
            if composed is not None:
                return composed, False
        if found is not None and self.writer.half_access(load.address, load.bits, id(load)):
            return f"(0xFF00u | {found[0]})", False    # (a byte of a memory of HALF_AREAS read as its halfword)
        return found[:2] if found is not None else None

    def board_register(self, address):
        """Name of the board register at a constant address, or None."""
        return self.writer.emitter.memory.register(address)

    def device_register(self, address):
        """Name of the register of a device at a constant address (io_read8...), or None."""
        return self.writer.emitter.memory.device(address)

    @property
    def device_reader(self):
        """What reads a register of a device by its name: by its number (memory.DEVICE_NUMBERS) or its address."""
        return memory.DEVICE_READ if memory.DEVICE_NUMBERS else "io_read"


class Printer(cprint.Printer):
    def __init__(self, writer):
        super().__init__(Names(writer))
        self.writer = writer

    def constant_name(self, node):
        return self.writer.rom_address_name(node)

    def number_name(self, node):
        named = self.writer.emitter.constants.get((self.writer.function.name, node.value))
        if named is not None and "(" in named and id(node) in self.bit_operands():
            return None     # a macro of the runtime's is a place (a screen's edge), never a mask or a shift
        if named is not None:
            self.writer.emitter.constants_used.add((self.writer.function.name, node.value))
        return named

    def bit_operands(self):
        """ids of the constants the function masks, combines or shifts with (and, or, xor, shifts)"""
        found = getattr(self.writer, "_bit_operands", None)
        if found is None:
            found = {id(arg) for block in self.writer.function.blocks.values()
                     for statement in block.statements + [block.end]
                     for expression in ir.statement_expressions(statement) for node in ir.walk(expression)
                     if isinstance(node, ir.Op) and node.name in ("and", "or", "xor", "shl", "shr", "sar")
                     for arg in node.args if isinstance(arg, ir.Const)}
            self.writer._bit_operands = found
        return found

    def window(self, node):
        """An unsigned test of a 16-bit value against a range a window line names (x - a < b, x < b, x >= b
        and the like: a <= x < a + b or outside it), as the runtime's macro: MACRO(x, ...) or !MACRO(x, ...);
        None when it is not one."""
        windows = self.writer.emitter.windows
        if not windows or node.name not in ("ult", "ule") or node.args[0].bits != 16:
            return None
        left, right = node.args
        inside = isinstance(right, ir.Const) and not isinstance(left, ir.Const)
        if not inside and not (isinstance(left, ir.Const) and not isinstance(right, ir.Const)):
            return None
        value, limit = (left, right) if inside else (right, left)
        start = 0
        if isinstance(value, ir.Op) and value.name == "sub" and isinstance(value.args[1], ir.Const) \
                and not isinstance(value.args[0], ir.Const):
            value, start = value.args[0], value.args[1].value & 0xFFFF
        # x < b: b values from a; x <= b: b + 1 of them; b < x: outside b + 1 of them; b <= x: outside b
        count = (limit.value & 0xFFFF) + ((node.name == "ule") == inside)
        found = windows.get((self.writer.function.name, start, start + count))
        if found is None:
            return None
        self.writer.emitter.windows_used.add((self.writer.function.name, start, start + count))
        macro, arguments = found
        text = f"{macro}({', '.join([self.exact(value).text] + list(arguments))})"
        return cprint.Value(text if inside else f"!{text}", cprint.PRIMARY if inside else cprint.UNARY, True, "int")

    def emit(self, node):
        drawn = draw_branches.printed(self.writer, node) if memory.DRAW_CALLS else None
        if drawn is not None:
            return cprint.Value(drawn, cprint.PRIMARY, True, "int")    # (the image record's member: DRAW_CALLS)
        top = word_reads.printed(self.writer, node) if memory.WORD_RECORD_READS else None
        if top is not None:
            return cprint.Value(top, cprint.PRIMARY, True, "int")    # (the byte on top: WORD_RECORD_READS, step 9 v9j)
        if isinstance(node, ir.Const):
            marked = self.writer.marked_name(node)
            if marked is not None:
                return cprint.Value(marked, cprint.PRIMARY, True, "u64" if node.bits == 64 else "u32")
            named = self.number_name(node)
            if named is not None:
                # a number the function uses, by its name (symbols.txt constant lines); a macro of the runtime's,
                # NAME(ARGS), is an int
                return cprint.Value(named, cprint.PRIMARY, True,
                                    "int" if "(" in named else "u64" if node.bits == 64 else "u32")
        if memory.STATE_RECORD_NUMBERS and isinstance(node, ir.Op) and node.name in ("and", "shr") \
                and id(node) in self.writer.record_numbers():
            # (a record's address masked in its array's page: its number in the array, memory.STATE_RECORD_NUMBERS)
            return cprint.Value(self.writer.record_numbers()[id(node)], cprint.BIT_AND, True, "u64")
        if memory.STATE_POINTER_COMPARES and isinstance(node, ir.Op) and node.name in ("eq", "ne") \
                and len(node.args) == 2 and all(isinstance(arg, ir.Reg) and arg.bits == pointers.POINTER_BITS
                                                for arg in node.args):
            kept = [self.writer.kept_node(arg) for arg in node.args]
            if None not in kept and kept[0][1] == kept[1][1] and kept[0][1] in pointers.STRUCTS \
                    and not any(each[0] in self.writer.walks for each in kept):
                # (two records of one structure: the same record where the same pointer, memory.STATE_POINTER_COMPARES)
                self.writer.emitter.pointer_compares_used.add(self.writer.function.name)
                return cprint.Value(f"{kept[0][0]} {'==' if node.name == 'eq' else '!='} {kept[1][0]}",
                                    cprint.EQUALITY, True, "int")
        if memory.STATE_PAGE_WALKS and isinstance(node, ir.Op) and node.name in ("eq", "ne") \
                and isinstance(node.args[0], ir.Reg) and isinstance(node.args[1], ir.Const):
            view = self.writer.context_view_read(node.args[0])
            page = self.writer.page_bytes(node.args[1].value, view[1]) if view is not None else None
            if page is not None:    # (the page's start, which the walk stops at)
                return cprint.Value(f"{view[0]} {'==' if node.name == 'eq' else '!='} {page}", cprint.EQUALITY, True, "int")
        if isinstance(node, ir.Op):
            framed = self.window(node)
            if framed is not None:
                return framed
        if isinstance(node, ir.Op) and node.name == "stack_address":
            raise EmitError(f"{self.writer.function.name}: a stack address is used as a value")
        if isinstance(node, ir.EntryPoint):
            return cprint.Value("entry_point", cprint.PRIMARY, True, "u32")
        if isinstance(node, ir.Op) and node.name in ("eq", "ne") and node.args[1] == ir.Const(0, node.args[1].bits):
            test = self.writer.bit_test(node.args[0]) or self.writer.all_zero(node.args[0])
            if test is not None:
                return cprint.Value(f"({test}) {'==' if node.name == 'eq' else '!='} 0u", cprint.EQUALITY, True, "int")
        if isinstance(node, ir.Const) and node.bits == cpu.current.address_bits and id(node) not in self.writer.numbers()                 and not node.number:
            if node.value in self.writer.emitter.code_addresses and id(node) not in self.writer.sum_operands():
                if memory.CODE_FIELDS:
                    # (only a store into a code field holds a function's number, which the store prints itself:
                    # memory.CODE_FIELDS)
                    raise SystemExit(f"{self.writer.function.name}: the code address {node.value:06X} used other "
                                     f"than stored into a code field (memory.CODE_FIELDS)")
                # the address of code the program stores in a slot (an object's handler): its name
                return cprint.Value(self.writer.emitter.code_addresses[node.value], cprint.PRIMARY, True, "u32")
            named = self.writer.emitter.address_text(node.value)
            if named is not None:
                return cprint.Value(named[0], named[1], True, "u32")
            if 0x10000 <= node.value < 0x200000 and node.value & 0xFFFF and id(node) not in self.writer.sum_operands() \
                    or 0x100000 <= node.value < 0x200000 and node.value & 0xFFFF:
                near = self.writer.emitter.label_before(node.value) \
                    if id(node) in self.writer.sum_operands() else None
                if near is not None:
                    # a table's address plus a few bytes, plus an index: the bytes into the data label
                    return cprint.Value(f"{near[0]}_ADDRESS + 0x{near[1]:X}u", cprint.ADD, True, "u32")
                # an address in the ROM nothing names yet
                self.writer.emitter.raw_addresses.setdefault(node.value, set()).add(self.writer.function.name)
            elif node.value in self.writer.emitter.referenced and id(node) not in self.writer.sum_operands():
                # an address below 0x10000 an instruction names (absolute or PC-relative): a few bytes into a
                # piece of data (a text's characters past its place), or one nothing names yet (in a sum, as
                # above 0x10000, a table of branches the code jumps into is no value of its own)
                near = self.writer.emitter.label_before(node.value)
                if near is not None:
                    return cprint.Value(f"{near[0]}_ADDRESS + 0x{near[1]:X}u", cprint.ADD, True, "u32")
                self.writer.emitter.raw_addresses.setdefault(node.value, set()).add(self.writer.function.name)
        if memory.HALF_AREAS and isinstance(node, ir.Op) and node.name == "trunc" and node.bits <= 8:
            load = node.args[0]
            while isinstance(load, ir.Op) and load.name in ("zext", "fits"):
                load = load.args[0]
            if isinstance(load, ir.Load) and self.writer.half_access(load.address, load.bits, id(load)):
                # (only the low byte of a halfword of a memory of HALF_AREAS: its byte)
                found = self.writer.memory(load.address, load.bits, id(load))
                if found is not None:
                    return cprint.Value(found[0], cprint.PRIMARY, node.bits == 8, "int")
        if memory.BOARD_ARRAY_HELPERS and memory.array_kinds():
            if isinstance(node, ir.Op) and node.name == "trunc" and node.bits == 16:
                arg = node.args[0]
                if isinstance(arg, ir.Reg):
                    kept = self.writer.kept_node(arg)
                    if kept is not None and kept[1] in memory.array_kinds():
                        arrays = [(start, member) for start, member, kind, count in memory.board_arrays()
                                  if kind == kept[1]
                                  and start >> 16 == (start + memory.element_bytes(kind) * count - 1) >> 16]
                        if len(arrays) == 1:
                            start, member = arrays[0]
                            return cprint.Value(
                                f"LINK_OF({memory.block_owner(start)}->{member}, {kept[0]})",
                                cprint.PRIMARY, True, "int")
        return super().emit(node)


SELF_ASSIGNMENT = re.compile(r"([A-Za-z_][A-Za-z0-9_]*) = \1;")
REPEAT_MINIMUM = 8    # a group of statements written this many times in a row or more becomes a loop (rerolled)


def rerolled(lines):
    """Runs of one group of simple statements written again and again (the sound driver's 256 LDI in a row)
    as a counted loop: the same statements, run the same number of times."""
    def simple(line):
        return line.endswith(";") and not line.startswith(("return", "goto", "break", "continue", "for ", "if "))
    found = []
    position = 0
    while position < len(lines):
        best = None
        for size in range(1, 9):
            group = lines[position:position + size]
            if len(group) < size or not all(simple(line) for line in group):
                break
            count = 1
            while lines[position + count * size:position + (count + 1) * size] == group:
                count += 1
            if count >= REPEAT_MINIMUM and (best is None or count * size > best[0] * best[1]):
                best = (count, size)
        if best is None:
            found.append(lines[position])
            position += 1
            continue
        count, size = best
        found += [f"for (uint32_t repeat = 0; repeat < {count}u; repeat++)", "{"]
        found += ["\t" + line for line in lines[position:position + size]] + ["}"]
        position += count * size
    return found


ASSIGNED = re.compile(r"([A-Za-z_]\w*) (?:[-+*/%&|^]|<<|>>)?= ")
TEMP_NAME = re.compile(r"Temp\(name='([^']+)'")


def renumbered(head, body, local_name, given=frozenset()):
    """A local variable the C numbered (move_destination_63) because others had its name, which the function
    no longer has (a run rerolled into a loop keeps one group's): its name, in place (the declarations in
    'head', the lines of 'body'). A name symbols.txt gives as it is ('given': a label's, a local line's,
    release_note_screen_1) is no number of the C's. Returns {the name it had: the one it has now}."""
    changed = {}
    words = re.compile(r"(?<![\w.>])[A-Za-z_]\w*")
    used = set(words.findall("\n".join(head + body)))
    declared = [name for line in head if line.startswith("\t") and not line.startswith("\t/*")
                for name in re.findall(r"([A-Za-z_]\w*) = ", line)]
    for name in sorted(declared, key=lambda found: (len(found), found)):
        found = re.fullmatch(r"(\w+)_(\d+)", name)
        if found is None or name in given or found.group(1) in used or local_name(found.group(1)) is None:
            continue
        base = found.group(1)
        pattern = re.compile(rf"(?<![\w.>]){re.escape(name)}\b")
        for lines in (head, body):
            lines[:] = [pattern.sub(base, line) for line in lines]
        used.add(base)
        used.discard(name)
        changed[name] = base
    return changed


def operand_text(text):
    """C 'text' as the operand of a multiplication or a shift: in parentheses unless it is a name, a member or an
    element, or one already in parentheses whole ((near_page & 0xCu) << 7 is no operand of * 2 as it is)."""
    if re.fullmatch(r"[A-Za-z_]\w*(?:(?:->|\.)\w+|\[[^][]*\])*|0x[0-9A-F]+u?|[0-9]+u?", text):
        return text
    depth = 0
    for index, char in enumerate(text):
        depth += {"(": 1, ")": -1}.get(char, 0)
        if depth == 0 and index < len(text) - 1:
            return f"({text})"
    return text if text.startswith("(") else f"({text})"


def constant_parts(node):
    """(the rest, the constants added up, signed) of a value that is something plus or minus constants
    (race - 0x10u - 1u: race and -0x11); (node, 0) for any other."""
    total = 0
    while True:
        while isinstance(node, ir.Op) and node.name in ("trunc", "fits") and node.bits >= 32:
            node = node.args[0]
        if not (isinstance(node, ir.Op) and node.name in ("add", "sub") and isinstance(node.args[1], ir.Const)):
            return node, total
        amount = node.args[1].value & 0xFFFFFFFF
        amount = amount - (1 << 32) if amount & 0x80000000 else amount
        total += amount if node.name == "add" else -amount
        node = node.args[0]


def element_place(struct, offset, inner, layouts):
    """(C of the field of 'struct' at 'offset' a pointer to the array of values 'inner' starts at, its values'
    signedness): the field ("stretch_ends[0]", "settings_magic"), or an element of a field that is an array
    ("stretch_ends[3]"), whose values are as wide as the array's; None where none starts there."""
    bits = pointers.STRUCTS[inner] * 8
    found = layouts.lookup(struct, offset)
    if found is not None and found[0] == offset and found[1] == bits:
        name = layouts.names[struct][offset]
        if name.startswith(("unk_", "var_")):
            return None
        return name + ("[0]" if layouts.array_count(struct, offset) is not None else ""), layouts.signed[struct][offset]
    for (array_struct, start), (element_bits, count) in pointers.FIELD_ARRAYS.items():
        width = element_bits // 8
        if array_struct == struct and element_bits == bits and count and start <= offset < start + count * width \
                and not (offset - start) % width:
            return f"{layouts.names[struct][start]}[{(offset - start) // width}]", layouts.signed[struct][start]
    return None


def nested_element_place(struct, offset, inner, layouts):
    """element_place's for a field of a structure nested in 'struct' at any depth (memory.STATE_NESTED_ELEMENTS): (its
    dotted path, its values' signedness), the field whose values are as wide as those of the array of values 'inner'
    starting at 'offset' (an element of a field that is an array too); None where none starts there, or 'offset' is in
    none of the nested structures."""
    path = ""
    while True:
        inside = None
        for start, (name, sub_struct, count) in sorted(layouts.nested.get(struct, {}).items()):
            size = pointers.STRUCTS.get(sub_struct, 0)
            if size and start <= offset < start + size * count:
                inside = name, sub_struct, count, size, start
        if inside is None:
            break
        name, sub_struct, count, size, start = inside
        number, offset = divmod(offset - start, size)
        path += name + (f"[{memory.record_index(name, number, sub_struct)}]" if count > 1 else "") + "."
        struct = sub_struct
    if not path:
        return None
    found = element_place(struct, offset, inner, layouts)
    return (path + found[0], found[1]) if found is not None else None


def _nested_path(struct, offset, target, layouts):
    """Dotted path from 'struct' to the member at 'offset' (of type 'target', or any when None),
    descending into nested structs recorded in layouts.nested."""
    nested = layouts.nested.get(struct, {})
    for n_off, (name, sub_struct, count) in sorted(nested.items()):
        sub_size = pointers.STRUCTS.get(sub_struct, 0)
        if sub_size == 0:
            continue
        span = sub_size * count
        if n_off <= offset < n_off + span:
            if count > 1:
                idx, rem = divmod(offset - n_off, sub_size)
            else:
                idx, rem = None, offset - n_off
            if rem == 0 and (target is None or target == sub_struct):
                return name if idx is None else f"{name}[{idx}]"
            sub = _nested_path(sub_struct, rem, target, layouts)
            if sub is None:
                return None    # (inside a nested member: none of the outer structure's fields is there)
            return f"{name}[{idx}].{sub}" if idx is not None else f"{name}.{sub}"
    field = layouts.lookup(struct, offset)    # (offset, bits) of the field holding 'offset'
    if field is None or field[0] != offset:
        return None
    if target is not None and (target not in layouts.TYPES or layouts.TYPES[target][0] != field[1]):
        return None    # (a pointer to a structure, or to values of another width, is not this field's)
    return layouts.names.get(struct, {}).get(offset)


def pointer_declaration(ctype, names):
    """The declaration of the pointers 'names' of the type 'ctype' ("const struct sound_cue *", "uint16_t *const *"):
    everything from its first star on goes with each name."""
    base, star, rest = ctype.partition("*")
    return base + ", ".join(f"{star}{rest}{name} = NULL" for name in names) + ";"


def state_place(value, struct, layouts):
    """C for a pointer to the 'struct' at the constant address 'value' when a block of the game's state is
    one there, or holds one (a structure inside it: &game->screen_2.car; for an array of values, a field
    whose values are as wide: &game->screen_1.stretch_ends[0]; a nested member at any depth:
    &game->eeprom.settings.eeprom_write_count); None otherwise."""
    if memory.STATE is None:
        return None
    for address, member, block_struct, count in memory.all_blocks():
        size = pointers.STRUCTS.get(block_struct) if block_struct is not None else None
        if not size or not address <= value < address + size * count:
            continue
        number, offset = divmod(value - address, size)
        place = f"{memory.block_owner(address)}->{member}" + (f"[{memory.record_index(member, number, block_struct)}]" if count > 1 else "")
        if offset == 0 and block_struct == struct:
            return f"&{place}" if count > 1 else f"&{place}"
        inside = layouts.member_at(block_struct, offset, struct)
        if inside is not None:
            return f"&{place}.{inside}"
        if struct in pointers.ELEMENTS:
            found = element_place(block_struct, offset, struct, layouts)
            if found is not None and found[1] == layouts.TYPES[pointers.ELEMENTS[struct]][1]:
                return f"&{place}.{found[0]}"
        path = _nested_path(block_struct, offset, struct, layouts)
        if path is not None:
            return f"&{place}.{path}"
    return None


def state_block(value, struct):
    """(C of the block of the game's state that holds a 'struct' at the constant address 'value', the number of
    the record of it there, or None for a block that is one) when one does (memory.STATE_BLOCKS); else None."""
    if memory.STATE is None:
        return None
    for address, member, block_struct, count in memory.all_blocks():
        size = pointers.STRUCTS.get(block_struct) if block_struct == struct else None
        if size and address <= value < address + size * count and (value - address) % size == 0:
            return f"{memory.block_owner(address)}->{member}", \
                memory.record_index(member, (value - address) // size, block_struct) if count > 1 else None
    return None


def only_block(struct):
    """state_block() for any pointer to a 'struct' when the game's state holds exactly one (one block of one
    record, no other block of that structure); None otherwise."""
    if memory.STATE is None:
        return None
    blocks = [(member, count, address) for address, member, block_struct, count in memory.all_blocks()
              if block_struct == struct]
    if len(blocks) != 1 or blocks[0][1] != 1:
        return None
    return f"{memory.block_owner(blocks[0][2])}->{blocks[0][0]}", None


def group_key(statements):
    """What a group of statements does, its temporaries named by their order in it (an instruction's are
    named after its address: t0109B4_2_operand), so that one instruction's group is equal to the next's."""
    names = {}

    def canonical(found):
        names.setdefault(found.group(1), f"T{len(names)}")
        return f"Temp(name='{names[found.group(1)]}'"
    return [TEMP_NAME.sub(canonical, repr(statement)) for statement in statements]


def same_group_text(texts, position, size, count):
    """True when the C of 'count' groups of 'size' statements from 'position' ('texts': each statement's lines)
    is one group's, but for the names of the variables each group sets before it reads them."""
    def group_lines(start):
        return [line for index in range(start, start + size) for line in texts[index]]

    def assigned(lines):
        names = []
        for line in lines:
            found = ASSIGNED.match(line)
            if found is not None and found.group(1) not in names:
                names.append(found.group(1))
        return names

    def fresh(lines, name):
        """True when the group sets 'name' (a plain assignment) before anything in it reads it."""
        word = re.compile(rf"\b{re.escape(name)}\b")
        for line in lines:
            if word.search(line):
                return line.startswith(f"{name} = ") and not word.search(line[len(name) + 3:])
        return False

    first = group_lines(position)
    if not first:
        return False
    first_names = assigned(first)
    for number in range(1, count):
        other = group_lines(position + number * size)
        other_names = assigned(other)
        if len(other) != len(first) or len(other_names) != len(first_names):
            return False
        mapping = {name: first_name for name, first_name in zip(other_names, first_names) if name != first_name}
        if any(not fresh(other, name) or not fresh(first, first_name) for name, first_name in mapping.items()):
            return False
        if mapping:
            renaming = re.compile(r"\b(" + "|".join(map(re.escape, mapping)) + r")\b")
            other = [renaming.sub(lambda found: mapping[found.group(1)], line) for line in other]
        if other != first:
            return False
    return True


def shared_results(texts):
    """For the C of every function ('texts': its text by anything), the result pointers of each function
    that some call of it gives the same variable as another one ("wait_for_frame(&ignored, &ignored, ...)",
    or a pointer it was itself given twice): {function name: {"p_released", ...}}."""
    params = {}
    for text in texts:
        # (a definition something else replaces reads "void BOARD_ORIGINAL(name)(...)")
        for match in re.finditer(r"^\w[\w ]*?(?:\b[A-Z]+_ORIGINAL\((\w+)\)|\b(\w+))\(([^)\n]*)\)\n\{", text, re.M):
            params[match.group(1) or match.group(2)] = [part.split()[-1].lstrip("*")
                                                        for part in match.group(3).split(", ") if part != "void"]
    shared = {}
    for text in texts:
        for match in re.finditer(r"\b(\w+)\(", text):
            names = params.get(match.group(1))
            if not names:
                continue
            arguments, depth, start, index = [], 0, match.end(), match.end()
            while index < len(text):
                char = text[index]
                if char == "(":
                    depth += 1
                elif char == ")":
                    if depth == 0:
                        arguments.append(text[start:index].strip())
                        break
                    depth -= 1
                elif char == "," and depth == 0:
                    arguments.append(text[start:index].strip())
                    start = index + 1
                index += 1
            if len(arguments) != len(names):
                continue    # (the definition itself, or a prototype)
            pointers = [argument for argument in arguments if re.fullmatch(r"&\w+|p_\w+", argument)]
            for argument, name in zip(arguments, names):
                if argument in pointers and pointers.count(argument) > 1 and name.startswith("p_"):
                    shared.setdefault(match.group(1), set()).add(name)
    return shared


def through_pointer(line, name, param):
    """'line' with the variable 'name' read and set through the result pointer p_'param': &name is the
    pointer, name is *p_param ((*p_param)++, (*p_param)->...)."""
    def replace(match):
        if match.group(1):
            return f"p_{param}"
        after = line[match.end():]
        text = f"(*p_{param})" if after.startswith(("++", "--", "[", "->", ".")) else f"*p_{param}"
        return " " + text if line[:match.start()].endswith(("/", "*")) else text
    return re.sub(rf"(&)?(?<![\w.>]){name}\b", replace, line)


def comment_lines(text, width=105):
    """'text' as a /* */ block of lines at most 'width' wide, the lines after the first indented to its text."""
    lines, line = [], "/*"
    for word in text.split():
        if len(line) + 1 + len(word) > width and line.strip() not in ("/*", ""):
            lines.append(line)
            line = "  "
        line += " " + word
    lines.append(line + " */")
    return lines


CONTROL_MARK = "\x01"    # around a control variable's name while the body is written (name_controls)
CONTROL_PATTERN = "\x01([^\x01]*)\x01"
TESTED_CALL = "\x02call"    # the leaf that stands for the call an if tests, in its condition (condition_text)


def ring_offset_evaluate(node, registers, reads):
    """The number 'node' works out with the registers at 'registers' and the reads 'reads' gives (by id) at theirs;
    None for an operation this does not know (memory.STATE_RING_OFFSETS)."""
    if isinstance(node, ir.Load):
        return reads.get(id(node))
    if isinstance(node, ir.Reg):
        return registers.get(node.index)
    if isinstance(node, ir.Const):
        return node.value
    if not isinstance(node, ir.Op):
        return None
    values = [ring_offset_evaluate(arg, registers, reads) for arg in node.args]
    if any(value is None for value in values):
        return None
    mask = (1 << node.bits) - 1
    if node.name in ("zext", "trunc", "fits"):
        return values[0] & ((1 << node.args[0].bits) - 1) & mask
    operations = {"add": lambda a, b: a + b, "sub": lambda a, b: a - b, "and": lambda a, b: a & b,
                  "or": lambda a, b: a | b, "xor": lambda a, b: a ^ b, "shl": lambda a, b: a << b,
                  "shr": lambda a, b: a >> b, "mul": lambda a, b: a * b}
    if node.name not in operations or len(values) != 2:
        return None
    return operations[node.name](values[0], values[1]) & mask


def ring_stripped(node):
    """'node' without the widenings and narrowings of 32 bits and more around it."""
    while isinstance(node, ir.Op) and node.name in ("trunc", "fits", "zext") and node.bits >= 32:
        node = node.args[0]
    return node


def ring_evaluate(node, index, address, constants):
    """The number 'node' works out with register 'index' at 'address' and the other registers at their
    'constants'; None for an operation this does not know."""
    if isinstance(node, ir.Reg):
        return address if node.index == index else constants.get(node.index)
    if isinstance(node, ir.Const):
        return node.value
    if not isinstance(node, ir.Op):
        return None
    values = [ring_evaluate(arg, index, address, constants) for arg in node.args]
    if any(value is None for value in values):
        return None
    mask = (1 << node.bits) - 1
    name = node.name
    if name in ("zext", "trunc", "fits"):
        return values[0] & ((1 << node.args[0].bits) - 1) & mask
    operations = {"add": lambda a, b: a + b, "sub": lambda a, b: a - b, "and": lambda a, b: a & b,
                  "or": lambda a, b: a | b, "xor": lambda a, b: a ^ b, "shl": lambda a, b: a << b,
                  "shr": lambda a, b: a >> b}
    if name not in operations or len(values) != 2:
        return None
    return operations[name](values[0], values[1]) & mask


class FunctionWriter:
    def __init__(self, emitter, function, after, fields=None, live_in=frozenset(), inline=None):
        self.emitter = emitter
        self.ring_walk_starts = set()    # the records before an array place_in printed (memory.STATE_RING_RECORDS)
        self.do_conditions = {}          # a do loop's condition as printed -> its expression (negated_condition)
        self.inline = INLINE_SINGLE_USE if inline is None else inline
        self.inline_plan = {}      # id(an assignment) -> (the call or return that reads it, the register)
        self.inlined = {}          # (id(that call or return), register) -> the C of the value, put there
        self.inlined_used = set()  # the keys of inlined something took
        # pointers.py: memory accesses that are fields of a structure (with its notes of where the registers point,
        # which a function with no such access needs too for memory.ROM_OWN_POINTERS)
        self.fields = fields if fields or fields is not None and (memory.ROM_OWN_POINTERS or memory.STATE_PAGE_STEPS) \
            else {}
        self.new_marks = []    # the keys marked_name added to emitter.printed_marks, in order (table_offset)
        self.function = function
        self.entry = function.entry
        self.signature = emitter.signatures[function.entry]
        # the registers that are global variables here: the scratch context ones only where they are
        # (signatures.GLOBAL_USERS)
        self.context = set(emitter.context) - signatures.own_scratch(function.entry)
        self.after = after
        self.printer = Printer(self)
        self.temps = {}
        self.temp_bits = {}
        self.slots = {}
        self.slot_widths = {}
        self.slot_kinds = {}    # offset -> the kind of the program's data the slot holds a link to, or None (slot_kind)
        self.signed_pieces = {}    # C of the fields and variables tiling() found -> signed
        self.used = set()
        self.referenced = set()
        self.extra = 0
        self.controls = {}         # control variable of gotos.py -> its C name (control)
        self.tested_calls = {}     # id of an if -> the call written as its test (tested_calls.py)
        self.tested_blocks = set()    # ... and the ids of the blocks that end in one, which do not write it
        self.unread_calls = set()  # ids of the calls written alone: nothing reads the flag they return
        self.tested_counts = {}    # what became of each call that returns a flag (tested_calls.py)
        self.tested_text = None    # the C of the one whose condition is being written
        self.forwarded = set()     # variables of results whose caller's pointer goes straight on (forward_results)
        self.not_copied = set()    # results some way out of the function does not copy back (copy_out)
        self.written = None        # the body as the tree gives it, before forward_results (write)
        self.tree = None           # structure.structured's (tree, labels): another writer of the function may take it
        self.returned = emitter.returned(function.entry)
        self.results = emitter.by_pointer(function.entry)
        self.params = emitter.by_value(function.entry)
        self.has_results = bool(self.results) or self.returned is not None
        self.current = None
        self.local_pointers = {}    # the function's own variables that are C pointers (pointer_locals)
        self.walks = {}             # ... those of them that walk their record (walk_steps)
        entry_registers = {value[1] for value in self.params + self.results if value[0] == "r"}
        # the object family this function belongs to (symbols.txt scoped fields), and where the registers
        # still point at the object its code runs on
        self.family = emitter.family_of(function.entry, family_struct())
        self.global_family = emitter.global_family_of(function.entry)
        self.own = self.own_object()
        entry_names = {value[1]: emitter.param_name(function.entry, value)
                       for value in self.params + self.results if value[0] == "r"}
        # symbols.txt's names for locals, by the instruction that writes them ("local" lines)
        self.chosen = {(spot, value): name for (entry, spot, value), name in emitter.local_names.items()
                       if entry == function.entry and emitter.local_name(name) is not None}
        self.chosen.update(self.emitter.local_sites_free())
        self.vars = variables.Variables(function, self.context, self.call_registers, self.end_registers,
                                        entry_registers, after, live_in, self.local_hint,
                                        {register: name for register, name in entry_names.items()
                                         if name != register_name(register)},
                                        {key: name for key, name in self.chosen.items() if key[1][0] == "r"},
                                        self.really_reads, self.fresh_outputs, emitter.split_webs,
                                        self.passes_only, self.reads_input, self.scratch_context,
                                        self.context_effects,
                                        {index: emitter.context_name(index) for index in self.scratch_context},
                                        self.returned_value, self.new_kind, self.typed_handbacks,
                                        self.scratch_handed if memory.SCRATCH_HANDED else None,
                                        self.low_part if memory.SCRATCH_LOW_PARTS else None, self.parts_read,
                                        memory.CALLER_WIDE_PARAMETERS.get(emitter.names.get(function.entry), ()))
        if self.vars.handed_locals:
            emitter.scratch_handed_used.add(self.entry)
        if self.vars.low_parts:
            emitter.low_parts_used.add(self.entry)
        self.widths = self.vars.declarations()
        self.local_pointers = self.pointer_locals()
        if memory.DRAW_CALLS:
            draw_calls.plan(self)    # (a sprite written whole as one call of the layer's: memory.DRAW_CALLS)
            draw_calls.typed(self)
        self.device_places = device_places.Places(self)
        self.pointer_names = self.typed_bases()
        # (and the parameters symbols.txt says point at a structure, though the function only puts an address
        # together from them: start_sequence's player, a field of which is IN_PAGE(player, 0x1Bu))
        self.pointer_names |= {self.vars.entry_name(index) for index in emitter.param_pointers.get(function.entry, ())
                               if self.vars.entry_live(index)}
        self.handled = self.handler_families()
        emitter.param_widths[function.entry] = {
            value[1]: self.widths.get(self.vars.entry_name(value[1]) or "", 32)
            for value in self.params if value[0] == "r"}
        if self.vars.entry_reads:
            emitter.param_reads[function.entry] = dict(self.vars.entry_reads)    # (memory.CALLER_WIDE_PARAMETERS)
        emitter.published(function.entry)
        if self.inline:
            self.inline_plan = self.plan_inlines()

    def plan_inlines(self):
        """{id(an assignment of a register): (the call or return that reads it, the register)} for each
        register a statement sets and one call or return reads, as an argument or as what the function hands
        back, with nothing between them that writes what the value reads (and no write of memory or call, if
        it reads memory): where the value can go into that call or return. Whether it does is for the writer
        (hold): the assignment has to come out as a plain "x = value;"."""
        found = {}
        flow = self.emitter.flow
        if flow is None:
            return found

        def why(reason):
            with INLINE_WHY_LOCK:
                INLINE_WHY[reason] = INLINE_WHY.get(reason, 0) + 1
        webs = {}
        for item in list(self.vars.webs.parent):
            webs.setdefault(self.vars.webs.find(item), []).append(item)
        readers = {}    # definition -> [(statement, register of an implicit read, or None)]
        for block in self.function.blocks.values():
            for statement in block.statements + [block.end]:
                for expression in ir.statement_expressions(statement):
                    for node in ir.walk(expression):
                        if isinstance(node, ir.Reg):
                            for definition in self.vars.uses.get(id(node), ()):
                                readers.setdefault(definition, []).append((statement, None))
        for (statement_id, register), definitions in self.vars.implicit.items():
            for definition in definitions:
                readers.setdefault(definition, []).append((self.vars.statement_of(statement_id), register))
        for block in self.function.blocks.values():
            statements = block.statements
            everything = statements + [block.end]
            position_of = {id(statement): position for position, statement in enumerate(everything)}
            for position, statement in enumerate(statements):
                if isinstance(statement, ir.Call) and self.returned is not None and self.returned[0] == "r":
                    register = self.returned[1]    # (what a call hands back, into the return after it)
                elif isinstance(statement, ir.SetReg):
                    register = statement.index
                else:
                    continue
                definition = self.vars.defined.get((id(statement), register))
                if definition is None or cpu.current.register_bits.get(register, 32) != 32:
                    why("no definition, or not 32 bits")
                    continue
                found_readers = readers.get(definition, [])
                if len(found_readers) != 1 or found_readers[0][1] != register:
                    why("not one reader" if len(found_readers) != 1 else "its reader is an expression")
                    continue
                user = found_readers[0][0]
                after = position_of.get(id(user))
                if after is None or after <= position:
                    why("its reader is in another block")
                    continue
                root = self.vars.webs.find(definition)
                if webs.get(root) != [definition]:
                    why("its variable has other definitions")
                    continue
                if self.vars.widths.get(root) != 32 or self.vars.chosen_name(register, [definition]) is not None:
                    why("its variable is named or not 32 bits")
                    continue
                if isinstance(user, ir.Return):
                    if self.returned is None or self.returned[0] != "r" or self.returned[1] != register \
                            or self.emitter.result_structs.get(self.entry) is not None:
                        why("a return of another register")
                        continue
                elif isinstance(user, ir.Call) and user.slot is None and user.target is not None \
                        or isinstance(user, ir.TailCall):
                    arguments, handed = self.call_registers(user)
                    target = self.emitter.resolve(user.target & 0xFFFFFF if isinstance(user, ir.Call) else user.target,
                                                  getattr(user, "entry", None))[0]
                    if register not in arguments or register in handed \
                            or self.emitter.param_structs.get(target, {}).get(register) is not None:
                        why("a call that does not take it as an argument")
                        continue
                else:
                    why("a reader that is not a call or a return")
                    continue
                if isinstance(statement, ir.Call):
                    # the call is the last statement, and the return the one that reads its value
                    if not isinstance(user, ir.Return) or after != position + 1 \
                            or definition not in self.vars.returned_bits:
                        why("a call's value that is not returned next")
                        continue
                    reads, memory = set(), False
                elif partial_keeps(statement):
                    why("a partial write")
                    continue
                else:
                    reads, memory, effect = expressions.direct_reads(statement.value)
                    if effect:
                        why("its value has an effect")
                        continue
                name = self.vars.def_name(statement, register)
                if name is None or name in self.walks or name in self.local_pointers \
                        or self.kept_pointer(register) is not None:
                    why("a pointer the C keeps")
                    continue
                movable = True
                for between in everything[position + 1:after]:
                    written, writes_memory = expressions.writes_of(between, flow)
                    if reads & written or memory and writes_memory:
                        movable = False
                        break
                if movable:
                    found[id(statement)] = (user, register)
                    why("put into its use")
                else:
                    why("something in between writes what it reads")
        return found

    def printed(self, statement):
        """The lines of a statement; one that goes into the call or the return that reads it is held back
        (plan_inlines): its value is what that call or return writes."""
        lines = [line for line in self.statement(statement) if not SELF_ASSIGNMENT.fullmatch(line)]
        field_values.printed(self, statement, lines)    # (memory.FIELD_VALUES, step 9 r9g)
        planned = self.inline_plan.get(id(statement))
        if planned is not None and len(lines) == 1:
            found = SIMPLE_ASSIGNMENT.fullmatch(lines[0])
            if found is not None and found.group(1) == self.vars.def_name(statement, planned[1]) \
                    and "ignored" not in found.group(2):
                self.inlined[(id(planned[0]), planned[1])] = found.group(2)
                return []
        return lines

    def inlined_value(self, user, register):
        """The C of the value put into the call or return 'user' for the register, or None."""
        key = (id(user), register)
        if key in self.inlined:
            self.inlined_used.add(key)
            return self.inlined[key]
        return None

    def unused_inlines(self):
        """True if a value held back for a call or a return went into none: the function has to be written
        again without them."""
        return any(key not in self.inlined_used for key in self.inlined)

    def typed_bases(self):
        """The C names of the variables the function reads fields through (the base of an access that is a
        field of a structure), and of those any other memory access starts from (its address, or the
        register it adds a number or an index to): pointers, whatever else their webs hold."""
        names = set()
        for block in self.function.blocks.values():
            for statement in block.statements + [block.end]:
                addresses = [statement.address] if isinstance(statement, ir.Store) and id(statement) in self.fields \
                    else []
                others = [statement.address] if isinstance(statement, ir.Store) and id(statement) not in self.fields \
                    else []
                for expression in ir.statement_expressions(statement):
                    addresses += [node.address for node in ir.walk(expression)
                                  if isinstance(node, ir.Load) and id(node) in self.fields]
                    others += [node.address for node in ir.walk(expression)
                               if isinstance(node, ir.Load) and id(node) not in self.fields]
                    others += [node.args[0] for node in ir.walk(expression)
                               if isinstance(node, ir.Op) and node.name == ir.TABLE_PLACE]
                for address in addresses:
                    # (with INDEXES_NOT_POINTERS, not a number widened into the address: the player times 8 a
                    # record of the players is reached by, PLAYER(PLAYER_ADDRESS(0) + (int16_t)offset))
                    widened = {id(inner) for node in ir.walk(address) if INDEXES_NOT_POINTERS
                               and isinstance(node, ir.Op) and node.name in ("sext", "zext")
                               for inner in ir.walk(node.args[0])}
                    for node in ir.walk(address):
                        if isinstance(node, ir.Reg) and id(node) not in widened:
                            names.add(word_reads.base_name(self, node) or self.register_read(node)[0])
                for address in others:
                    base = address.args if isinstance(address, ir.Op) and address.name == "add" else (address,)
                    for node in base:
                        if isinstance(node, ir.Reg) and node.bits == cpu.current.address_bits:
                            names.add(self.register_read(node)[0])
        return names

    def statement_reading(self, node):
        """id of the statement or block end whose expressions hold 'node' (the one being written when the
        node is in none)."""
        if not hasattr(self, "_readers"):
            self._readers = {}
            for block in self.function.blocks.values():
                for statement in block.statements + [block.end]:
                    for expression in ir.statement_expressions(statement):
                        for inner in ir.walk(expression):
                            self._readers.setdefault(id(inner), id(statement))
        return self._readers.get(id(node), id(self.current))

    def handler_families(self):
        """{definition: family} for the objects this function gives a handler of some family (a spawner
        setting up the object it made): their fields are that family's. An object is what one assignment
        puts in a register (variables.py's definitions, and context_reaching's for the registers the whole
        program shares: the new object a spawner makes current_object), so that one variable may hold a saw
        blade and then the sparks it throws. A handler of no family says nothing (group_leader_wait after
        group_leader_move); handlers of two families, no family."""
        conflict = object()
        found = {}
        for block in self.function.blocks.values():
            for statement in block.statements:
                hit = self.fields.get(id(statement))
                if not isinstance(statement, ir.Store) or hit is None or hit[:2] != (pointers.OBJECT, dataflow.handler_slot()) \
                        or not isinstance(hit[2], ir.Reg) or hit[3] or not isinstance(statement.value, ir.Const):
                    continue
                target = self.emitter.names.get(statement.value.value & 0xFFFFFF)
                family = self.emitter.family_of(statement.value.value & 0xFFFFFF, pointers.OBJECT) if target else None
                if family is None:
                    continue
                for definition in self.reaching(hit[2]):
                    found[definition] = family if found.get(definition, family) == family else conflict
        return {definition: family for definition, family in found.items() if family is not conflict}

    def reaching(self, node):
        """The definitions that reach register node 'node': variables.py's, or context_reaching's for a
        register the whole program shares."""
        if node.index in self.context:
            return self.context_reaching().get(id(node), frozenset())
        return self.vars.uses.get(id(node), frozenset()) if hasattr(self, "vars") else frozenset()

    def context_reaching(self):
        """{id(register node): the definitions that reach it} for the registers the whole program shares
        (global variables in C, which variables.py leaves alone): assignments, calls that may change the
        register, ("entry", n)."""
        if hasattr(self, "_context_reaching"):
            return self._context_reaching
        context = set(self.context)
        uses = {}

        def step(statement, state, record):
            if record:
                for expression in ir.statement_expressions(statement):
                    for node in ir.walk(expression):
                        if isinstance(node, ir.Reg) and node.index in context:
                            uses[id(node)] = state.get(node.index, frozenset())
            if isinstance(statement, ir.SetReg) and statement.index in context:
                state[statement.index] = frozenset([("def", id(statement))])
            elif isinstance(statement, (ir.Call, ir.Effect)):
                for variable in self.emitter.flow.statement_writes(statement):
                    if variable[0] == "r" and variable[1] in context:
                        state[variable[1]] = frozenset([("def", id(statement))])

        blocks = self.function.blocks
        start = {self.function.entry: {index: frozenset([("entry", index)]) for index in context}}
        pending = [self.function.entry]
        while pending:
            label = pending.pop()
            state = dict(start[label])
            for statement in blocks[label].statements:
                step(statement, state, False)
            for successor in blocks[label].successors():
                old = start.get(successor)
                merged = dict(state) if old is None else \
                    {index: old.get(index, frozenset()) | state.get(index, frozenset()) for index in context}
                if merged != old:
                    start[successor] = merged
                    pending.append(successor)
        for label, state in start.items():
            state = dict(state)
            for statement in blocks[label].statements + [blocks[label].end]:
                step(statement, state, True)
        self._context_reaching = uses
        return uses

    def field_family(self, field, statement=None):
        """The family whose scoped fields an access through a pointer reads ('field': pointers.py's note of
        the access): the function's own for its object or the family of the handler it gives the object
        (family_through), else the family symbols.txt says the pointer leads to (object.eggman_scene); None
        if none."""
        struct, _, base, base_offset, family = field[:5]
        found = self.family_through(base, statement) if not base_offset and struct == family_struct() else None
        if found is None and family is None and INSTANCE_FAMILIES_BY_FUNCTION and isinstance(base, ir.Const):
            # (a structure at a fixed address that is of a family in some functions only: TMNT's object 12 is the
            # profile's picture in the attract's profiles, object 40 the van in the car street's exit)
            name = self.emitter.names.get(self.entry, "")
            for (address, prefix), named in INSTANCE_FAMILIES_BY_FUNCTION.items():
                if base.value & 0xFFFFFF == address and (name == prefix or name.startswith(prefix + "_")):
                    return named
        return found if found is not None else family

    def family_through(self, base, statement=None):
        """The family whose fields an access through register node 'base' (in 'statement', the one being
        written by default) reads: the function's own for its object, or the family of the handler the
        function gives the object; None if none."""
        if not isinstance(base, ir.Reg):
            return None
        # the statement the register is read in (a condition is written apart from the block it ends)
        where = id(statement) if statement is not None else self.statement_reading(base)
        if self.family is not None and base.index in self.own.get(where, frozenset()):
            return self.family
        if not getattr(self, "handled", None):
            return None
        # the family of the handler given to the object every definition that reaches here puts there
        families = {self.handled.get(definition) for definition in self.reaching(base)}
        return families.pop() if len(families) == 1 else None

    # ---- registers: the variables of variables.py ----

    @property
    def scratch_context(self):
        """The context registers the game uses as scratch (signatures.SCRATCH_CONTEXT): variables.py makes
        locals of their webs that carry nothing between functions."""
        return set(signatures.SCRATCH_CONTEXT) & set(self.context)

    def context_effects(self, statement):
        """(the scratch context registers a call or an effect reads, or may leave partly as they were; those
        it may write), as the data flow has them: the callee's, a memory slot's code all of them, the
        interrupt handlers' where an effect lets them in."""
        scratch = self.scratch_context
        flow = self.emitter.flow
        if isinstance(statement, ir.Call):
            reads, writes, always = flow.call_effect(statement)
        elif isinstance(statement, ir.TailCall):
            reads, writes, always = flow.combine([statement.target])
        elif isinstance(statement, ir.Effect):
            reads, writes, always = flow.effect(statement)
        else:
            return set(), set()
        written = {variable[1] for variable in writes if variable[0] == "r" and variable[1] in scratch}
        read = {variable[1] for variable in reads if variable[0] == "r" and variable[1] in scratch}
        partly = {index for index in written if not dataflow.register_parts(index, dataflow.FULL) <= set(always)}
        return read | partly, written

    def returned_value(self, statement):
        """{the register a call hands back as the value of the C function it calls (every function it may
        call returns it so): the bits of that value}; empty for the rest (results through pointers, calls
        through slots)."""
        if not isinstance(statement, ir.Call) or statement.slot is not None:
            return {}
        targets = [statement.target & 0xFFFFFF] if statement.target is not None else list(statement.choices)
        found, bits = None, 0
        for target in targets:
            target = self.emitter.resolve(target)[0]
            if target not in self.emitter.signatures:
                return {}
            returned = self.emitter.returned(target)
            if returned is None or returned[0] != "r" or found not in (None, returned[1]):
                return {}
            found = returned[1]
            bits = max(bits, self.emitter.result_bits.get(target, register_bits(found)))
        return {found: bits} if found is not None else {}

    def call_registers(self, statement):
        """(registers a call or tail call reads as arguments, registers it hands back) in C."""
        if isinstance(statement, ir.TailCall):
            targets = [statement.target]
        elif statement.slot is not None:
            return (), ()
        elif statement.target is not None:
            targets = [statement.target & 0xFFFFFF]
        else:
            targets = list(statement.choices)
        arguments, handed = set(), set()
        for target in targets:
            target = self.emitter.resolve(target)[0]
            if target not in self.emitter.signatures:
                continue
            arguments |= {value[1] for value in self.emitter.by_value(target) if value[0] == "r"}
            handed |= {value[1] for value in self.emitter.by_pointer(target) if value[0] == "r"}
            returned = self.emitter.returned(target)
            if returned is not None and returned[0] == "r":
                handed.add(returned[1])
        return arguments, handed

    def low_part(self, statement):
        """For a partial write of a scratch context register in a function where it is the global variable that
        writes only parts no boundary function's end keeps (the parts outside signatures.SCRATCH_CONTEXT's mask,
        proved with memory.SCRATCH_MASKS_PROVED): (the parts it writes, what it writes them with, the register read
        it keeps the rest from); else None. "R &= keep" writes zeros."""
        index, value = statement.index, statement.value
        if index not in self.scratch_context or not isinstance(value, ir.Op):
            return None
        if value.name == "and" and isinstance(value.args[0], ir.Reg) and value.args[0].index == index \
                and isinstance(value.args[1], ir.Const):
            keep, rest, kept = value.args[1].value, ir.Const(0, 32), value.args[0]
            if not all((keep & bits) in (0, bits) for _, bits in dataflow.PARTS):
                return None
            parts = {part for part, bits in dataflow.PARTS if not keep & bits}
        else:
            parts, rest, keep = dataflow.partial_write(statement)
            if not keep:
                return None
            kept = value.args[0].args[0]
        written = sum(bits for part, bits in dataflow.PARTS if part in parts)
        if not parts or written & signatures.SCRATCH_CONTEXT.get(index, 0xFFFFFFFF):
            return None
        return frozenset(parts), rest, kept

    def parts_read(self, statement, index, after, rest_only=False):
        """The parts of register 'index' that 'statement' (a statement or a block end) itself reads, with 'after'
        live after it (cleanup.py's; None: unknown, all of them). 'rest_only': of a low part, what it writes the
        parts it writes with."""
        every = {part for part, _ in dataflow.PARTS}
        if after is None:
            return every
        flow = self.emitter.flow
        reach = flow.reaches.get(id(statement))
        others = {variable for variable in after if not (variable[0] == "r" and variable[1] == index)}
        live = set()
        if rest_only:
            parts, rest, _ = self.low_part(statement)
            wanted = dataflow.parts_mask({variable for variable in after if variable[0] == "r"
                                          and variable[1] == index and variable[2] in parts}, index)
            dataflow.demanded(rest, wanted, live, {}, reach)
        elif isinstance(statement, ir.SetTemp):
            dataflow.demanded(statement.value, dataflow.width(statement.temp.bits), live, {}, reach)
        elif isinstance(statement, (ir.Return, ir.InterruptReturn)):
            live = set(after)    # (what the code after it reads)
        elif isinstance(statement, ir.TailCall):
            live = set(after)
            flow.transfer(statement, live, {}, end=True)
        elif isinstance(statement, (ir.Goto, ir.Branch, ir.Switch, ir.ComputedJump)):
            live = set(others)
            flow.transfer(statement, live, {}, end=True)
        else:
            live = set(after) if isinstance(statement, ir.SetReg) and statement.index == index else set(others)
            flow.transfer(statement, live, {})
        return {variable[2] for variable in live if variable[0] == "r" and variable[1] == index}

    def scratch_handed(self, statement):
        """The scratch context registers that are the global variable here and that call 'statement' takes or hands
        back as C values only: every function it may call has them as registers like the rest (memory.SCRATCH_HANDED).
        Empty for a tail call, a call through a slot, and one to a function with no signature."""
        if not isinstance(statement, ir.Call) or statement.slot is not None:
            return set()
        targets = [statement.target & 0xFFFFFF] if statement.target is not None else list(statement.choices)
        found = set(self.scratch_context)
        for target in targets:
            target = self.emitter.resolve(target)[0]
            if target not in self.emitter.signatures:
                return set()
            found &= signatures.own_scratch(target)
        return found if targets else set()

    def handed_struct(self, statement, index):
        """The structure the call 'statement' hands back a pointer to in register 'index' by its callee's handback
        line (Emitter.handbacks), or None: for a call to one function."""
        if not self.emitter.handbacks or not isinstance(statement, (ir.Call, ir.TailCall)):
            return None
        if statement.target is None:
            return self.chosen_struct(statement, index) if memory.TABLE_CALL_HANDBACKS else None
        target = self.emitter.resolve(statement.target & 0xFFFFFF, getattr(statement, "entry", None))[0]
        return self.emitter.handback_struct(target, index)

    def chosen_struct(self, statement, index):
        """The kind of array of the board's areas (memory.array_kinds) every function a call through a table
        ('statement', ir.Call with choices) may call hands back in register 'index', by a handback line or as its
        result; the ones that leave the register alone count for none. None for any other."""
        choices = getattr(statement, "choices", ())
        if not choices or not memory.array_kinds():
            return None
        found = set()
        for choice in choices:
            target = self.emitter.resolve(choice & 0xFFFFFF, None)[0]
            signature = self.emitter.signatures.get(target)
            if signature is None:
                return None
            if ("r", index) not in signature.results:
                continue
            handed = self.emitter.handback_struct(target, index)
            if handed is None and self.emitter.returned(target) == ("r", index):
                handed = self.emitter.result_structs.get(target)
            found.add(handed)
        if len(found) != 1 or not found <= memory.array_kinds():
            return None
        self.emitter.step7_used.add("TABLE_CALL_HANDBACKS")
        return found.pop()

    def handback_name(self, statement, index):
        """The name the call 'statement' hands a value back under in register 'index' by its callee's handback line
        (the result's name), or None: for a call to one function with such a line for the register."""
        if not self.emitter.handbacks or not isinstance(statement, (ir.Call, ir.TailCall)) or statement.target is None:
            return None
        target = self.emitter.resolve(statement.target & 0xFFFFFF, getattr(statement, "entry", None))[0]
        found = self.emitter.handbacks.get(target, {}).get(index)
        return self.emitter.result_name(target, ("r", index)) if found is not None else None

    def typed_handbacks(self, statement):
        """The registers the call 'statement' hands typed pointers back in (handed_struct): each a variable of its
        own in the caller, never the shared 'ignored' (variables.Variables.ignored)."""
        if not self.emitter.handbacks or not isinstance(statement, (ir.Call, ir.TailCall)):
            return set()
        return {index for index in range(32) if self.handed_struct(statement, index) is not None}

    def new_kind(self, statement):
        """True where the assignment 'statement' gives its register a value of another kind than the one it works
        it out from, by pointers.py's notes of where the registers point (with memory.ROM_LINK_RECORDS on): a
        record of a kind the loader makes native from a number (its index: &stage_roadside_surface_lists[stage]),
        or the records that follow a record from the record (RECORD_ARRAYS: frame + 2 is frame->pieces). The
        value is a variable of its own, not the one the register held changed (variables.Variables)."""
        if device_offsets.offset_place(self, statement):
            return True    # (an offset, then the device's place it picks: memory.DEVICE_OFFSET_PLACES)
        if state_tables.new_record(self, statement):
            return True    # (a number, then the state's record it picks: memory.STATE_SHIFTED_NUMBERS)
        if made_places.number_place(self, statement):
            return True    # (a number, then the state's place it picks: memory.STATE_NUMBER_PLACES)
        if memory.DEVICE_PLACES and isinstance(statement, ir.SetReg) \
                and device_places.unit(statement.value) is not None:
            return True    # (a number, then the place in the device it picks: memory.DEVICE_UNITS)
        if not (self.emitter.link_records or pointers.RECORD_VALUES or memory.ROM_QUEUES
                or memory.ROM_OWN_POINTERS) or not isinstance(statement, ir.SetReg):
            return False
        if statement.value == ir.op("and", (ir.Reg(statement.index), ir.Const(0xFFFFFF, 32)), 32) \
                and statement.index in self.word_registers():
            return True    # (the link of a value with a byte on top: the record's pointer, then its link)
        moves = getattr(self.fields, "moves", None)
        found = moves.get(id(statement)) if moves else None
        if found is None or found[1] is None or found[1][0] not in pointers.STRUCTS:
            return False
        held, after = found[0].get(statement.index), found[1]
        if (held is None or held[0] != after[0]) and (self.function.name, after[0]) in memory.ROM_OWN_POINTERS:
            self.emitter.own_pointers_used.add((self.function.name, after[0]))
            return True    # (a number, then the record it picks: size_step = size_steps + sprite_size_step)
        if held is None:
            return after[0] in self.emitter.link_records
        if after[0] in memory.ROM_QUEUES and held[0] != after[0]:
            return True    # (a record of the state's array of them: upload = upload_queue->palette_uploads)
        if held[0] == after[0] or held[0] not in pointers.STRUCTS:
            return False
        if after[0] in self.emitter.link_records:
            return True
        following = pointers.RECORD_ARRAYS.get((held[0], pointers.STRUCTS[held[0]]))
        if any(struct == held[0] and kind == after[0] and after[1] == 0
               for (struct, _offset), (_name, kind) in pointers.RECORD_VALUES.items()):
            return True    # (an array of the record's: colours = colour_block->colours)
        return following is not None and following[1] == after[0] and after[1] == 0

    def word_registers(self):
        """The registers the function reads a 24-bit link and the byte on top of it into together (word_record)."""
        if not hasattr(self, "_word_registers"):
            words = {(kind, offset) for kind, members in self.emitter.link_records.items()
                     for _name, offset, what, _detail, _count in members if what == "word"}
            self._word_registers = {
                statement.index for block in self.function.blocks.values() for statement in block.statements
                if isinstance(statement, ir.SetReg) and isinstance(statement.value, ir.Load)
                and (self.fields.get(id(statement.value)) or (None, None))[:2] in words} if words else set()
        return self._word_registers

    def fresh_outputs(self, statement):
        """The registers a call hands back (through pointers, or as the value it returns) that every function
        it may call writes whole on every way back and never reads: what the caller's variable held does
        not go in."""
        if isinstance(statement, ir.TailCall):
            targets = [statement.target]
        elif statement.slot is not None:
            return set()
        else:
            targets = [statement.target & 0xFFFFFF] if statement.target is not None else list(statement.choices)
        found = None
        for target in targets:
            target = self.emitter.resolve(target)[0]
            signature = self.emitter.signatures.get(target)
            summary = self.emitter.flow.summaries.get(target)
            if signature is None or summary is None:
                return set()
            zeroed = self.emitter.flow.zeroed.get(target, set())
            values = list(self.emitter.by_pointer(target))
            returned = self.emitter.returned(target)
            handed = {register for register, found in self.emitter.handbacks.get(target, {}).items() if not found[2]}
            if returned is not None and returned[0] == "r" \
                    and any(name == self.emitter.names.get(target) for name, _kind in memory.ROM_OWN_POINTERS):
                handed.add(returned[1])    # (a pointer of its own, worked out of the number that came in)
                values.append(returned)
            elif returned is not None and returned not in self.emitter.by_value(target):
                values.append(returned)
            fresh = {value[1] for value in values
                     if value[0] == "r" and value not in zeroed
                     # (a register taken as one value and handed back as another, handback lines: the value that
                     # comes back is new whatever the callee read of the one it took)
                     and (value[1] in handed or value not in signature.params
                          and not any(variable[0] == "r" and variable[1] == value[1] for variable in summary.reads))
                     and all(("r", value[1], part) in summary.always for part in (0, 1, 2))}
            found = fresh if found is None else found & fresh
        return found or set()

    def reads_itself(self, target, register):
        """True if a function reads the register for what it does: for what it writes to memory or calls
        (its data flow summary's base, what it reads with nothing live where it ends) or for the other
        values it hands back (their passes), not only for what it hands back in the register itself
        (allocate_object leaves R11 as it found it when no object is free)."""
        summary = self.emitter.flow.summaries.get(self.emitter.resolve(target)[0])
        if summary is None:
            return True
        reads = set(summary.base)
        for key, found in summary.passes.items():
            if key != ("r", register):
                reads |= found
        return any(variable[0] == "r" and variable[1] == register for variable in reads)

    def passes_only(self, statement, register):
        """True if a call hands the register back and every function it may call reads what it held only
        to hand it back as it was: not for what it does (reads_itself), not an input the C starts at 0."""
        if isinstance(statement, ir.TailCall):
            targets = [statement.target]
        elif statement.slot is not None:
            return False
        else:
            targets = [statement.target & 0xFFFFFF] if statement.target is not None else list(statement.choices)
        for target in targets:
            target = self.emitter.resolve(target)[0]
            signature = self.emitter.signatures.get(target)
            if signature is None or (("r", register) in signature.params and self.reads_itself(target, register)) \
                    or ("r", register) in self.emitter.flow.zeroed.get(target, set()):
                return False
        return bool(targets)

    def reads_input(self, statement, register):
        """True if what the caller's register held matters to a call that hands the register back: the
        callee reads it for itself, or some part of it this function reads afterwards may come back as it
        was (a callee that leaves it so on some way back, or one of the functions a computed call may go to
        that does not touch it): the register is live before the call, by the data flow's own rules."""
        flow = self.emitter.flow
        if isinstance(statement, ir.TailCall):
            # what is live after a tail call is what is live where the function ends
            if not hasattr(self, "_ending"):
                self._ending = {id(block.end): block for block in self.function.blocks.values()}
            block = self._ending.get(id(statement))
            live = self.after.get(("end", id(block))) if block is not None else None
            if live is None:
                return True
            _, _, always = flow.combine([statement.target])
            before = (set(live) - always) | flow.target_reads([statement.target], live)
        else:
            live = self.after.get(id(statement))
            if live is None:
                return True
            _, _, always = flow.call_effect(statement)
            before = (set(live) - always) | flow.call_reads(statement, live)
        return any(variable[0] == "r" and variable[1] == register for variable in before)

    def really_reads(self, statement, register):
        """True if 'statement' reads the register for what it does: a call or tail call that takes it as a
        parameter it reads for what it does (reads_itself), the function's end (or a tail call) handing it
        back as the function's result, an effect. A call that only hands the register back, where it may
        leave it as it was, does not."""
        if isinstance(statement, (ir.Return, ir.InterruptReturn)) or not isinstance(statement, (ir.Call, ir.TailCall)):
            return True
        if isinstance(statement, ir.TailCall) and register in self.end_registers(ir.Return()):
            return True
        if isinstance(statement, ir.TailCall):
            targets = [statement.target]
        elif statement.slot is not None:
            return False
        elif statement.target is not None:
            targets = [statement.target & 0xFFFFFF]
        else:
            targets = list(statement.choices)
        for target in targets:
            signature = self.emitter.signatures.get(self.emitter.resolve(target)[0])
            if signature is not None and ("r", register) in signature.params and self.reads_itself(target, register):
                return True
        return False

    def end_registers(self, end):
        """Registers a block end reads: the function's results, and a tail call's arguments and results."""
        own = {value[1] for value in self.results if value[0] == "r"}
        if self.returned is not None and self.returned[0] == "r":
            own.add(self.returned[1])
        if isinstance(end, ir.TailCall):
            arguments, handed = self.call_registers(end)
            return own | arguments | handed
        if isinstance(end, ir.Return):
            return own
        return set()

    def kept_pointer(self, index):
        """The structure a register the whole program shares points at, where the C keeps a pointer in it
        (Emitter.pointer_struct); None for any other register."""
        if index not in self.context or index in self.scratch_context:
            return None
        return self.emitter.pointer_struct(index)

    def own_web(self, node):
        """True when register read 'node' is one of the function's own variables, not a global of the C: a
        register like the rest, or a web of a scratch context register that carries nothing between
        functions (variables.py makes it a local)."""
        if node.index not in self.context:
            return True
        return node.index in self.scratch_context and hasattr(self, "vars") \
            and self.vars.use_name(node) not in (None, self.emitter.context_name(node.index))

    def board_pointer(self, node):
        """(C text, kind) when 'node' reads a pointer the C keeps into an array of the board's areas
        (memory.array_kinds): a variable of its kind, or a record's link of one (memory.RAM_FIELDS); else None."""
        kinds = memory.array_kinds()
        if not kinds:
            return None
        kept = self.kept_node(node)
        if kept is not None:
            return kept if kept[1] in kinds else None
        if isinstance(node, ir.Load) and self.emitter.board_fields:
            found = self.memory(node.address, node.bits, id(node))
            field = self.rom_field(found[0]) if found is not None else None
            if field is not None and field[1] is None and field[3] in kinds \
                    and any(member == field[2] for _struct, member in self.emitter.board_fields):
                return self.rom_host(field[0], None, field[2]), field[3]
        return None

    def board_step(self, node, bits):
        """C for the low 'bits' of a pointer the C keeps into an array of the board's areas (memory.array_kinds)
        shifted right ('node' (p >> 4), or it or'ed with a constant: the sprite chip's jump word, 8000 | entry), where
        the array starts at a multiple of the shift's step and the shifted start's low 'bits' are 0, the shifted
        array within them: the number of the step the value is in, from the array's start
        ((first_sprite - sprites->words) / 8u), or'ed with the constant. None for any other value."""
        if not memory.BOARD_STEP_NUMBERS:
            return None
        constant = None
        if isinstance(node, ir.Op) and node.name == "or" and isinstance(node.args[1], ir.Const):
            node, constant = node.args[0], node.args[1].value
        if not (isinstance(node, ir.Op) and node.name == "shr" and isinstance(node.args[1], ir.Const)) or bits > 16:
            return None
        found = self.board_pointer(node.args[0])
        moved = node.args[0]
        if found is None and isinstance(moved, ir.Op) and moved.name in ("add", "sub") \
                and isinstance(moved.args[1], ir.Const):
            # (the pointer moved by whole values: sprite_entry - 8)
            kept = self.kept_node(moved.args[0])
            if kept is not None and kept[1] in memory.array_kinds():
                text = self.pointer_value(moved, kept[1])
                if not text.startswith(("pointer_to(", "rom_pointer(")):
                    found = text, kept[1]    # (left to right: sprite_entry - 8 - sprites->words)
        if found is None:
            return None
        text, kind = found
        shift = node.args[1].value
        start, member, _kind, count = memory.board_array_block(kind)
        size = memory.element_bytes(kind)
        step = 1 << shift
        mask = (1 << bits) - 1
        if step % size or start % step or (start >> shift) & mask \
                or ((start + size * count - 1) >> shift) - (start >> shift) > mask:
            return None
        if constant is not None and constant & mask & (((start + size * count - 1) >> shift) - (start >> shift)):
            return None    # (the constant's bits are none of the number's)
        array = f"{memory.block_owner(start)}->{member}"
        self.emitter.step7_used.add("BOARD_STEP_NUMBERS")
        number = f"({text} - {array}) / {step // size}u" if step != size else f"({text} - {array})"
        if constant is None:
            return f"(uint{16 if bits > 8 else 8}_t){number}"
        return f"(uint{16 if bits > 8 else 8}_t)({number} | 0x{constant & mask:X}u)"

    def board_pointers(self, left, right):
        """(left's C, right's C) when both nodes read pointers into the same array of the board's areas, which
        the C compares as they are; else None (memory.BOARD_POINTER_COMPARES)."""
        if not memory.BOARD_POINTER_COMPARES:
            return None
        first, second = self.board_pointer(left), self.board_pointer(right)
        if first is None or second is None or first[1] != second[1]:
            return None
        self.emitter.step7_used.add("BOARD_POINTER_COMPARES")
        return first[0], second[0]

    def kept_node(self, node):
        """(C name, structure) when 'node' reads a pointer the C keeps: a register the whole program shares
        (kept_pointer) or one of the function's own variables (pointer_locals); else None."""
        if not isinstance(node, ir.Reg):
            return None
        struct = self.kept_pointer(node.index)
        if struct is not None:
            viewed = self.context_view_read(node) if memory.CONTEXT_VIEW_READS else None
            if viewed is not None:
                return viewed    # (memory.CONTEXT_VIEW_READS: current.settings)
            return self.emitter.context_name(node.index), struct
        if not self.own_web(node):
            return None    # (a global of the C here: its type is the program's)
        name = self.vars.use_name(node) if hasattr(self, "vars") else None
        return (name, self.local_pointers[name]) if name in self.local_pointers else None

    def copied_sources(self, statement):
        """[(name, kind)] of the function's own variables 'statement' copies from as a pointer of that kind, which
        pointer_locals counts as reads through them: none here (the sound program's: z80/rom_moves.py)."""
        return []

    def pointer_locals(self, with_params=False):
        """{name: structure} of the function's own variables that point at the start of one structure of
        the game's state or one of the program ROM's records (not a memory of the board's) wherever the
        code reaches a field through them, and that it neither takes, nor hands back, nor lends a call to
        write: C pointers (struct object *object = NULL; object->state; const struct sound_cue *sound_cue,
        read in place). The rest of what they hold is the address the original holds, which address_of()
        gives where the C needs the number. A variable that points into its structure past the start, or
        along an array of plain values (an "elements" line: uint8_t *race = NULL; race[0]; race++), is one
        where walk_steps says how it moves."""
        if memory.STATE is None:
            return {}
        found, mixed, walked = {}, set(), set()
        results = {}    # (name -> the kinds of the calls that define it: memory.STATE_RESULT_LOCALS, held_records.py)
        interior = set()    # (the ones only a definition past their record's start makes walk: they may stay pointers)
        excluded = {self.vars.entry_name(value[1]) for value in self.params + self.results if value[0] == "r"}
        excluded |= {self.emitter.param_name(self.entry, value) for value in self.params + self.results}
        # (a result only, through its pointer, that the callers keep as a number, R12's: a pointer inside the function
        # to a value of an array of the board's areas may hold it, the address given back where it ends, copy_out)
        out_only = {self.emitter.param_name(self.entry, value) for value in self.results
                    if value[0] == "r" and value not in self.params and value != self.returned} \
            if memory.BOARD_POINTERS and not with_params else set()
        out_only -= {self.vars.entry_name(value[1]) for value in self.params if value[0] == "r"}
        # (a result only, one the function does not take, that a handback line types: a pointer inside the function
        # too, handed back through its pointer as one, no number the callers keep: memory.RESULT_HANDBACKS)
        typed_out = {self.emitter.result_name(self.entry, ("r", index)) for index, found
                     in self.emitter.handbacks.get(self.entry, {}).items()
                     if not found[2] and ("r", index) not in self.params} if memory.RESULT_HANDBACKS else set()
        out_only -= typed_out
        excluded -= out_only | typed_out
        # (the parameters the function's signature makes pointers: Emitter.param_structs; all of them where
        # signature_pointers asks which ones could be)
        typed = self.emitter.param_structs.get(self.entry, {}) if not with_params else \
            {value[1]: None for value in self.params if value[0] == "r"}
        excluded -= {self.vars.entry_name(index) for index in typed}
        # (a result that is one variable in and out and a pointer inside the function, a handback line named as its
        # param line: its kind, whatever this way of writing it says)
        shadows = {index: found[1] for index, found in self.emitter.handbacks.get(self.entry, {}).items() if found[2]}
        excluded -= {self.vars.entry_name(index) for index in shadows}
        writing = self.current
        for block in self.function.blocks.values():
            for statement in block.statements + ([block.end] if block.end is not None else []):
                if isinstance(statement, (ir.Call, ir.TailCall)) and statement.target is not None:
                    # (a variable a call writes through its pointer is the callee's number)
                    target = self.emitter.resolve(statement.target & 0xFFFFFF, getattr(statement, "entry", None))[0]
                    self.current = statement
                    # (but one a handback line types: the pointer the callee hands back, a variable of that kind)
                    excluded |= {self.vars.def_name(statement, value[1]) for value in self.emitter.by_pointer(target)
                                 if value[0] == "r" and self.emitter.handback_struct(target, value[1]) is None}
                accesses = [statement] if isinstance(statement, ir.Store) and id(statement) in self.fields else []
                for expression in ir.statement_expressions(statement):
                    accesses += [node for node in ir.walk(expression)
                                 if isinstance(node, ir.Load) and id(node) in self.fields]
                for access in accesses:
                    field = self.fields[id(access)]
                    if len(field) > 7:
                        # (a field of the records that follow the record the base points at: a read of that record)
                        field = (field[7][0], 0) + tuple(field[2:5])
                    if field[0] not in pointers.STRUCTS:
                        continue
                    base = field[2]
                    if not isinstance(base, ir.Reg) or not self.own_web(base):
                        continue    # (a global of the C here: its type is the program's)
                    name = self.vars.use_name(base)
                    if name is None:
                        continue
                    # (a parameter walked along values is a number, but one along the program's data's values
                    # of a kind memory.ROM_PARAM_KINDS names, or along the values of an array of the board's areas:
                    # memory.array_kinds)
                    # (or along the state's values of a kind memory.STATE_ELEMENT_PARAMS names)
                    board_array = field[0] in memory.array_kinds() or field[0] in memory.STATE_ELEMENT_PARAMS
                    if (field[0] in pointers.BOARD_STRUCTS and not board_array) \
                            or (with_params and field[0] in pointers.ELEMENTS and not board_array
                                and field[0] != memory.CODE_LIST_ELEMENTS
                                and not (field[0] in memory.ROM_PARAM_KINDS and field[0] in pointers.ROM_STRUCTS)):
                        mixed.add(name)
                        continue
                    if field[3] or field[0] in pointers.ELEMENTS:
                        walked.add(name)    # (into the structure past its start, or along its values: it walks it)
                    elif memory.BOARD_RECORD_ARRAYS and field[0] in {block[2] for block in memory.board_record_arrays()}:
                        walked.add(name)    # (or along the records of a board's array: memory.BOARD_RECORD_ARRAYS)
                    found.setdefault(name, set()).add(field[0])
                for name, kind in self.copied_sources(statement):
                    walked.add(name)    # (bytes of the ROM's data a copy reads: a pointer along them)
                    found.setdefault(name, set()).add(kind)
        self.current = writing
        kinds = {name: next(iter(structs)) for name, structs in found.items()
                 if len(structs) == 1 and name not in mixed and name not in excluded and name is not None
                 and not self.half_unnamed(name, next(iter(structs)))}
        if memory.TYPED_POINTERS:
            definitions, other_definitions = {}, set()
            pointed = {}    # name -> where each of its definitions leaves it pointing, by pointers.py's notes
            moves = getattr(self.fields, "moves", {})
            for block in self.function.blocks.values():
                for statement in block.statements + ([block.end] if block.end is not None else []):
                    for index in self.vars.statement_defs(statement):
                        name = self.vars.def_name(statement, index)
                        if name is None:
                            continue
                        local = index not in self.context or (
                            index in self.scratch_context and name != self.emitter.context_name(index))
                        if isinstance(statement, ir.SetReg) and index == statement.index and local:
                            before, after = moves.get(id(statement), ({}, None))
                            definitions.setdefault(name, []).append((statement.value, before))
                            pointed.setdefault(name, []).append(after)
                        elif local and self.handed_struct(statement, index) is not None:
                            # (a call that hands back a pointer a handback line types: a definition of that kind)
                            definitions.setdefault(name, []).append((("handback", self.handed_struct(statement, index)),
                                                                     {}))
                        elif local and self.rom_result(statement, index) is not None:
                            # (a call that returns a pointer into the program ROM: a definition of its kind)
                            result = self.rom_result(statement, index)
                            definitions.setdefault(name, []).append((("handback", result), {}))
                        elif local and memory.STRING_END_POINTERS \
                                and string_ends.end_of(self.fields, statement, index) is not None:
                            pass    # (the end a move of bytes leaves: walk_steps says where it points)
                        elif local and held_records.result_kind(self, statement, index) is not None:
                            # (a call that returns a pointer of a kind memory.STATE_RESULT_LOCALS names)
                            results.setdefault(name, set()).add(held_records.result_kind(self, statement, index))
                        elif not self.rom_result_gone(statement, index):
                            other_definitions.add(name)
            kinds.update(held_records.result_locals(self, results, kinds, mixed | excluded | other_definitions,
                                                    definitions))
            passed_kinds = memory.array_kinds() | (memory.STATE_ELEMENT_PARAMS if memory.STATE_PASSED_ELEMENTS
                                                   else frozenset()) | memory.STATE_PASSED_RECORDS
            for name, places in pointed.items():
                # (one every definition of which leaves it pointing at a value of an array of the board's areas,
                # pointers.py's notes, whatever reads it: a pointer to those values, which walks them; or at a value of
                # the state's of a kind STATE_ELEMENT_PARAMS names, only handed to calls: memory.STATE_PASSED_ELEMENTS)
                handed = [value[1] for value, _ in definitions.get(name, ())
                          if isinstance(value, tuple) and value[0] == "handback"]
                if name in kinds or name in mixed or name in excluded or name in other_definitions \
                        or not passed_kinds or len(places) + len(handed) != len(definitions.get(name, ())):
                    continue
                # (a constant address of one of those values: pointers.py notes no place there)
                values = [value for value, _ in definitions[name] if not isinstance(value, tuple)]
                places = [place if place is not None or not isinstance(value, ir.Const)
                          or memory.array_value(value.value & 0xFFFFFF) is None
                          else (memory.array_value(value.value & 0xFFFFFF)[2], 0)
                          for value, place in zip(values, places)]
                # (a step of its own by a constant number of bytes, row_cell += 0x80: where the rest leave it, moved)
                steps = [place is None and isinstance(value, ir.Op) and value.name in ("add", "sub")
                         and isinstance(value.args[0], ir.Reg) and isinstance(value.args[1], ir.Const)
                         and self.own_web(value.args[0]) and self.vars.use_name(value.args[0]) == name
                         for value, place in zip(values, places)]
                held = {place[0] for place in places if place is not None} | set(handed)
                # (memory.ROM_PASSED_RECORDS: a link to a record of the program's read
                # through a pointer that walks a table of links, or no record: 0)
                linked = {kind for kind in held if memory.ROM_PASSED_RECORDS and kind in pointers.ROM_STRUCTS
                          and kind not in pointers.ELEMENTS and any(isinstance(value, ir.Load) for value in values)
                          and all(isinstance(value, ir.Load) and (self.fields.get(id(value)) or (None,))[0]
                                  in self.emitter.link_elements
                                  or isinstance(value, ir.Const) and value.value == 0 for value in values)}
                if any(place is None and not step for place, step in zip(places, steps)) or len(held) != 1 \
                        or not held <= passed_kinds | linked or all(steps):
                    continue
                kind = held.pop()
                if linked:
                    self.emitter.passed_records_used.add((self.entry, name))
                elif kind not in memory.array_kinds():
                    self.emitter.passed_elements_used.add((self.entry, name, kind))
                if self.half_unnamed(name, kind):
                    continue
                size = memory.element_bytes(kind) if kind in pointers.ELEMENTS else pointers.STRUCTS[kind]
                if all(value.args[1].value % size == 0 if step else place[1] % size == 0
                       for value, place, step in zip(values, places, steps)):
                    kinds[name] = kind
            if with_params and memory.array_kinds():
                # (a parameter pointers.py notes as pointing at a value of such an array where the function starts, a
                # param line's kind, every definition of which leaves it pointing at one too: a pointer to them)
                entry = self.function.blocks[self.function.entry]
                first = (entry.statements + ([entry.end] if entry.end is not None else []))[:1]
                entering = moves.get(id(first[0]), ({}, None))[0] if first else {}
                for value in self.params:
                    name = self.vars.entry_name(value[1]) if value[0] == "r" else None
                    place = entering.get(value[1]) if name is not None else None
                    if place is None or place[0] not in memory.array_kinds() or self.half_unnamed(name, place[0]) \
                            or place[1] % memory.element_bytes(place[0]) or name != self.emitter.param_name(
                                self.entry, value) or name in kinds or name in mixed or name in excluded \
                            or name in other_definitions:
                        continue
                    places = pointed.get(name, [])
                    handed = [value[1] for value, _ in definitions.get(name, ())
                              if isinstance(value, tuple) and value[0] == "handback"]
                    if len(places) + len(handed) == len(definitions.get(name, ())) \
                            and all(each is not None and each[0] == place[0] for each in places) \
                            and all(each == place[0] for each in handed):
                        kinds[name] = place[0]
            for name, places in pointed.items():
                # (a definition that leaves it pointing past its record's start, at a field: it walks the record)
                if name in kinds and name not in walked and memory.STATE_INTERIOR_SETS \
                        and kinds[name] not in pointers.ROM_STRUCTS and kinds[name] not in pointers.BOARD_STRUCTS \
                        and any(place is not None and place[0] == kinds[name] and place[1]
                                for place in map(self.state_place, places)):
                    walked.add(name)
                    interior.add(name)
            if memory.STATE_ENTRY_OFFSETS and memory.STATE_WALK_RECORDS and not with_params:
                handed = self.entry_offset_arguments()
                for name, places in pointed.items():
                    # (one a call hands to a parameter that comes in past a record's start, which every definition
                    # leaves inside a record of that structure: a pointer to it, walking its record)
                    if name in kinds or name in walked or name in mixed or name in excluded \
                            or name in other_definitions or name not in handed:
                        continue
                    places = [self.state_place(place) for place in places]
                    if all(place is not None and place[0] == handed[name] for place in places):
                        kinds[name] = handed[name]
                        walked.add(name)
                        interior.add(name)
            if memory.ROM_STRUCT_KIN:
                # (a pointer to a structure of the state's a call hands as a record of the program ROM's it is kin
                # of: memory.ROM_STRUCT_KIN; before the definitions' closure, which types what is made from it)
                for name, kind in self.struct_kin_locals(definitions, pointed).items():
                    if name not in kinds and name not in excluded and name not in mixed and name not in walked \
                            and name not in other_definitions and not found.get(name, {kind}) - {kind}:
                        kinds[name] = kind
                        self.emitter.struct_kin_used.add(kind)
            while True:
                added = False
                known = dict(kinds)
                for name, values in definitions.items():
                    if name in excluded or name in mixed or name in walked or name in other_definitions:
                        continue
                    # (a definition that is the variable itself again, "ld l,0" on its page's start: says nothing)
                    produced = [self.typed_definition_kind(value, before, known) for value, before in values
                                if not (memory.STATE_PAGED_WALKS and isinstance(value, ir.Reg)
                                        and self.vars.use_name(value) == name)]
                    if not produced or any(kind is None for kind in produced) or len(set(produced)) != 1:
                        continue
                    struct = produced[0]
                    if found.get(name, {struct}) - {struct} or kinds.get(name, struct) != struct:
                        continue
                    if name not in kinds:
                        kinds[name] = struct
                        added = True
                if not added:
                    break
            if self.emitter.rom_fields or self.emitter.record_fields or self.emitter.link_tables \
                    or self.emitter.link_records or self.emitter.mixed_links:
                # (the ROM fields' closure: a variable a ROM field's pointer is read into or stored from, or an
                # element of a table of links or a native record's link member is read into, every definition of
                # which is a link of one kind of the program's data, is a pointer of that kind)
                linked = self.rom_field_variables()
                rom_closure = self.__dict__.setdefault("rom_closure_locals", set())
                while True:
                    added = False
                    for name, values in definitions.items():
                        if name in kinds or name not in linked or name in excluded or name in mixed \
                                or name in other_definitions:
                            continue    # (one that walks its record is one where walk_steps says how, below)
                        produced = {self.rom_link_kind(value, before, linked[name], kinds) for value, before in values}
                        if len(produced) == 1 and None not in produced:
                            kinds[name] = produced.pop()
                            added = True
                            continue
                        # (the state's values, given to a parameter that takes them as the program ROM's: ROM_KIN)
                        others = set(pointed.get(name, ()))
                        kin = {other for kind in linked[name] for other in memory.ROM_KIN.get(kind, ())}
                        if produced == {None} and len(others) == 1 and None not in others \
                                and len(pointed[name]) == len(values):
                            kind = others.pop()
                            if kind[0] in kin and kind[1] == 0:
                                kinds[name] = kind[0]
                                added = True
                    if not added:
                        break
                rom_closure |= {name for name in linked if kinds.get(name) in pointers.ROM_STRUCTS}
        for name in out_only:
            if kinds.get(name) not in memory.array_kinds():
                kinds.pop(name, None)    # (any other result through its pointer: the number it is)
        for index, struct in shadows.items():
            name = self.vars.entry_name(index)
            if name is not None and name not in mixed:
                kinds[name] = struct
        if memory.STATE_PAGE_STEPS:
            # (one that moves by pages worked out from a paged record, and reads nothing through it: a pointer that
            # walks those records, select_channel_player's player)
            for name, struct in self.page_steppers().items():
                if name not in kinds and name not in mixed and name not in excluded:
                    kinds[name] = struct
                    walked.add(name)
        walks = {}
        walk_parameters = ({self.vars.entry_name(value[1]) for value in self.params if value[0] == "r"}
                           if with_params else
                           {self.vars.entry_name(index) for index in self.emitter.param_structs.get(self.entry, {})})
        for name in walked & set(kinds):
            if with_params:
                steps = self.walk_steps(name, kinds[name], True) \
                    if memory.TYPED_POINTERS and name in walk_parameters else None
            else:
                steps = self.walk_steps(name, kinds[name], memory.TYPED_POINTERS and name in walk_parameters)
            if steps is None:
                if name not in interior:
                    del kinds[name]
            else:
                walks[name] = steps
        if with_params:
            self.signature_walks = set(walks)
        if not with_params:
            self.walks = walks
            # (a parameter the signature makes a pointer is one, whatever this way of writing it says)
            for index, struct in self.emitter.param_structs.get(self.entry, {}).items():
                name = self.vars.entry_name(index)
                if name is not None:
                    kinds[name] = struct
        return kinds

    def rom_result(self, statement, index):
        """The kind, one memory.ROM_PARAM_KINDS names or an array's of the board's areas (memory.array_kinds), of the
        pointer the call 'statement' returns in register 'index' and the C gives to its variable; None for any other."""
        if not isinstance(statement, ir.Call) or statement.target is None or self.rom_result_gone(statement, index):
            return None
        target = self.emitter.resolve(statement.target & 0xFFFFFF, getattr(statement, "entry", None))[0]
        kind = self.emitter.result_structs.get(target)
        typed = kind in memory.ROM_PARAM_KINDS or kind in memory.array_kinds()
        return kind if typed and self.emitter.returned(target) == ("r", index) else None

    def rom_result_gone(self, statement, index):
        """True when 'statement' is a call that hands back in register 'index' a pointer into the program ROM (of a kind
        memory.ROM_PARAM_KINDS names, or where the next record starts, ROM_NEXT_RECORDS) that no variable of the C
        holds: nothing reads it (call_text drops it), or a tail call's is what the function returns (ending)."""
        if not isinstance(statement, (ir.Call, ir.TailCall)) or statement.target is None:
            return False
        target = self.emitter.resolve(statement.target & 0xFFFFFF, getattr(statement, "entry", None))[0]
        if self.emitter.returned(target) != ("r", index) \
                or self.emitter.result_structs.get(target) not in {NEXT_RECORD} | memory.ROM_PARAM_KINDS:
            return False
        if isinstance(statement, ir.TailCall):
            return index not in self.end_registers(ir.Return()) \
                or not self.results and self.returned == ("r", index)
        live = self.after.get(id(statement))
        return live is not None and not any(variable[0] == "r" and variable[1] == index for variable in live)

    def rom_field_kind(self, field):
        """The structure a ROM field (memory.ROM_FIELDS) points at for pointers.py's note of an access, or None
        for an access to no ROM field."""
        if field is None or field[0] not in pointers.STRUCTS:
            return None
        if field[0] == pointers.OBJECT:
            family = self.field_family(field)
            found = next((f for f in self.emitter.rom_fields if (f[0], f[2]) == (family, field[1])), None)
            target = pointers.SCOPED_TARGETS.get((pointers.OBJECT, family, field[1])) if found is not None else None
        else:
            found = next((f for f in self.emitter.record_fields if (f[0], f[2]) == (field[0], field[1])), None)
            target = pointers.TARGETS.get((field[0], field[1])) if found is not None else None
        return pointers.link_kind(target[0])[0] if target is not None else None

    def state_link_field(self, field):
        """True if pointers.py's note of an access 'field' is one of a ROM field's machinery that holds a link into the
        state (memory.RAM_FIELDS)."""
        if field is None or field[0] not in pointers.STRUCTS:
            return False
        if field[0] == "object":
            family = self.field_family(field)
            found = next((f for f in self.emitter.rom_fields if (f[0], f[2]) == (family, field[1])), None)
            return found is not None and self.emitter.state_link(found[0], found[1])
        found = next((f for f in self.emitter.record_fields if (f[0], f[2]) == (field[0], field[1])), None)
        return found is not None and self.emitter.state_link(None, found[1])

    def rom_field_variables(self):
        """{name: the structures of the ROM fields}: the variables a ROM field's value is read into (name =
        record->field) or a ROM field is given from (record->field = name, name plus a constant)."""
        found = {}
        writing = self.current
        for block in self.function.blocks.values():
            for statement in block.statements:
                self.current = statement
                if isinstance(statement, ir.SetReg) and memory.ROM_OWN_POINTERS:
                    # (a pointer memory.ROM_OWN_POINTERS makes a variable of its own)
                    after = getattr(self.fields, "moves", {}).get(id(statement), ({}, None))[1]
                    if after is not None and (self.function.name, after[0]) in memory.ROM_OWN_POINTERS:
                        found.setdefault(self.vars.def_name(statement, statement.index), set()).add(after[0])
                if isinstance(statement, ir.SetReg) and (self.emitter.link_tables or self.emitter.link_records):
                    # (a variable a table of links' element, or a native record's link member, is read into:
                    # text = test_mode_menu_headings[heading], palette_list = palette_cycle_record->palette_list;
                    # or the records after the record it leads to: piece = frames[frame]->pieces)
                    link = self.link_value_kind(statement.value)
                    if link is not None:
                        found.setdefault(self.vars.def_name(statement, statement.index), set()).add(link)
                        continue
                    if isinstance(statement.value, ir.Stack):
                        # (a variable a stack slot that holds a link is read back into: palette_fades = saved_fades)
                        link = self.slot_kind(statement.value.offset)
                        if link is not None:
                            found.setdefault(self.vars.def_name(statement, statement.index), set()).add(link)
                            continue
                    # (a variable given the records that follow a native record: road_fades = road_palettes->fades)
                    moves = getattr(self.fields, "moves", None)
                    link = self.records_after_value(statement.value, moves.get(id(statement), ({},))[0] if moves else {})
                    if link is not None:
                        found.setdefault(self.vars.def_name(statement, statement.index), set()).add(link)
                        continue
                if isinstance(statement, ir.SetReg) and isinstance(statement.value, ir.Load):
                    kind = self.rom_field_kind(self.fields.get(id(statement.value)))
                    linked = self.mixed_board_access(statement.value)
                    if linked is not None:
                        found.setdefault(self.vars.def_name(statement, statement.index), set()).add(linked[1])
                        continue
                    if kind is not None and self.emitter.rom_mixed:
                        # (a field that holds a number at times: a variable it is read into is a number,
                        # unless symbols.txt says it points)
                        place = self.memory(statement.value.address, statement.value.bits, id(statement.value))
                        if place is not None and self.mixed_number(place[0]) is not None:
                            kind = None
                    if kind is not None:
                        found.setdefault(self.vars.def_name(statement, statement.index), set()).add(kind)
                elif isinstance(statement, ir.Store):
                    kind = self.rom_field_kind(self.fields.get(id(statement)))
                    linked = self.mixed_board_access(statement)
                    if linked is not None:
                        kind = linked[1]
                    elif kind is not None and self.emitter.rom_mixed:
                        place = self.memory(statement.address, statement.bits, id(statement))
                        if place is not None and self.mixed_number(place[0]) is not None:
                            kind = None    # (what a field that holds a number at times is given may be one)
                    value = statement.value
                    while isinstance(value, ir.Op) and (value.name in ("zext", "fits", "trunc") or value.name in (
                            "add", "sub") and isinstance(value.args[1], ir.Const)):
                        value = value.args[0]
                    if kind is not None and isinstance(value, ir.Reg):
                        found.setdefault(self.vars.use_name(value), set()).add(kind)
            for statement in block.statements + ([block.end] if block.end is not None else []):
                if isinstance(statement, (ir.Call, ir.TailCall)) and self.emitter.handbacks:
                    # (a variable a callee hands a pointer back into, a handback line's: of its kind)
                    self.current = statement
                    for index in self.vars.statement_defs(statement):
                        struct = self.handed_struct(statement, index)
                        if struct is not None:
                            found.setdefault(self.vars.def_name(statement, index), set()).add(struct)
                # (a variable given to a callee's parameter that points at the program's data of a kind
                # memory.ROM_PARAM_KINDS names: the ROM parameters' closure)
                if not (memory.ROM_PARAM_KINDS or memory.STATE_ELEMENT_PARAMS) \
                        or not isinstance(statement, (ir.Call, ir.TailCall)) \
                        or statement.target is None:
                    continue
                target = self.emitter.resolve(statement.target & 0xFFFFFF, getattr(statement, "entry", None))[0]
                self.current = statement
                for index, kind in self.emitter.param_structs.get(target, {}).items():
                    if (kind not in memory.ROM_PARAM_KINDS or kind not in pointers.ROM_STRUCTS) \
                            and kind not in memory.array_kinds() and kind not in memory.STATE_ELEMENT_PARAMS \
                            or index in self.context:
                        continue
                    name = self.vars.implicit_name(statement, index)
                    if name is not None:
                        found.setdefault(name, set()).add(kind)
        self.current = writing
        found.pop(None, None)
        return found

    def rom_link_kind(self, value, state, wanted, kinds=None):
        """The structure of the program ROM's (a record or an "elements" kind) a definition gives its variable a
        link to: a ROM field read, a link read out of the program's data that symbols.txt types, the address
        of a table of the program's data of one of the structures 'wanted' (the ROM fields' the variable goes
        to), or a copy of a variable 'kinds' makes a pointer of the program's data (next_step = script_word);
        else None. The values of an array of the board's areas (memory.array_kinds) are kept as the program ROM's
        are."""
        typed = pointers.ROM_STRUCTS | memory.array_kinds()
        if isinstance(value, tuple) and value[0] == "handback":
            return value[1] if value[1] in typed else None    # (a call's typed hand-back)
        if isinstance(value, ir.Stack):
            kind = self.slot_kind(value.offset)    # (a stack slot every store of which is a link of one kind)
            return kind if kind in typed else None
        if isinstance(value, ir.Temp) and memory.ROM_TEMPS and self.temp_kind(value) is not None:
            return self.temp_kind(value)
        kind = self.records_after_value(value, state)    # (the records after a native record: its member's)
        if kind is not None:
            return kind
        after = pointers.values_after(value, state)    # (an array of a record's the code moves on to)
        if after is not None:
            return after[0] if after[0] in wanted else None
        element = self.table_record_kind(value, wanted)
        if element is not None:
            return element
        if isinstance(value, ir.Reg) and kinds is not None and self.own_web(value):
            kind = kinds.get(self.vars.use_name(value))
            return kind if kind in typed else None
        if isinstance(value, ir.Const):
            return next((kind for kind in sorted(wanted)
                         if self.named_place(value.value & 0xFFFFFF, kind) is not None), None)
        if isinstance(value, ir.Op) and value.name == "or" and value.bits == 32:
            # (a link into an array of the board's areas put to its page, array_link: of the array's kind)
            for kind in sorted(set(wanted) & memory.array_kinds()):
                for high, low in (value.args, value.args[::-1]):
                    if isinstance(high, ir.Op) and high.name == "and" and high.args[1] == ir.Const(0xFFFF0000, 32) \
                            and isinstance(high.args[0], ir.Reg) and kinds is not None \
                            and self.own_web(high.args[0]) and kinds.get(self.vars.use_name(high.args[0])) == kind:
                        return kind
                    if isinstance(high, ir.Const) and not isinstance(low, ir.Const) and any(
                            high.value == start & 0xFFFF0000 for start, _m, each, _c in memory.board_arrays()
                            if each == kind):
                        return kind
        linked = self.link_value_kind(value) if (self.emitter.link_tables or self.emitter.link_records) else None
        if linked is not None:
            return linked if linked in typed else None
        if not isinstance(value, ir.Load) or value.bits != pointers.POINTER_BITS:
            return None
        linked = self.mixed_board_access(value)
        if linked is not None:
            return linked[1] if linked[1] in typed else None
        kind = self.rom_field_kind(self.fields.get(id(value)))
        if kind is not None and self.emitter.ram_fields and self.state_link_field(self.fields.get(id(value))):
            return kind    # (a link into the state, memory.RAM_FIELDS: a pointer of its kind too)
        if kind is None:
            target = pointers.target_of(value.address, state, value.bits)
            kind = pointers.link_kind(target)[0] if target is not None else None
        return kind if kind in typed else None

    def plain_element(self, value, kind):
        """C for a pointer to values of the elements kind 'kind' of memory.ROM_OWN_POINTERS' in this function where
        'value' is an element, by its number, of a plain table of the program ROM's of such values
        (&kanji_font[character * 8u]); None for any other value."""
        parts = memory.based(value) if (self.function.name, kind) in memory.ROM_OWN_POINTERS \
            and kind in pointers.ELEMENTS else None
        item = self.emitter.memory.tables.get(memory.own_copy(parts[0])) if parts is not None else None
        bits, signed = self.emitter.layouts.TYPES[pointers.ELEMENTS[kind]] if item is not None else (0, False)
        if item is None or not item.indexed or item.bits != bits or item.signed != signed:
            return None
        index = memory.element_index(parts[1], bits)
        return f"&{item.name}[{self.record_number(index)}]" if index is not None else None

    def table_record_kind(self, value, wanted):
        """The structure of the 'wanted' ones that memory.ROM_PARAM_KINDS names where 'value' is a record of a table of
        them by its number (record_element prints it: &title_background_setups[screen->index]); else None."""
        terms, constant = [], 0

        def gather(node):
            nonlocal constant
            if isinstance(node, ir.Const):
                constant += node.value
            elif isinstance(node, ir.Op) and node.name == "add" and node.bits == pointers.POINTER_BITS:
                gather(node.args[0])
                gather(node.args[1])
            else:
                terms.append(node)
        gather(value)
        plain = next((kind for kind in sorted(wanted) if self.plain_element(value, kind) is not None), None)
        if plain is not None:
            return plain
        table = pointers.RECORD_TABLES.get(constant & 0xFFFFFFFF) if terms and pointers.RECORD_POINTERS else None
        if table is None or table[1] not in wanted or table[1] not in memory.ROM_PARAM_KINDS \
                and (self.function.name, table[1]) not in memory.ROM_OWN_POINTERS:
            return None
        size = pointers.STRUCTS[table[1]]
        if (self.function.name, table[1]) not in pointers.BYTE_COUNTS \
                and any(pointers.scaled_count(term, size) is None
                        and not (pointers.RECORD_OFFSETS and pointers.outer_scaled_count(term, size) is not None)
                        for term in terms):
            return None
        return table[1]

    def typed_definition_kind(self, value, state, known):
        """The state structure kind a local definition proves it carries, or None."""
        def state_structure(struct):
            return struct in pointers.STRUCTS and struct not in pointers.ROM_STRUCTS \
                and struct not in pointers.BOARD_STRUCTS

        if isinstance(value, ir.Reg):
            kept = self.kept_pointer(value.index)
            if state_structure(kept):
                return kept
            name = self.vars.use_name(value)
            if state_structure(known.get(name)):
                return known[name]
            parameter = self.emitter.param_structs.get(self.entry, {}).get(value.index)
            if state_structure(parameter):
                return parameter
        if memory.STATE_PAGED_WALKS:
            # (the start of the paged record a pointer of that kind is in, "ld l,0": that kind)
            found = pointers.page_record(value)
            if found is not None and not found[1] and isinstance(value, ir.Op) \
                    and (value.name == "and" or any(isinstance(part, ir.Const) and part.value == 0
                                                    for part in value.args)):
                kind = self.typed_definition_kind(found[0], state, known)
                held = (state or {}).get(found[0].index)
                inside = held[1] if held is not None and held[0] == kind else None if found[2] else 0
                if kind is not None and pointers.paged((kind, 0)) and inside is not None \
                        and inside % 0x100 + found[2] < 0x100:
                    self.emitter.paged_walks_used.add((self.entry, None))
                    return kind
        if memory.STATE_RING_OFFSETS and self.ring_definition(value) is not None:
            return self.ring_definition(value)    # (the ring's start plus a byte offset of a record of it; its handback)
        if memory.STATE_RING_SHIFTS and self.ring_shifts().get(id(ring_stripped(value))) is not None:
            return self.ring_shifts()[id(ring_stripped(value))][4]    # (a ring's record moved: STATE_RING_SHIFTS)
        if memory.ROM_TEMPS and isinstance(value, ir.Temp) and state_structure(self.temp_kind(value)):
            return self.temp_kind(value)    # (a temporary that is a pointer of a kind: ex de,hl's)
        if pointers.SLOTS and isinstance(value, ir.Temp):
            # (a temporary that holds what a stack slot keeps: the pair a POP fills, split)
            sets = [statement for block in self.function.blocks.values() for statement in block.statements
                    if isinstance(statement, ir.SetTemp) and statement.temp.name == value.name]
            if len(sets) == 1 and isinstance(sets[0].value, ir.Stack):
                value = sets[0].value
        if pointers.SLOTS and isinstance(value, ir.Stack) and value.offset != 0:
            # (a stack slot that keeps a pointer to the start of a record: memory.STATE_SLOTS)
            kind = self.slot_kind(value.offset)
            return kind if state_structure(kind) and not self.slot_record(value.offset)[1] else None
        if isinstance(value, ir.Load):
            if value.bits != pointers.POINTER_BITS:
                return None
            target = pointers.target_of(value.address, state, value.bits)
            return target if state_structure(target) else None
        if not isinstance(value, ir.Const):
            return None
        if memory.CODE_LIST_ELEMENTS is not None and value.value in self.emitter.code_lists:
            return memory.CODE_LIST_ELEMENTS
        address = value.value & 0xFFFFFF
        if address != value.value:
            return None
        for start, member, struct, count in memory.all_blocks():
            size = pointers.STRUCTS.get(struct, 0) if struct is not None else 0
            if not size or count is None or not start <= address < start + size * count:
                continue
            offset = (address - start) % size
            if offset == 0:
                return struct
            path, inner, inner_offset = self.emitter.layouts.member_target(struct, offset)
            if path and inner_offset == 0 and state_structure(inner):
                return inner
        return None

    def state_place(self, place):
        """(structure, offset) for 'place', where pointers.py notes an address of the state ('global', address)
        that lies in a record of memory.STATE_BLOCKS (the innermost structure there holding it); 'place'
        itself otherwise, and without STATE_INTERIOR_SETS."""
        if not memory.STATE_INTERIOR_SETS or place is None or place[0] != "global":
            return place
        return pointers.state_place(self.emitter.layouts, memory.STATE_BLOCKS, place[1]) or place

    def walk_steps(self, name, struct, typed_parameter=False):
        """How the C keeps 'name', a variable of the function's own that points into a 'struct' past its
        start (a pointer that walks its record: it reads a field and moves on to the next), as a pointer to
        the record it is in: {id(statement): ("step", records moved) for a step it takes, ("set", how far
        into its record the value it gets points) for any other value it gets}. The fields through it are
        that record's (place->width, not SPRITE_PLACE(place - 0x2u)->width); a step within the record goes,
        one onto another record moves the pointer by records; anything else that reads it reads the address
        of its record, or of the field it points at past the start (walk_place). None when that is not so
        everywhere: where pointers.py does not know how far into its record it points, where it moves by
        other than whole records from one record to another, where it points past the start of its record
        at no field, an instruction reads it there, or a call that takes a pointer, or where a call sets
        it."""
        moves = getattr(self.fields, "moves", None)
        if not moves:
            return None
        size = pointers.STRUCTS[struct]
        if getattr(self, "_implicit_reads", None) is None:
            self._implicit_reads = {}
            for statement_id, index in self.vars.implicit:
                self._implicit_reads.setdefault(statement_id, []).append(index)
        steps = {}
        has_moved = False
        interior = False
        writing = self.current
        try:
            for block in self.function.blocks.values():
                for statement in block.statements + ([block.end] if block.end is not None else []):
                    self.current = statement
                    before, after = moves.get(id(statement), ({}, None))
                    if memory.STATE_INTERIOR_SETS:
                        before = {index: self.state_place(place) for index, place in before.items()}
                        after = self.state_place(after)
                    # the fields the statement reaches through the variable: as far into its record as the
                    # variable points there
                    bases = 0
                    accesses = [statement] if isinstance(statement, ir.Store) else []
                    for expression in ir.statement_expressions(statement):
                        accesses += [node for node in ir.walk(expression) if isinstance(node, ir.Load)]
                    for access in accesses:
                        hit = self.fields.get(id(access))
                        if hit is not None and len(hit) > 7:
                            hit = (hit[7][0], 0) + tuple(hit[2:5])    # (a read of the records after the record: its)
                        if hit is None or hit[0] not in pointers.STRUCTS or not isinstance(hit[2], ir.Reg) \
                                or self.vars.use_name(hit[2]) != name:
                            continue
                        kind = before.get(hit[2].index)
                        if hit[0] != struct or kind is None or kind[0] != struct or kind[1] != hit[3]:
                            return None
                        if typed_parameter and not has_moved and hit[3] != 0 \
                                and not self.entry_offset_here(name, struct, hit[3]):
                            return None
                        bases += 1
                    defined = isinstance(statement, ir.SetReg) and self.vars.def_name(statement, statement.index) == name
                    step, distance = None, 0
                    stepped = pointers.page_step(statement.value) if defined and memory.STATE_PAGE_STEPS else None
                    if stepped is not None and isinstance(stepped[0], ir.Reg) and self.vars.use_name(stepped[0]) == name:
                        # (on by a number of pages worked out, from where it points: as many records)
                        kind = before.get(stepped[0].index)
                        if kind is None or kind[0] != struct or after is None or after[0] != struct:
                            return None
                        steps[id(statement)] = ("pages", stepped[1])
                        has_moved = has_moved or typed_parameter
                        self.emitter.page_steps_used.add((self.entry, name))
                        continue
                    if defined:
                        inner, distance = constant_parts(statement.value)
                        if memory.STATE_HOST_LINK_OFFSETS and pointers.POINTER_BITS < 32:
                            # (addresses that wrap at 16 bits: + 0xFFFCu is 4 back, drum_timeout_tick's cursor -= 4)
                            half = 1 << (pointers.POINTER_BITS - 1)
                            distance = (distance + half) % (2 * half) - half
                        held =getattr(self.fields, "held", {}).get(id(statement), {}) if memory.STATE_WALK_HELD else {}
                        if isinstance(inner, ir.Op) and inner.name in ("add", "sub") \
                                and isinstance(inner.args[1], ir.Reg) and inner.args[1].index in held:
                            # (on by a register that holds a constant: the Z80's add hl,de)
                            amount = held[inner.args[1].index] & 0xFFFF
                            amount = amount - 0x10000 if amount & 0x8000 else amount
                            distance += amount if inner.name == "add" else -amount
                            inner = inner.args[0]
                            self.emitter.walk_held_used.add((self.entry, name))
                        if isinstance(inner, ir.Reg) and self.vars.use_name(inner) == name:
                            step = inner    # (its own step: from where it points, on by constants)
                    # any other read of it: where it points at the start of its record (address_of(name)). The
                    # reads are counted, not told apart by node: the IR shares a node between a field's base
                    # and a value (turntable_scenery_show's group + 2u + group->item_list_offset)
                    reads = [node for expression in ir.statement_expressions(statement) for node in ir.walk(expression)
                             if isinstance(node, ir.Reg) and self.vars.use_name(node) == name]
                    if typed_parameter and interior and len(reads) > bases + (step is not None):
                        return None
                    if len(reads) > bases + (step is not None):
                        kind = before.get(reads[0].index)
                        if kind is not None and memory.STATE_WALK_RECORDS:
                            kind = (kind[0], kind[1] % size)    # (from the start of the record it is in)
                        if kind is None or kind[0] != struct or (kind[1] and self.walk_member(struct, kind[1]) is None):
                            return None
                    for index in self._implicit_reads.get(id(statement), ()):
                        if self.vars.implicit_name(statement, index) == name:
                            if typed_parameter and interior:
                                return None
                            kind = before.get(index)
                            if kind is None or kind[0] != struct:
                                return None    # (a call, or the end of the function, that reads it)
                            here = kind[1] % size if memory.STATE_WALK_RECORDS else kind[1]
                            if here and not self.walk_read_here(statement, index, struct, here):
                                return None
                            if not here and self.entry_offset_of(statement, index):
                                return None    # (the start of a record, where the callee takes a place inside one)
                    if not defined:
                        sets = [index for index in self.vars.statement_defs(statement)
                                if self.vars.def_name(statement, index) == name]
                        # (a call that hands a value of an array of the board's areas back into it, a handback
                        # line's, or returns one: the callee's pointer)
                        # (memory.STATE_ARRAY_COUNTS: or a value of the state's, of a kind STATE_ELEMENT_PARAMS names)
                        counted = memory.STATE_ARRAY_COUNTS and struct in memory.STATE_ELEMENT_PARAMS
                        handed = (struct in memory.array_kinds() or memory.STATE_WALK_HANDED or counted) and sets \
                            and all(self.handed_struct(statement, index) == struct
                                    or self.rom_result(statement, index) == struct for index in sets)
                        if handed and struct not in memory.array_kinds() and not counted:
                            self.emitter.walk_handed_used.add((self.entry, name))
                        ended = memory.STRING_END_POINTERS and sets and all(
                            string_ends.end_of(self.fields, statement, index) == struct for index in sets)
                        if sets and not handed and not ended and not self.walk_handed_back(statement, name, struct):
                            return None    # (a call or an instruction that sets it)
                        continue
                    if after is None and struct in memory.array_kinds():
                        # (a value of an array of the board's areas pointers.py notes no place for: a constant one,
                        # or its own pointer put to a constant low half of its page, LINKED)
                        value = statement.value
                        if isinstance(value, ir.Const):
                            found = memory.array_value(value.value & 0xFFFFFF)
                            after = (struct, 0) if found is not None and found[2] == struct else None
                        elif isinstance(value, ir.Op) and value.name == "or" and any(
                                isinstance(part, ir.Op) and part.name == "and"
                                and part.args[1] == ir.Const(0xFFFF0000, 32) and isinstance(part.args[0], ir.Reg)
                                and self.vars.use_name(part.args[0]) == name for part in value.args):
                            after = (struct, 0)
                    if after is None or after[0] != struct:
                        return None
                    if step is None:
                        steps[id(statement)] = ("set", after[1] % size if memory.STATE_WALK_RECORDS else after[1])
                        # (a typed parameter set within its paged record has moved: its fields past the start)
                        if typed_parameter and memory.STATE_PAGED_WALKS and not has_moved:
                            has_moved = True
                            if not state_arrays.is_value_kind(struct):    # (no paged record: an array of values)
                                self.emitter.paged_walks_used.add((self.entry, name))
                        continue
                    kind = before.get(step.index)
                    if kind is None or kind[0] != struct:
                        return None
                    if typed_parameter and not has_moved and kind[1] != 0 \
                            and not self.entry_offset_here(name, struct, kind[1]):
                        return None
                    moved = kind[1] + distance - after[1]
                    if memory.STATE_WALK_RECORDS:
                        moved = kind[1] % size + distance - after[1] % size    # (the records the C pointer moves)
                    if moved % size and (not typed_parameter or not memory.TYPED_POINTERS
                                         or self.walk_member(struct, moved % size) is None):
                        return None
                    if typed_parameter:
                        has_moved = True
                        if moved % size:
                            interior = True
                    steps[id(statement)] = ("step", moved // size)
        finally:
            self.current = writing
        return steps

    def page_steppers(self):
        """{name: structure} of the variables a statement moves by a number of pages worked out from where they point
        into a paged record (pointers.page_step), as pointers.py's notes say (memory.STATE_PAGE_STEPS)."""
        found, writing = {}, self.current
        moves = getattr(self.fields, "moves", None) or {}
        try:
            for block in self.function.blocks.values():
                for statement in block.statements:
                    if not isinstance(statement, ir.SetReg):
                        continue
                    stepped = pointers.page_step(statement.value)
                    if stepped is None or stepped[0].index != statement.index:
                        continue
                    self.current = statement
                    name = self.vars.def_name(statement, statement.index)
                    kind = moves.get(id(statement), ({}, None))[0].get(statement.index)
                    if name is not None and self.vars.use_name(stepped[0]) == name and kind is not None \
                            and pointers.paged(kind):
                        found[name] = kind[0]
        finally:
            self.current = writing
        return found

    def walk_handed_back(self, statement, name, struct):
        """True where 'statement' is a call that sets 'name', a pointer that walks its 'struct' records, only by the
        result it returns, a pointer to the start of one of them (Emitter.result_structs): the C takes the callee's
        pointer (hit_box = player_car_write_hit_box(...)), or, a tail call, hands it on. memory.STATE_WALK_HANDBACKS;
        False without it."""
        if not memory.STATE_WALK_HANDBACKS or not isinstance(statement, (ir.Call, ir.TailCall)) \
                or statement.target is None:
            return False
        target = self.emitter.resolve(statement.target & 0xFFFFFF, getattr(statement, "entry", None))[0]
        returned = self.emitter.returned(target)
        if returned is None or returned[0] != "r" or self.emitter.result_structs.get(target) != struct:
            return False
        if any(self.vars.def_name(statement, index) == name and index != returned[1]
               for index in self.vars.statement_defs(statement)):
            return False
        self.emitter.walk_handbacks_used.add((self.entry, name))
        return True

    def entry_offset_here(self, name, struct, offset):
        """True when 'name' is a parameter of the function that comes in 'offset' bytes into a 'struct', less than
        one record, as pointers.py's notes say at its first statement (memory.STATE_ENTRY_OFFSETS)."""
        if not (memory.STATE_ENTRY_OFFSETS and memory.STATE_WALK_RECORDS) or not 0 < offset < pointers.STRUCTS[struct]:
            return False
        return self.entry_offsets().get(name) == (struct, offset)

    def entry_offsets(self):
        """{name: (structure, offset)} of the parameters that pointers.py's notes put past the start of a record of
        the state's at the function's first statement."""
        moves = getattr(self.fields, "moves", None)
        block = self.function.blocks[self.function.entry]
        first = (block.statements + ([block.end] if block.end is not None else []))[:1]
        if not moves or not first:
            return {}
        before = moves.get(id(first[0]), ({}, None))[0]
        found = {}
        for value in self.params:
            if value[0] != "r":
                continue
            kind = self.state_place(before.get(value[1]))
            name = self.vars.entry_name(value[1])
            if name is not None and kind is not None and kind[0] in pointers.STRUCTS and kind[1]:
                found[name] = (kind[0], kind[1])
        return found

    def entry_offset_arguments(self):
        """{name: structure} of the function's variables that a call hands to a parameter which comes in past the
        start of a record of that structure (Emitter.param_offsets); a name handed to two structures is left out."""
        found, writing = {}, self.current
        try:
            for block in self.function.blocks.values():
                for statement in block.statements + ([block.end] if block.end is not None else []):
                    if not isinstance(statement, (ir.Call, ir.TailCall)) or statement.target is None:
                        continue
                    target = self.emitter.resolve(statement.target & 0xFFFFFF, getattr(statement, "entry", None))[0]
                    for index in self.emitter.param_offsets.get(target, {}):
                        self.current = statement
                        name = self.vars.implicit_name(statement, index)
                        if name is not None:
                            found.setdefault(name, set()).add(self.emitter.param_structs[target][index])
        finally:
            self.current = writing
        return {name: structs.pop() for name, structs in found.items() if len(structs) == 1}

    def entry_offset_of(self, statement, index):
        """How far into its record the callee of the call 'statement' takes the pointer in register 'index'
        (memory.STATE_ENTRY_OFFSETS, Emitter.param_offsets); 0 for any other."""
        if not isinstance(statement, (ir.Call, ir.TailCall)) or statement.target is None:
            return 0
        target = self.emitter.resolve(statement.target & 0xFFFFFF, getattr(statement, "entry", None))[0]
        return self.emitter.param_offsets.get(target, {}).get(index, 0)

    def walk_read_here(self, statement, index, struct, offset):
        """True when 'statement', a call or a block end that reads register 'index' where a pointer that
        walks a 'struct' points 'offset' bytes past its start, can take the address of the field there
        (walk_place): a call that takes the address (not a pointer), the function's end handing back an
        address; no instruction."""
        if isinstance(statement, (ir.Call, ir.TailCall)) and statement.target is not None \
                and memory.STATE_ELEMENT_PARAMS:
            target = self.emitter.resolve(statement.target & 0xFFFFFF, getattr(statement, "entry", None))[0]
            wanted = self.emitter.param_structs.get(target, {}).get(index)
            if wanted in memory.STATE_ELEMENT_PARAMS:
                # (one that takes a pointer to values of the state's RAM: a field of the object's family that
                # holds such values, its address)
                return self.walk_values(struct, offset, wanted) is not None
        if self.walk_member(struct, offset) is None:
            return False
        if isinstance(statement, (ir.Call, ir.TailCall)):
            if statement.target is None:
                return False
            target = self.emitter.resolve(statement.target & 0xFFFFFF, getattr(statement, "entry", None))[0]
            if self.emitter.param_offsets.get(target, {}).get(index):
                # (a callee that takes it as far into a record of its kind: the C pointer, at the record)
                return self.emitter.param_structs.get(target, {}).get(index) == struct \
                    and self.emitter.param_offsets[target][index] == offset
            if self.emitter.param_structs.get(target, {}).get(index) is not None \
                    and (self.emitter.names[target], index) not in memory.ANY_PARAMETERS:
                return False    # (but one that takes any pointer: the place's, as it is)
            return not isinstance(statement, ir.TailCall) or self.emitter.result_structs.get(self.entry) is None
        if isinstance(statement, ir.Return):
            return self.returned != ("r", index) or self.emitter.result_structs.get(self.entry) is None
        return False

    def walk_values(self, struct, offset, kind):
        """C for the first value of the field 'offset' bytes into a 'struct' a walk points at, when 'struct' is the
        objects' and the field is one of the function's family (or inside a structure of it) that holds values
        of the width of the "elements" 'kind' (name_entry.time.characters[0]); else None."""
        layouts = self.emitter.layouts
        if struct != pointers.OBJECT or self.family is None or kind not in pointers.ELEMENTS:
            return None
        bits = pointers.Layouts.TYPES[pointers.ELEMENTS[kind]][0]
        view = layouts.views.get(struct, {}).get(self.family)
        for start, (name, inner, count) in layouts.scoped_nested.get(struct, {}).get(self.family, {}).items():
            size = pointers.STRUCTS.get(inner, 0)
            if not size or not start <= offset < start + size * count:
                continue
            found = layouts.lookup(inner, (offset - start) % size)
            member = self.walk_member(inner, (offset - start) % size)
            if found is None or found[1] != bits or member is None:
                return None
            element = f"[{(offset - start) // size}]" if count > 1 else ""
            return f"{view}.{name}{element}.{member}"
        found = layouts.scoped_field(struct, self.family, offset)
        if found is None or found[2] != offset or found[3] != bits:
            return None
        start = min(place for place, field in layouts.scoped[struct][self.family].items() if field[0] == found[1])
        number = layouts.scoped_array_count(struct, self.family, start)
        return f"{found[0]}.{found[1]}" + (f"[{(offset - start) * 8 // bits}]" if number is not None else "")

    def walk_offset(self, index):
        """How far past the start of its record the pointer register 'index' holds points, at the statement
        being written (pointers.py's notes); 0 where they say nothing."""
        moves = getattr(self.fields, "moves", None)
        kind = self.state_place(moves.get(id(self.current), ({}, None))[0].get(index) if moves else None)
        if kind is not None and memory.STATE_WALK_RECORDS and pointers.STRUCTS.get(kind[0]):
            return kind[1] % pointers.STRUCTS[kind[0]]    # (from the start of the record the C pointer is at)
        return kind[1] if kind is not None else 0

    def walk_record(self, index):
        """How many records past the one the notes count from the V70's pointer in register 'index' is, at the
        statement being written (memory.STATE_WALK_RECORDS): the C pointer is that many on, so a field the notes
        place in the first is name[-k]. 0 without the option."""
        if not memory.STATE_WALK_RECORDS:
            return 0
        moves = getattr(self.fields, "moves", None)
        kind = self.state_place(moves.get(id(self.current), ({}, None))[0].get(index) if moves else None)
        if kind is None or not pointers.STRUCTS.get(kind[0]):
            return 0
        return kind[1] // pointers.STRUCTS[kind[0]]

    def walk_member(self, struct, offset):
        """C for the place 'offset' bytes into a 'struct' (past its start) where something starts: a
        structure inside it ("car", "road_segments[3]"), a field ("hit_box_along"), an element of a field
        that is an array ("names[2]"); None elsewhere (and in an array of values, whose elements are
        whole)."""
        if struct in pointers.ELEMENTS:
            return None
        layouts = self.emitter.layouts
        for start, (name, inner, count) in layouts.nested.get(struct, {}).items():
            size = pointers.STRUCTS.get(inner, 0)
            if size and start <= offset < start + size * count and not (offset - start) % size:
                return name + (f"[{(offset - start) // size}]" if count > 1 else "")
        found = layouts.lookup(struct, offset)
        if found is not None and found[0] == offset:
            name = layouts.names[struct][offset]
            if name.startswith(("unk_", "var_")):
                return None
            return f"{name}[0]" if layouts.array_count(struct, offset) is not None else name
        for (array_struct, start), (element_bits, count) in pointers.FIELD_ARRAYS.items():
            width = element_bits // 8
            if array_struct == struct and count and start < offset < start + count * width \
                    and not (offset - start) % width:
                return f"{layouts.names[struct][start]}[{(offset - start) // width}]"
        return None

    def member_path(self, struct, offset):
        """walk_member() through the structures inside 'struct' too (object_lists[0].objects[0]); None where
        nothing starts there."""
        direct = self.walk_member(struct, offset)
        if direct is not None:
            return direct
        for start, (name, inner, count) in self.emitter.layouts.nested.get(struct, {}).items():
            size = pointers.STRUCTS.get(inner, 0)
            if size and start <= offset < start + size * count:
                inside = self.member_path(inner, (offset - start) % size)
                if inside is None:
                    return None
                return name + (f"[{(offset - start) // size}]" if count > 1 else "") + "." + inside
        return None

    def record_place(self, owner, offset, wanted):
        """C for the 'wanted' structure that starts 'offset' bytes into an 'owner', a member of it or one
        inside those ("object_lists[1]"); None where none starts there."""
        for start, (name, inner, count) in self.emitter.layouts.nested.get(owner, {}).items():
            size = pointers.STRUCTS.get(inner, 0)
            if size and start <= offset < start + size * count:
                here = name + (f"[{(offset - start) // size}]" if count > 1 else "")
                rest = (offset - start) % size
                if not rest and inner == wanted:
                    return here
                deeper = self.record_place(inner, rest, wanted)
                return f"{here}.{deeper}" if deeper is not None else None
        return None

    def below_record(self, name, own, offset, wanted):
        """C for a pointer to the 'wanted' structure 'offset' (below 0) bytes from where 'name', a pointer the C
        keeps to an 'own', points, in the structure pointers.BELOW says is below it (memory.STATE_BELOW):
        object_area_of(screen), &object_area_of(screen)->object_lists[0]; None elsewhere."""
        if not memory.STATE_BELOW or own not in pointers.BELOW or offset >= 0:
            return None
        size, under = pointers.BELOW[own]
        if -offset > size:
            return None
        if size + offset == 0 and under == wanted:
            self.emitter.below_used.add(under)
            return f"{under}_of({name})"
        path = self.record_place(under, size + offset, wanted)
        if path is None:
            return None
        self.emitter.below_used.add(under)
        return f"&{under}_of({name})->{path}"

    def kept_place(self, node, distance):
        """C for the address 'distance' bytes on from where 'node', a pointer the C keeps to a structure of the
        state's that does not walk it, points (memory.STATE_KEPT_PLACES): the place's by its name; below it
        (pointers.BELOW, memory.STATE_BELOW), the place's in the structure below through UNDER_of(). None
        elsewhere."""
        found = self.kept_node(node)
        if found is None or found[1] in pointers.ROM_STRUCTS or found[1] in pointers.BOARD_STRUCTS \
                or found[1] in pointers.ELEMENTS or found[1] not in pointers.STRUCTS:
            return None
        name, struct = found
        if distance < 0 and memory.STATE_BELOW and struct in pointers.BELOW:
            size, under = pointers.BELOW[struct]
            if -distance > size:
                return None
            self.emitter.below_used.add(under)
            path = self.member_path(under, size + distance) if size + distance else None
            if size + distance and path is None:
                return None
            return f"address_of(&{under}_of({name})->{path})" if path else f"address_of({under}_of({name}))"
        if memory.STATE_KEPT_PLACES and 0 < distance < pointers.STRUCTS[struct]:
            path = self.member_path(struct, distance)
            return f"address_of(&{name}->{path})" if path is not None else None
        return None

    def field_element_place(self, node, struct):
        """C for a pointer to an element of an array of a structure of the state's (memory.STATE_FIELD_INDEXES) where
        the original adds to a pointer the C keeps to the structure a constant and a number of elements the code
        works out: a field that is an array of values of the kind 'struct' names (an "elements" kind of their
        width), or structures 'struct' inside it by the count; &name->path[k + index]. None for any other value."""
        if not memory.STATE_FIELD_INDEXES or not isinstance(node, ir.Op) or node.name != "add" \
                or node.bits != pointers.POINTER_BITS:
            return None
        terms, pending = [], [node]
        while pending:
            term = pending.pop()
            if isinstance(term, ir.Op) and term.name == "add" and term.bits == node.bits:
                pending.extend(term.args)
            else:
                terms.append(term)
        kept = [term for term in terms if self.kept_node(term) is not None]
        constant = sum(term.value for term in terms if isinstance(term, ir.Const))
        rest = [term for term in terms if not isinstance(term, ir.Const) and term not in kept]
        if not kept and memory.STATE_LINKED_FIELD_INDEXES:
            return self.linked_element_place(terms, struct)    # (a link a field of the state holds)
        if len(kept) != 1:
            return None
        name, owner = self.kept_node(kept[0])
        if owner in pointers.ROM_STRUCTS or owner in pointers.BOARD_STRUCTS or owner in pointers.ELEMENTS \
                or owner not in pointers.STRUCTS:
            return None
        offset = constant & pointers.ADDRESS_MASK
        if name in self.walks:
            offset += self.walk_offset(kept[0].index)
        count = rest[0] if rest else None
        for term in rest[1:]:
            count = ir.op("add", (count, term), node.bits)
        if owner == pointers.OBJECT:
            return self.family_element_place(name, kept[0], offset, count, struct)
        if count is None:
            return None
        path = ""
        while True:
            inner = None
            for start, (member, kind, number) in self.emitter.layouts.nested.get(owner, {}).items():
                size = pointers.STRUCTS.get(kind, 0)
                if size and start <= offset < start + size * number:
                    inner = start, member, kind, number, size
            if inner is None:
                break
            start, member, kind, number, size = inner
            first, inside = divmod(offset - start, size)
            index = memory.element_index(count, size * 8) if number > 1 else None
            if index is not None:
                # (structures inside it by the count, the index a number of them: the one it says, or a value of
                # the values' width in it; an index of whole structures is never one of an array inside them)
                if not inside and kind == struct:
                    return self.field_element_text(name, path + member, first, index)
                if struct not in pointers.ELEMENTS:
                    return None
                found = pointers.array_holding(kind, inside) or self.emitter.layouts.lookup(kind, inside)
                inner = self.walk_member(kind, inside)
                if found is None or inner is None or found[1] != memory.element_bytes(struct) * 8:
                    return None
                return self.field_element_text(name, path + member, first, index) + "." + inner
            path += member + (f"[{(offset - start) // size}]" if number > 1 else "") + "."
            owner, offset = kind, (offset - start) % size
        if struct not in pointers.ELEMENTS:
            return None
        held = pointers.array_holding(owner, offset)
        width = memory.element_bytes(struct)
        if held is None or held[1] != width * 8 or (offset - held[0]) % width:
            return None
        index = memory.element_index(count, width * 8)
        field = self.emitter.layouts.names.get(owner, {}).get(held[0])
        if index is None or field is None or field.startswith(("unk_", "var_")):
            return None
        return self.field_element_text(name, path + field, (offset - held[0]) // width, index)

    def family_element_place(self, name, node, offset, count, struct, family=None):
        """field_element_place's for the objects: 'node' the register the objects' shared pointer is in (the
        function's family's fields: self.family), 'offset' bytes into it, plus 'count' (a number the code works out,
        or None): an element of an array of the family's (of values of the kind 'struct' names, or structures
        inside it by the count, or a value inside one of those), &current_object->view.path[k + index]. None for any
        other; 'family' the objects' family when 'name' is a link to one (linked_element_place), not the function's
        own."""
        layouts = self.emitter.layouts
        linked = False
        if family is None:
            family = self.family if self.kept_pointer(node.index) == pointers.OBJECT else None
            linked = family is None and memory.LINKED_FAMILY_PLACES and self.kept_pointer(node.index) is None
            if linked:
                family = self.linked_family(node)    # (an object a link of a family leads to: LINKED_FAMILY_PLACES)
            if family is None:
                return None
        view = layouts.views.get(pointers.OBJECT, {}).get(family)
        if view is None:
            return None
        if linked:
            made_places.LINKED_FAMILIES.add(self.function.name)
        for start, (member, kind, number) in layouts.scoped_nested.get(pointers.OBJECT, {}).get(family, {}).items():
            size = pointers.STRUCTS.get(kind, 0)
            if not size or not start <= offset < start + size * number:
                continue
            first, inside = divmod(offset - start, size)
            if count is None:
                index = ir.Const(0, 32)
            else:
                index = memory.element_index(count, size * 8)
                if index is None or number < 2:
                    return None
            if not inside and kind == struct:
                inner = ""
            elif struct in pointers.ELEMENTS:
                # (a field of the structure, or an element of one that is an array, of the values' width)
                found = pointers.array_holding(kind, inside) or layouts.lookup(kind, inside)
                inner = self.walk_member(kind, inside)
                if found is None or inner is None or found[1] != memory.element_bytes(struct) * 8:
                    return None
                inner = "." + inner
            else:
                return None
            if number < 2:
                self.emitter.field_indexes_used.add(self.entry)
                return f"&{name}->{view}.{member}{inner}"
            self.emitter.field_indexes_used.add(self.entry)
            if count is None:
                return f"&{name}->{view}.{member}[{first}]{inner}"
            if first:
                index = ir.op("add", (index, ir.Const(first, index.bits)), index.bits)
            return f"&{name}->{view}.{member}[{self.expr(index)}]{inner}"
        if struct not in pointers.ELEMENTS:
            return None
        width = memory.element_bytes(struct)
        for start, bits, number in pointers.arrays_of(pointers.OBJECT, family):
            if bits != width * 8 or not start <= offset < start + width * (number or 0) or (offset - start) % width:
                continue
            found = layouts.scoped_field(pointers.OBJECT, family, start)
            if found is None or found[2] != start:
                return None
            index = ir.Const(0, 32) if count is None else memory.element_index(count, bits)
            if index is None:
                return None
            return self.field_element_text(name, f"{found[0]}.{found[1]}", (offset - start) // width, index)
        return None

    def linked_element_place(self, terms, struct):
        """field_element_place's where the pointer the code adds to ('terms': what it adds) is no pointer the C keeps
        but a link to an object that a field of the state holds (memory.STATE_LINKED_FIELD_INDEXES): one 32-bit read
        of a field of RAM_FIELDS whose target is object.FAMILY, the rest constants and a number the code works out;
        &host_of(current_object)->road_tiles_change.road->road_surface.page_table[table_half]. None for any other."""
        loads = []
        for term in terms:
            inner = term
            while isinstance(inner, ir.Op) and inner.name in ("zext", "fits") and inner.bits >= 32:
                inner = inner.args[0]
            if isinstance(inner, ir.Load) and inner.bits == pointers.POINTER_BITS:
                loads.append((term, inner))
        if len(loads) != 1 or not self.emitter.rom_fields:
            return None
        term, load = loads[0]
        place = self.memory(load.address, load.bits, id(load))
        rom = self.rom_field(place[0]) if place is not None else None
        if rom is None or rom[1] is None or rom[1] is GLOBAL_FIELD or rom[4] \
                or not self.emitter.state_link(rom[1], rom[2]):
            return None
        base_text, rom_family, member = rom[:3]
        offsets = [each[2] for each in self.emitter.rom_fields if each[0] == rom_family and each[1] == member]
        target = pointers.SCOPED_TARGETS.get((pointers.OBJECT, rom_family, offsets[0])) if len(offsets) == 1 else None
        kind = pointers.link_kind(target[0]) if target is not None else None
        family = pointers.family_of(kind)
        if kind is None or kind[0] != pointers.OBJECT or kind[1] or family is None:
            return None
        constant = sum(each.value for each in terms if isinstance(each, ir.Const))
        rest = [each for each in terms if not isinstance(each, ir.Const) and each is not term]
        count = rest[0] if rest else None
        for each in rest[1:]:
            count = ir.op("add", (count, each), pointers.POINTER_BITS)
        text = self.family_element_place(self.rom_host(base_text, rom_family, member), None,
                                         constant & pointers.ADDRESS_MASK, count, struct, family)
        if text is not None:
            self.emitter.linked_indexes_used.add(self.function.name)
        return text

    def ring_definitions(self):
        """{id(value): ring's element} of the values of the function's register definitions that pointers.py
        leaves pointing at the start of a record of a ring of memory.STATE_RING_OFFSETS'."""
        if not hasattr(self, "_ring_definitions"):
            moves = getattr(self.fields, "moves", {})
            elements = set(pointers.RING_OFFSETS.values())
            self._ring_definitions = {}
            for block in self.function.blocks.values():
                for statement in block.statements:
                    after = moves.get(id(statement), ({}, None))[1] if isinstance(statement, ir.SetReg) else None
                    if after is not None and after[0] in elements and after[1] == 0 \
                            and isinstance(statement.value, ir.Op) and statement.value.name in ("add", "or", "and"):
                        self._ring_definitions[id(statement.value)] = after[0]
        return self._ring_definitions

    def ring_definition(self, value):
        """The ring's record (memory.STATE_RING_OFFSETS) a register's definition by 'value' leaves it pointing at the
        start of: the ring's start plus a byte offset of a record of it, by pointers.py's notes, or a call a handback
        line types as handing back a pointer to one (("handback", element)); else None."""
        if isinstance(value, tuple):
            found = value[1] if value[0] == "handback" and value[1] in set(pointers.RING_OFFSETS.values()) else None
        else:
            found = self.ring_definitions().get(id(value)) if isinstance(value, ir.Op) else None
        if found is not None:
            self.emitter.ring_offset_definitions.add(self.entry)
        return found

    def ring_within(self, register, struct):
        """True where every definition of 'register' that reaches here leaves it at a record of the ring of
        'struct' itself, none past its last: the ring's start plus a byte offset of a record of it, or a call a
        handback line types as handing back a pointer to one (memory.STATE_RING_OFFSETS)."""
        if not memory.STATE_RING_OFFSETS or struct not in set(pointers.RING_OFFSETS.values()) \
                or register.index in self.context:
            return False
        statements = {id(statement): statement for block in self.function.blocks.values()
                      for statement in block.statements + ([block.end] if block.end is not None else [])}
        reaching = self.reaching(register) or ()
        for reach in reaching:
            definition = statements.get(reach[1]) if reach[0] == "def" else None
            if isinstance(definition, ir.SetReg) and definition.index == register.index \
                    and self.ring_definitions().get(id(definition.value)) == struct \
                    and any(self.ring_offset_loaded(node, struct, 2, definition) for node in ir.walk(definition.value)):
                continue    # (the ring's start plus a field memory.STATE_RING_OFFSETS proves a byte offset of it)
            if definition is not None and self.handed_struct(definition, register.index) == struct:
                continue
            if memory.STATE_RING_WALKS and self.ring_walk_kept(reach, register.index, struct, frozenset()):
                self.emitter.ring_walks_used.add(self.entry)
                continue    # (a copy, the ring's wrap, a masked offset, a parameter: memory.STATE_RING_WALKS)
            return False
        if reaching:
            self.emitter.ring_offset_definitions.add(self.entry)
        return bool(reaching)

    def record_numbers(self):
        """memory.STATE_RECORD_NUMBERS: {id(node): C} of the record numbers of the function (record_number_text),
        taken only as the whole value of a register's definition or a store, or one of the two terms of a sum that
        is (zext, fits and trunc off): the assignment narrows the C's 64-bit difference to its variable."""
        if not hasattr(self, "_record_numbers"):
            self._record_numbers = {}
            for statement in self.ring_statements().values():
                if not isinstance(statement, (ir.SetReg, ir.Store)):
                    continue
                value = statement.value
                while isinstance(value, ir.Op) and value.name in ("zext", "fits", "trunc"):
                    value = value.args[0]
                candidates = [value]
                if isinstance(value, ir.Op) and value.name == "add" and len(value.args) == 2:
                    candidates = list(value.args)
                for candidate in candidates:
                    text = self.record_number_text(candidate)
                    if text is not None:
                        self._record_numbers[id(candidate)] = text
            if self._record_numbers:
                self.emitter.record_numbers_used.add(self.function.name)
        return self._record_numbers

    def record_number_text(self, node):
        """memory.STATE_RECORD_NUMBERS: C for 'node' where it is (p + n) & m (or (p & m) >> s, s the record's size's
        bits), p a pointer the C keeps to a record of an array of the state, n whole records, m a constant 2^k - 1
        (a multiple of the record's size) or a parameter every call passes such a constant in (Emitter.
        record_number_masks, checked in decompile.py), the array's address in every block of its owner a multiple
        of m + 1, and every definition of p that reaches here the owner's shared pointer plus the array's start and
        whole records, a ring's record of pointers.py's, or p moved by whole records (record_number_base):
        (p - owner->array + n / size) * size & m, or (p - owner->array) & (m >> s); else None."""
        if not isinstance(node, ir.Op):
            return None
        shift = 0
        if node.name == "shr":
            if not isinstance(node.args[1], ir.Const):
                return None
            shift, node = node.args[1].value, node.args[0]
            while isinstance(node, ir.Op) and node.name in ("zext", "fits"):
                node = node.args[0]    # (the masked value widened, or narrowed where it fits)
        if not isinstance(node, ir.Op) or node.name != "and" or len(node.args) != 2:
            return None
        pointer, mask = node.args
        narrowed = pointers.POINTER_BITS
        while isinstance(pointer, ir.Op) and pointer.name == "trunc" and not shift:
            narrowed, pointer = min(narrowed, pointer.bits), pointer.args[0]    # (cut above the mask: checked below)
        while isinstance(mask, ir.Op) and mask.name in ("zext", "fits"):
            mask = mask.args[0]
        moved = 0
        if isinstance(pointer, ir.Op) and pointer.name == "add" and len(pointer.args) == 2 \
                and isinstance(pointer.args[1], ir.Const) and pointer.bits == pointers.POINTER_BITS and not shift:
            pointer, moved = pointer.args[0], pointers.signed(pointer.args[1].value)
        if not isinstance(pointer, ir.Reg):
            return None
        kept = self.kept_node(pointer)
        if kept is None or pointer.index in self.context or kept[1] not in pointers.STRUCTS:
            return None
        struct, size = kept[1], pointers.STRUCTS[kept[1]]
        if moved % size or shift and 1 << shift != size:
            return None
        if isinstance(mask, ir.Const):
            if mask.value & (mask.value + 1) or (mask.value + 1) % size:
                return None
            mask_text, alignment = f"0x{mask.value:X}u", mask.value + 1
        elif isinstance(mask, ir.Reg) and not shift and mask.index not in self.context \
                and set(self.reaching(mask) or ()) == {("entry", mask.index)}:
            mask_text, alignment = self.register_read(mask)[0], None    # (a parameter: every call's, decompile.py)
        else:
            return None
        bases = self.record_number_base(pointer, struct, frozenset())
        if not bases or len(bases) != 1:
            return None
        owner_index, offset = next(iter(bases))
        owner = self.kept_pointer(owner_index)
        if any(isinstance(statement, ir.SetReg) and statement.index == owner_index
               for statement in self.ring_statements().values()):
            return None    # (the owner's pointer moved in the function: which block it is at may differ)
        blocks = [block + record * pointers.STRUCTS[owner] + offset
                  for block, _member, block_struct, records in memory.STATE_BLOCKS if block_struct == owner
                  for record in range(records or 0)]
        if not blocks or (alignment or min(address & -address for address in blocks)) > 1 << narrowed:
            return None    # (none, or a mask that may reach above the pointer's cut)
        if alignment is None:
            # (the largest power of two every block's array is a multiple of: every call's mask must be below it)
            lowest = min(address & -address for address in blocks)
            key = (self.entry, mask.index)
            self.emitter.record_number_masks[key] = min(lowest, self.emitter.record_number_masks.get(key, lowest))
        elif any(address % alignment for address in blocks):
            return None
        difference = f"{kept[0]} - {self.emitter.context_name(owner_index)}->" \
                     f"{self.emitter.layouts.nested[owner][offset][0]}"
        if moved:
            difference += f" {'+' if moved > 0 else '-'} {abs(moved) // size}"
        if shift:
            return f"({difference}) & 0x{(mask.value >> shift):X}u"
        return f"({difference}) * 0x{size:X}u & {mask_text}" if size != 1 else f"({difference}) & {mask_text}"

    def record_number_calls(self):
        """memory.STATE_RECORD_NUMBERS: {(callee, register): [(this function, the constant passed or None)]} for this
        function's calls of one whose parameter in that register masks a record's number (Emitter.
        record_number_masks): the constant every definition of the register that reaches the call sets."""
        found = {}
        for statement in self.ring_statements().values():
            if not isinstance(statement, (ir.Call, ir.TailCall)) or getattr(statement, "target", None) is None:
                continue
            target = self.emitter.resolve(statement.target & 0xFFFFFF, getattr(statement, "entry", None))[0]
            for callee, index in self.emitter.record_number_masks:
                if callee != target:
                    continue
                values = set()
                for reach in self.vars.implicit.get((id(statement), index)) or ():
                    definition = self.ring_statements().get(reach[1]) if reach[0] == "def" else None
                    value = definition.value if isinstance(definition, ir.SetReg) else None
                    while isinstance(value, ir.Op) and value.name in ("zext", "fits", "trunc"):
                        value = value.args[0]
                    values.add(value.value if isinstance(value, ir.Const) else None)
                found.setdefault((target, index), []).append(
                    (self.function.name, values.pop() if len(values) == 1 else None))
        return found

    def record_number_base(self, node, struct, seen):
        """memory.STATE_RECORD_NUMBERS: {(owner's register, array's offset)} of the arrays of records of 'struct'
        the definitions of register read 'node' that reach it leave it at: the owner's pointer the program shares
        (a register of the context the C keeps a pointer in) plus the array's start and whole records (from the
        one before the first to the last), a copy, or the pointer moved by whole records; one in 'seen' is being
        proved (a loop's step: taken). None where any is another."""
        size = pointers.STRUCTS[struct]
        found = set()
        for reach in self.reaching(node) or ():
            if reach in seen:
                continue
            definition = self.ring_statements().get(reach[1]) if reach[0] == "def" else None
            if not isinstance(definition, ir.SetReg) or definition.index != node.index:
                return None
            value = definition.value
            while isinstance(value, ir.Op) and value.name in ("zext", "fits", "trunc") and value.bits >= 32:
                value = value.args[0]
            if struct in pointers.RINGS and self.ring_definitions().get(id(definition.value)) == struct:
                # (a ring's record of pointers.py's: the ring's owner's shared pointer plus its start and an offset)
                ring_owner, start, _count = pointers.RINGS[struct]
                owners = {each.index for each in ir.walk(definition.value)
                          if isinstance(each, ir.Reg) and self.kept_pointer(each.index) == ring_owner}
                if len(owners) != 1:
                    return None
                found.add((owners.pop(), start))
                continue
            if isinstance(value, ir.Reg):
                base, step = value, 0
            elif isinstance(value, ir.Op) and value.name == "add" and len(value.args) == 2 \
                    and isinstance(value.args[0], ir.Reg) and isinstance(value.args[1], ir.Const) \
                    and value.bits == pointers.POINTER_BITS:
                base, step = value.args[0], pointers.signed(value.args[1].value)
            else:
                return None
            owner = self.kept_pointer(base.index)
            if owner is not None and owner != struct:
                members = [offset for offset, (_name, inner, count) in
                           self.emitter.layouts.nested.get(owner, {}).items()
                           if inner == struct and count and offset - size <= step < offset + count * size
                           and (step - offset) % size == 0]
                if len(members) != 1:
                    return None
                found.add((base.index, members[0]))
                continue
            if base.index in self.context or step % size:
                return None
            inner = self.record_number_base(base, struct, seen | {reach})
            if inner is None:
                return None
            found |= inner
        return found

    def ring_statements(self):
        """{id: statement} of the function's statements and block ends."""
        if not hasattr(self, "_ring_statements"):
            self._ring_statements = {id(statement): statement for block in self.function.blocks.values()
                                     for statement in block.statements + ([block.end] if block.end is not None else [])}
        return self._ring_statements

    def ring_walk_within(self, reaching, index, struct, seen):
        """memory.STATE_RING_WALKS: True where every definition in 'reaching' (of register 'index') leaves it at a
        record of the ring of 'struct' itself: ring_within's (a field's read, a handback) or ring_walk_kept's;
        'seen': the definitions being proved."""
        statements = self.ring_statements()
        for reach in reaching:
            definition = statements.get(reach[1]) if reach[0] == "def" else None
            if isinstance(definition, ir.SetReg) and definition.index == index \
                    and self.ring_definitions().get(id(definition.value)) == struct \
                    and any(self.ring_offset_loaded(node, struct, 2, definition) for node in ir.walk(definition.value)):
                continue
            if definition is not None and self.handed_struct(definition, index) == struct:
                continue
            if not self.ring_walk_kept(reach, index, struct, seen):
                return False
        return bool(reaching)

    def ring_walk_kept(self, reach, index, struct, seen):
        """memory.STATE_RING_WALKS: True where the definition 'reach' of register 'index' leaves it at a record of
        the ring of 'struct' itself, where the ones it is worked out from do (ring_walk_within): a copy of a register;
        the ring's start plus a byte offset of a record of it that the code shows inside the ring
        (ring_offset_held); a value of one register the C keeps a pointer of the ring's records in, and constants,
        that is a record of the ring for every record of it and the one before its first (the ring's own wrap,
        (p + 0x20) & ~0x5000); the function's entry, where the C types the parameter as a record of the ring (every
        call passes one so proved: decompile.py, Emitter.ring_walk_entries). One in 'seen' is being proved: taken."""
        if reach in seen:
            return True
        seen = seen | {reach}
        if reach[0] == "entry":
            if self.emitter.param_structs.get(self.entry, {}).get(index) != struct:
                return False
            self.emitter.ring_walk_entries.add((self.entry, index))
            return True
        definition = self.ring_statements().get(reach[1]) if reach[0] == "def" else None
        if not isinstance(definition, ir.SetReg) or definition.index != index:
            return False
        value = definition.value
        while isinstance(value, ir.Op) and value.name in ("zext", "fits", "trunc") and value.bits >= 32:
            value = value.args[0]
        if isinstance(value, ir.Reg):
            return value.index not in self.context \
                and self.ring_walk_within(self.reaching(value) or (), value.index, struct, seen)
        if self.ring_definitions().get(id(definition.value)) == struct and self.ring_walk_offset(value, struct):
            return True
        shifted = self.ring_shifts().get(id(value)) if memory.STATE_RING_SHIFTS else None
        if shifted is not None and shifted[0] == "last" and shifted[4] == struct:
            # (the ring's record a pointer moved by whole records is brought back to: inside, where that one is)
            return self.ring_walk_within(self.reaching(shifted[2]) or (), shifted[2].index, struct, seen)
        registers = {}
        for each in ir.walk(value):
            if isinstance(each, ir.Reg):
                registers.setdefault(each.index, each)
        pointer = [other for other, each in registers.items()
                   if self.kept_node(each) is not None and self.kept_node(each)[1] == struct]
        if len(pointer) != 1 or pointer[0] in self.context:
            return False
        constants = {}
        for other, each in registers.items():
            if other != pointer[0]:
                constants[other] = self.single_constant(each)
                if constants[other] is None:
                    return False
        owner, start, count = pointers.RINGS[struct]
        size = pointers.STRUCTS[struct]
        bases = [block + record * pointers.STRUCTS[owner] + start
                 for block, _member, block_struct, records in memory.STATE_BLOCKS if block_struct == owner
                 for record in range(records or 0)]
        if not bases:
            return False
        for base in bases:
            for number in range(-1, count):
                result = ring_evaluate(value, pointer[0], (base + number * size) & 0xFFFFFFFF, constants)
                if result is None:
                    return False
                place = (result - base) & 0xFFFFFFFF
                if place % size or place // size >= count:
                    return False
        return self.ring_walk_within(self.reaching(registers[pointer[0]]) or (), pointer[0], struct, seen)

    def ring_walk_offset(self, value, struct):
        """memory.STATE_RING_WALKS: True where 'value' is a pointer the C keeps to the structure that holds the ring
        of 'struct' plus the ring's start (no record more) plus a byte offset of a record of it the code shows
        inside the ring (ring_offset_held: a mask, a field, constants), added or in the pointer's 64 KB page."""
        owner, start, _count = pointers.RINGS[struct]
        terms = None
        if value.name == "or":
            for high, low in (value.args, tuple(reversed(value.args))):
                if isinstance(high, ir.Op) and high.name == "and" and high.args[1] == ir.Const(0xFFFF0000, 32):
                    offset = pointers.page_low(low, high.args[0])
                    if offset is not None:
                        terms = [high.args[0], offset]
                        break
        elif value.name == "add":
            terms = [value]
        if terms is None:
            return False
        flat, pending = [], list(terms)
        while pending:
            term = pending.pop()
            if isinstance(term, ir.Op) and term.name == "add" and term.bits == pointers.POINTER_BITS:
                pending.extend(term.args)
            else:
                flat.append(term)
        constant = sum(term.value for term in flat if isinstance(term, ir.Const))
        others = [term for term in flat if not isinstance(term, ir.Const)]
        if len(others) != 2 or pointers.signed(constant - start):
            return False
        return any(self.kept_node(pointer) is not None and self.kept_node(pointer)[1] == owner
                   and self.ring_offset_held(offset, struct) for pointer, offset in (others, tuple(reversed(others))))

    def ring_shifts(self):
        """memory.STATE_RING_SHIFTS: {id(node): (what, register, pointer, move, struct)} for the function's moves
        of a pointer to a ring's record by whole records: "move" for the value that moves it (register = pointer +
        move), "same" for an operation of the register's that only the next ones read (| 0x2000), "last" for the
        one that brings it back to the ring's record ((& 0xAFFF) and an address read through it). Each is
        worked out at every record of the ring and the one before its first, moved by every whole number of
        records within the profile's bound: the last ones must give the record the ring's own wrap gives; the
        moved value's definitions no other statement reads, nor a call or the function's end."""
        if hasattr(self, "_ring_shifts"):
            return self._ring_shifts
        self._ring_shifts = {}
        bound = memory.STATE_RING_SHIFTS.get(self.function.name)
        if bound is None or not hasattr(self, "vars"):
            return self._ring_shifts
        moves = getattr(self.fields, "moves", {})
        elements = set(pointers.RING_OFFSETS.values())
        uses, implicit = {}, set()
        for node_id, reaching in self.vars.uses.items():
            for definition in reaching:
                uses.setdefault(definition, []).append((node_id, reaching))
        for reaching in self.vars.implicit.values():
            implicit |= set(reaching)
        for statement in self.ring_statements().values():
            if not isinstance(statement, ir.SetReg):
                continue
            value = ring_stripped(statement.value)
            if not isinstance(value, ir.Op) or value.name != "add" or value.bits != 32 \
                    or not all(isinstance(arg, ir.Reg) for arg in value.args):
                continue
            before = moves.get(id(statement), ({}, None))[0]
            for pointer, move in (value.args, tuple(reversed(value.args))):
                held = before.get(pointer.index) or (None, None)
                if held[0] not in elements or held[1] != 0 or move.bits != 32 or pointer.index in self.context:
                    continue
                struct = held[0]
                owner, start, count = pointers.RINGS[struct]
                size = pointers.STRUCTS[struct]
                if size & (size - 1) or (1 << 32) // size % count \
                        or self.held_zeros(move, 3) < size.bit_length() - 1:
                    continue
                bases = [block + record * pointers.STRUCTS[owner] + start
                         for block, _member, block_struct, records in memory.STATE_BLOCKS if block_struct == owner
                         for record in range(records or 0)]
                step = bound - bound % size
                starts = [(base, number, moved) for base in bases for number in range(-1, count)
                          for moved in range(-step, step + 1, size)]
                found = self.ring_shift_chain(statement, starts, size, count, uses, implicit)
                if found is not None and bases:
                    for node_id, what in found.items():
                        self._ring_shifts[node_id] = (what[0], what[1], pointer, move, struct)
                    self._ring_shifts[id(value)] = ("move", ir.Reg(statement.index, 32), pointer, move, struct)
                    break
        return self._ring_shifts

    def ring_shift_chain(self, first, starts, size, count, uses, implicit):
        """memory.STATE_RING_SHIFTS: {id(node): (what, register node)} of the operations that read the register
        'first' moves a ring's record in, from 'starts' ((base, record, move) each), up to the ones that give the
        ring's record back; None where any read of a value in between is another (or a call's, or the end's)."""
        index = first.index
        found = {}
        pending = [(("def", id(first), index),
                    [(base + number * size + moved) & 0xFFFFFFFF for base, number, moved in starts])]
        wraps = [base + (number + moved // size) % count * size for base, number, moved in starts]
        while pending:
            definition, values = pending.pop()
            if definition in implicit or not uses.get(definition):
                return None
            for node_id, reaching in uses[definition]:
                if reaching != frozenset([definition]):
                    return None
                statement, node = self.vars.use_statement[node_id]
                if isinstance(statement, ir.SetReg) and statement.index == index:
                    read = ring_stripped(statement.value)
                else:
                    loads = [each for expression in ir.statement_expressions(statement) for each in ir.walk(expression)
                             if isinstance(each, ir.Load) and any(inner is node for inner in ir.walk(each.address))]
                    if len(loads) != 1:
                        return None
                    read = loads[0].address
                    if isinstance(read, ir.Op) and read.name == "add" and isinstance(read.args[1], ir.Const) \
                            and 0 < read.args[1].value < size:
                        read = read.args[0]    # (a field of the record: the record's address)
                if any(isinstance(each, ir.Reg) and each.index != index for each in ir.walk(read)):
                    return None
                results = [ring_evaluate(read, index, each, {}) for each in values]
                if any(result is None for result in results):
                    return None
                if results == wraps:
                    found[id(read)] = ("last", node)
                elif isinstance(statement, ir.SetReg) and statement.index == index:
                    found[id(read)] = ("same", node)
                    pending.append((("def", id(statement), index), results))
                else:
                    return None
        return found

    def ring_evidence_place(self, node, struct):
        """memory.STATE_RING_EVIDENCE_PLACES: C for 'node' where it is a pointer the C keeps to the first record of
        a ring of STATE_RING_OFFSETS' (every definition of it that reaches here is a pointer the C keeps to the
        ring's owner plus the ring's start) moved in its 64 KB page by a register the function stores, as it is
        here, into a field of the ring's whose stores in this function the profile's evidence takes:
        &screen->road_segments[grid_segment / 0x20u]. None for any other value."""
        if struct not in set(pointers.RING_OFFSETS.values()) or not isinstance(node, ir.Op) or node.name != "or" \
                or node.bits != pointers.POINTER_BITS:
            return None
        pointer = offset = None
        for high, low in (node.args, tuple(reversed(node.args))):
            if isinstance(high, ir.Op) and high.name == "and" and high.args[1] == ir.Const(0xFFFF0000, 32) \
                    and pointers.page_low(low, high.args[0]) is not None:
                pointer, offset = high.args[0], pointers.page_low(low, high.args[0])
                break
        narrowed = 32
        while isinstance(offset, ir.Op) and offset.name in ("zext", "fits", "trunc") and offset.args[0].bits >= 16:
            narrowed = min(narrowed, offset.bits) if offset.name == "trunc" else narrowed
            offset = offset.args[0]
        kept = self.kept_node(pointer) if pointer is not None else None
        if kept is None or kept[1] != struct or not isinstance(offset, ir.Reg) or offset.index in self.context \
                or pointer.index in self.context or self.widths.get(self.vars.use_name(offset), 32) > narrowed:
            return None    # (a narrowing the C's variable does not already make: not taken off)
        owner, start, _count = pointers.RINGS[struct]
        size = pointers.STRUCTS[struct]
        reaching = self.reaching(pointer) or ()
        owners = set()
        for reach in reaching:
            definition = self.ring_statements().get(reach[1]) if reach[0] == "def" else None
            if not isinstance(definition, ir.SetReg) or definition.index != pointer.index:
                return None
            flat, pending = [], [ring_stripped(definition.value)]
            while pending:
                term = pending.pop()
                if isinstance(term, ir.Op) and term.name == "add" and term.bits == pointers.POINTER_BITS:
                    pending.extend(term.args)
                else:
                    flat.append(term)
            others = [term for term in flat if not isinstance(term, ir.Const)]
            constant = sum(term.value for term in flat if isinstance(term, ir.Const))
            if len(others) != 1 or self.kept_node(others[0]) is None or self.kept_node(others[0])[1] != owner \
                    or pointers.signed(constant - start):
                return None
            owners.add(self.kept_node(others[0])[0])
        reached = self.reaching(offset)
        if len(owners) != 1 or not reached:
            return None
        for statement in self.ring_statements().values():
            field = self.fields.get(id(statement)) if isinstance(statement, ir.Store) else None
            if field is None or field[0] not in pointers.STRUCTS \
                    or pointers.RING_OFFSETS.get((field[0], field[1])) != struct:
                continue
            name = f"{field[0]}.{self.emitter.layouts.names[field[0]][field[1]]}"
            if self.function.name not in memory.STATE_RING_OFFSETS.get(name, (None, ()))[1]:
                continue
            value = statement.value
            while isinstance(value, ir.Op) and value.name in ("zext", "fits", "trunc") and value.bits >= 16:
                value = value.args[0]
            if isinstance(value, ir.Reg) and value.index == offset.index and self.reaching(value) == reached:
                self.emitter.ring_evidence_places.add(self.function.name)
                index = ir.op("udiv", (offset, ir.Const(size, offset.bits)), offset.bits)
                return f"&{owners.pop()}->{self.emitter.layouts.nested[owner][start][0]}[{self.expr(index)}]"
        return None

    def ring_shift_text(self, node):
        """memory.STATE_RING_SHIFTS: C for 'node' where ring_shifts has it: the record by its number where the
        pointer is moved, the pointer itself for the operations after it; else None. A move of a pointer not proved
        inside its ring stops the decompile."""
        found = self.ring_shifts().get(id(node))
        if found is None:
            return None
        what, register, pointer, move, struct = found
        kept = self.kept_node(pointer if what == "move" else register)
        if kept is None or kept[1] != struct:
            return None
        if what != "move":
            return kept[0]
        if not self.ring_within(pointer, struct):
            raise SystemExit(f"STATE_RING_SHIFTS: {self.function.name}: a pointer to a {struct} moved by whole "
                             "records is not proved inside its ring")
        owner, start, count = pointers.RINGS[struct]
        context = [self.emitter.context_name(each) for each, kind in pointers.CONTEXT_KINDS.items()
                   if kind[:2] == (owner, 0) and self.emitter.pointer_struct(each) == owner]
        if len(context) != 1:
            return None
        self.emitter.ring_shifts_used.add(self.function.name)
        ring = f"{context[0]}->{self.emitter.layouts.nested[owner][start][0]}"
        size = pointers.STRUCTS[struct]
        return f"&{ring}[({kept[0]} - {ring} + {self.expr(move)} / 0x{size:X}u) & 0x{count - 1:X}u]"

    def ring_walk_calls(self):
        """memory.STATE_RING_WALKS: {(callee, register): [(this function, whether the call passes a record inside
        the ring)]} for
        this function's calls of one function whose parameter in that register the C types as a record of a ring
        of memory.STATE_RING_OFFSETS'."""
        found = {}
        elements = set(pointers.RING_OFFSETS.values())
        for statement in self.ring_statements().values():
            if not isinstance(statement, (ir.Call, ir.TailCall)) or getattr(statement, "target", None) is None:
                continue
            target = self.emitter.resolve(statement.target & 0xFFFFFF, getattr(statement, "entry", None))[0]
            for index, struct in self.emitter.param_structs.get(target, {}).items():
                if struct in elements:
                    reaching = self.vars.implicit.get((id(statement), index))
                    found.setdefault((target, index), []).append((self.function.name, bool(reaching)
                        and self.ring_walk_within(reaching, index, struct, frozenset())))
        return found

    def ring_offset_loaded(self, node, struct, depth, statement):
        """True where 'node' is a read of a field memory.STATE_RING_OFFSETS proves a byte offset of a record of the
        ring of 'struct' (widened or not), or a register of the function's own every definition of which that
        reaches is one ('depth' deep): an offset inside the ring, none past its last. 'statement': the one 'node' is in."""
        while isinstance(node, ir.Op) and node.name in ("zext", "fits"):
            node = node.args[0]
        if isinstance(node, ir.Load):
            before = getattr(self.fields, "moves", {}).get(id(statement), ({}, None))[0]
            return pointers.kind_of(node, before, {}) == (pointers.RING_OFFSET, struct)
        if not isinstance(node, ir.Reg) or not depth or node.index in self.context:
            return False
        statements = {id(statement): statement for block in self.function.blocks.values()
                      for statement in block.statements}
        reaching = self.reaching(node) or ()
        return bool(reaching) and all(
            reach[0] == "def" and isinstance(statements.get(reach[1]), ir.SetReg)
            and statements[reach[1]].index == node.index
            and self.ring_offset_loaded(statements[reach[1]].value, struct, depth - 1, statements[reach[1]])
            for reach in reaching)

    def ring_record(self, base, struct):
        """C for the record of a ring of the state's (memory.STATE_RING_RECORDS) whose field the code reaches at
        'base': a pointer the C keeps to the ring's owner, plus the ring's start and so many records, plus a
        number of bytes the code works out that its low bits (the definitions of the registers in it that reach
        here) show a whole number of records: name->ring[bytes / size + k]; None for any other place."""
        if not memory.STATE_RING_RECORDS or struct not in pointers.RINGS or not isinstance(base, ir.Op) \
                or base.name != "add" or base.bits != pointers.POINTER_BITS:
            return None
        owner, start, _count = pointers.RINGS[struct]
        size = pointers.STRUCTS[struct]
        terms, pending = [], [base]
        while pending:
            term = pending.pop()
            if isinstance(term, ir.Op) and term.name == "add" and term.bits == base.bits:
                pending.extend(term.args)
            else:
                terms.append(term)
        kept = [term for term in terms if self.kept_node(term) is not None]
        constant = sum(term.value for term in terms if isinstance(term, ir.Const)) & pointers.ADDRESS_MASK
        rest = [term for term in terms if not isinstance(term, ir.Const) and term not in kept]
        if len(kept) != 1 or len(rest) != 1 or self.kept_node(kept[0])[1] != owner or (constant - start) % size \
                or pointers.signed(constant - start) < 0 or size & (size - 1) or self.held_zeros(rest[0], 3) < size.bit_length() - 1:
            return None
        index = ir.op("udiv", (rest[0], ir.Const(size, rest[0].bits)), rest[0].bits)
        first = (constant - start) // size
        if first:
            index = ir.op("add", (index, ir.Const(first & 0xFFFFFFFF, index.bits)), index.bits)
        self.emitter.ring_records_used.add(self.entry)
        return f"{self.kept_node(kept[0])[0]}->{self.emitter.layouts.nested[owner][start][0]}[{self.expr(index)}]"

    def ring_offset_held(self, node, element, depth=3):
        """memory.STATE_RING_OFFSETS: True where 'node' is surely a byte offset of a record of the ring of 'element'
        (pointers.RING_OFFSETS): a constant one, a field that holds one, a register every assignment of which that
        reaches here gives one ('depth' deep at most), a value its mask and low bits show one."""
        size, count = pointers.STRUCTS[element], pointers.RINGS[element][2]
        while isinstance(node, ir.Op) and node.name in ("zext", "fits", "trunc") and node.bits >= 16:
            node = node.args[0]
        if isinstance(node, ir.Const):
            return node.value % size == 0 and node.value <= (count - 1) * size
        if isinstance(node, ir.Load):
            field = self.fields.get(id(node))
            return field is not None and field[0] in pointers.STRUCTS \
                and pointers.RING_OFFSETS.get((field[0], field[1])) == element
        if isinstance(node, ir.Reg):
            if not depth or node.index in self.context:
                return False
            if not hasattr(self, "_statements_by_id"):
                self._statements_by_id = {id(statement): statement for block in self.function.blocks.values()
                                          for statement in block.statements}
            reaching = self.reaching(node)
            for reach in reaching or ():
                definition = self._statements_by_id.get(reach[1]) if reach[0] == "def" else None
                if not isinstance(definition, ir.SetReg) or definition.index != node.index \
                        or not self.ring_offset_held(definition.value, element, depth - 1):
                    return False
            return bool(reaching)
        if isinstance(node, ir.Op) and node.name == "and" and isinstance(node.args[1], ir.Const):
            top = pointers.upper_bound(node)
            return self.held_zeros(node, depth) >= size.bit_length() - 1 and top - top % size <= (count - 1) * size
        return False

    def ring_offset_place(self, node, struct):
        """memory.STATE_RING_OFFSETS: C for a pointer to a record of a ring the code makes as a pointer the C keeps
        to the structure that holds the ring plus the ring's start and whole records, plus a byte offset of a record
        of it (ring_offset_held), added or in the pointer's 64 KB page (from the ring's own start: the ring's place
        keeps it from wrapping, decompile.py checks): &name->ring[offset / size + k]. None for any other value."""
        if struct not in set(pointers.RING_OFFSETS.values()) or not isinstance(node, ir.Op) \
                or node.bits != pointers.POINTER_BITS:
            return None
        owner, start, _count = pointers.RINGS[struct]
        size = pointers.STRUCTS[struct]
        terms, paged = None, False
        if node.name == "or":
            for high, low in (node.args, tuple(reversed(node.args))):
                if isinstance(high, ir.Op) and high.name == "and" and high.args[1] == ir.Const(0xFFFF0000, 32):
                    offset = pointers.page_low(low, high.args[0])
                    if offset is not None:
                        terms, paged = [high.args[0], offset], True
                        break
        elif node.name == "add":
            terms = [node]
        if terms is None:
            return None
        flat, pending = [], list(terms)
        while pending:
            term = pending.pop()
            if isinstance(term, ir.Op) and term.name == "add" and term.bits == pointers.POINTER_BITS:
                pending.extend(term.args)
            else:
                flat.append(term)
        constant = sum(term.value for term in flat if isinstance(term, ir.Const))
        others = [term for term in flat if not isinstance(term, ir.Const)]
        if len(others) != 2:
            return None
        for pointer, offset in (others, tuple(reversed(others))):
            kept = self.kept_node(pointer)
            if kept is None or kept[1] != owner or not self.ring_offset_held(offset, struct):
                continue
            place = pointers.signed(constant - start)
            if place % size or (paged and place):
                continue
            while isinstance(offset, ir.Op) and offset.name in ("zext", "fits") and offset.args[0].bits >= 16:
                offset = offset.args[0]
            index = ir.op("udiv", (offset, ir.Const(size, offset.bits)), offset.bits)
            if place > 0:
                index = ir.op("add", (index, ir.Const(place // size, index.bits)), index.bits)
            self.emitter.ring_offset_places.add(self.entry)
            # (records before the one the offset gives: the pointer moved back, not an index less than it, which as an
            # unsigned number would be past the array's end where a pointer is 64 bits: &screen->road_segments[i] - 1)
            back = f" - {-place // size}" if place < 0 else ""
            text = f"&{kept[0]}->{self.emitter.layouts.nested[owner][start][0]}[{self.expr(index)}]{back}"
            if back:
                self.ring_walk_starts.add(text)    # (before the array where the offset gives its first: ring_walks)
            return text
        return None

    def ring_offset_store(self, statement, field):
        """memory.STATE_RING_OFFSETS: proves the store 'statement' of the field 'field' (one of pointers.RING_OFFSETS)
        a byte offset of a record of its ring: ring_offset_held's, or every value it works out from the ones the
        field (and any other of the ring's offsets) and the ring's records can hold is one; or, where it is not, the
        next store of the block puts the field back to one from it (+= 0x20u, then &= 0xAFFFu). A mask of the stored
        value keeps only the bits the value under it can have (& 0xFFFu). Any other store stops the decompile, but in
        the functions the profile names for the field (its evidence)."""
        element = pointers.RING_OFFSETS[(field[0], field[1])]
        name = f"{field[0]}.{self.emitter.layouts.names[field[0]][field[1]]}"
        size, count = pointers.STRUCTS[element], pointers.RINGS[element][2]
        allowed = set(range(0, count * size, size))
        value = statement.value
        while isinstance(value, ir.Op) and value.name in ("zext", "fits", "trunc") and value.bits >= 16:
            value = value.args[0]
        if not hasattr(self, "_ring_blocks"):
            self._ring_blocks = {id(each): (block, number) for block in self.function.blocks.values()
                                 for number, each in enumerate(block.statements)}
        block, number = self._ring_blocks.get(id(statement), (None, None))
        earlier = None
        if block is not None and number:
            before = block.statements[number - 1]
            if isinstance(before, ir.Store) and before.address == statement.address:
                earlier = before    # (the store before this one, of the same place: what this one reads back)
        loads = allowed
        if earlier is not None:
            loads = self.ring_offset_values(earlier.value, element, allowed)
        values = self.ring_offset_values(value, element, loads) if loads is not None else None
        # (a value the field's own reads are not in, or with no store of the place right before it: as it is)
        held = self.ring_offset_held(value, element) \
            and (earlier is None or not any(isinstance(each, ir.Load) for each in ir.walk(value)))
        if values is not None and values <= allowed or held:
            self.emitter.ring_offset_stores.add(name)
            self.ring_offset_narrow(statement, value, element, loads)
            return
        following = block.statements[number + 1] if block is not None and number + 1 < len(block.statements) else None
        if isinstance(following, ir.Store) and following.address == statement.address and values is not None:
            after = self.ring_offset_values(following.value, element, values)
            if after is not None and after <= allowed:
                return    # (an offset moved on, which the next store puts back into the ring)
        evidence = memory.STATE_RING_OFFSETS.get(name, (None, ()))[1]
        if self.function.name in evidence:
            self.emitter.ring_offset_evidence.add((name, self.function.name))
            return
        raise SystemExit(f"STATE_RING_OFFSETS: {self.function.name}: a store of {name} not proved a byte offset of a "
                        f"record of its ring")

    def ring_offset_values(self, node, element, loads):
        """The values 'node' can work out where every read of a field of the ring of 'element' in it is one of
        'loads' (the same one), every register the C keeps as a pointer to a record of that ring points at any
        record of it, of any block of the state that holds it, and every other register holds the one constant its
        variable is ever given; None where it reads anything else, or more than 2 ** 16 cases."""
        owner, start, count = pointers.RINGS[element]
        size = pointers.STRUCTS[element]
        before = getattr(self.fields, "moves", {}).get(id(self.current), ({}, None))[0]
        reads, registers, outside, pending = [], {}, [], [node]
        while pending:
            each = pending.pop()
            outside.append(each)
            if isinstance(each, ir.Op):
                pending.extend(each.args)    # (not into a read's address: the read is one value)
        for each in outside:
            if isinstance(each, ir.Load):
                field = self.fields.get(id(each))
                if field is None or field[0] not in pointers.STRUCTS \
                        or pointers.RING_OFFSETS.get((field[0], field[1])) != element:
                    return None
                reads.append(each)
            elif isinstance(each, ir.Reg) and each.index not in registers:
                kind = before.get(each.index)
                if kind is not None and kind[0] == element and not kind[1] % size:
                    registers[each.index] = sorted(block + record * pointers.STRUCTS[owner] + start + number * size
                                                   for block, _member, block_struct, records in memory.STATE_BLOCKS
                                                   if block_struct == owner for record in range(records or 0)
                                                   for number in range(count))
                else:
                    constant = self.single_constant(each)
                    if constant is None:
                        return None
                    registers[each.index] = [constant]
        cases = [{}]
        for index, numbers in registers.items():
            cases = [dict(case, **{str(index): number}) for case in cases for number in numbers]
            if len(cases) > 1 << 16:
                return None
        found = set()
        for case in cases:
            for loaded in (sorted(loads) if reads else [None]):
                result = ring_offset_evaluate(node, {int(key): number for key, number in case.items()},
                                              {id(read): loaded for read in reads})
                if result is None:
                    return None
                found.add(result)
        return found

    def ring_offset_narrow(self, statement, value, element, loads):
        """A stored offset's mask with only the bits the value under it can have (& 0xAFFFu after + 0x20u: the
        address's mask the code uses: & 0xFFFu, the ring's wrap), in the statement itself."""
        if not (isinstance(value, ir.Op) and value.name == "and" and isinstance(value.args[1], ir.Const)):
            return
        under = self.ring_offset_values(value.args[0], element, loads)
        if not under:
            return
        mask = value.args[1].value & ((1 << max(under).bit_length()) - 1)
        if mask == value.args[1].value:
            return
        narrowed = ir.Op("and", (value.args[0], ir.Const(mask, value.args[1].bits)), value.bits)
        statement.value = ir.rebuild(statement.value, lambda current: narrowed if current is value else None)

    def held_zeros(self, node, depth):
        """How many low bits of 'node' are known to be zero, with each of the function's own registers in it at the
        least of what the assignments of it that reach here give ('depth' assignments deep at most)."""
        zeros = {}
        for each in ir.walk(node):
            if not isinstance(each, ir.Reg) or each.index in zeros:
                continue
            zeros[each.index] = 0
            if not depth or each.index in self.context:
                continue
            if not hasattr(self, "_statements_by_id"):
                self._statements_by_id = {id(statement): statement for block in self.function.blocks.values()
                                          for statement in block.statements}
            found = []
            for reach in self.reaching(each) or ():
                definition = self._statements_by_id.get(reach[1]) if reach[0] == "def" else None
                if not isinstance(definition, ir.SetReg) or definition.index != each.index:
                    found = [0]
                    break
                found.append(self.held_zeros(definition.value, depth - 1))
            zeros[each.index] = min(found) if found else 0
        return pointers.low_zeros(node, zeros)

    def field_element_text(self, name, path, first, index):
        """&name->path[first + index], the element field_element_place found."""
        if first:
            index = ir.op("add", (index, ir.Const(first, index.bits)), index.bits)
        self.emitter.field_indexes_used.add(self.entry)
        return f"&{name}->{path}[{self.expr(index)}]"

    def walk_place(self, name, index):
        """C for the address the original holds in 'name', a pointer that walks its record (walk_steps), read
        from register 'index' at the statement being written: its record's where it points at the start
        (address_of(name)), else the address of the place in the record it points at
        (address_of(&road_row_record->hit_box_along))."""
        offset = self.walk_offset(index)
        if not offset:
            return f"address_of({name})"
        return f"address_of(&{name}->{self.walk_member(self.local_pointers[name], offset)})"

    def walk_text(self, name, struct, statement, walk):
        """The C of 'statement', which sets 'name', a pointer that walks its record (walk_steps): nothing for
        a step within the record, the pointer moved by records for one onto another, else the pointer to
        the record its value points into."""
        how, amount = walk
        if how == "pages":
            # (memory.STATE_PAGE_STEPS: a byte the page moves by, on or back)
            return [f"{name} += (int8_t)({self.expr(amount)});"]
        if how == "set" and memory.STATE_PAGE_STEPS and pointers.paged((struct, 0)):
            # (a paged record's pointer moved onto another record, "inc h" with L kept: by records)
            text = self.pointer_value(statement.value, struct, -amount)
            if text in (f"{name} + 1", f"{name} - 1"):
                return [f"{name}{'++' if text[-3] == '+' else '--'};"]
            if text.startswith((f"{name} + ", f"{name} - ")):
                return [f"{name} {text[len(name) + 1]}= {text[len(name) + 3:]};"]
        if how == "set":
            text = self.pointer_value(statement.value, struct, -amount)
            if text == name:
                return []    # (a move within its record: a ring's pointer masked where it does not wrap)
            if struct in memory.ROM_BACK_LISTS and text.startswith(f"{name} - "):
                return [f"{name} -= {text[len(name) + 3:]};"]
            return [self.pointer_moved(name, struct, text)]
        if amount == 0:
            return []
        if amount in (1, -1):
            return [f"{name}{'++' if amount > 0 else '--'};"]
        return [f"{name} {'+' if amount > 0 else '-'}= {abs(amount)};"]

    def pointer_moved(self, name, struct, text):
        """The assignment of the pointer 'text' to 'name', a pointer to 'struct': a move of its own where 'text' is
        that pointer plus a count of memory.ROM_BYTE_COUNTS (places += view_offset / 4u)."""
        moved = re.fullmatch(r"(\w+) \+ (\d+)", text) if struct in memory.BOARD_RECORD_DISTANCES else None
        if moved is not None and memory.record_distance(struct, int(moved.group(2))):
            # (memory.BOARD_RECORD_DISTANCES: copy_entry = sprite_entry + SPRITE_HALFWAY)
            text = f"{moved.group(1)} + {memory.record_distance(struct, int(moved.group(2)))}"
        if struct in memory.ROM_QUEUES or struct in memory.ROM_BACK_LISTS and struct in self.emitter.link_records:
            if text == f"{name} + 1":
                return f"{name}++;"
            if text.startswith(f"{name} - "):
                return f"{name} -= {text[len(name) + 3:]};"
        if (self.function.name, struct) in pointers.BYTE_COUNTS and text.startswith(f"{name} + "):
            return f"{name} += {text[len(name) + 3:]};"
        if memory.STATE_HELD_MOVES and text in (f"{name} + 1", f"{name} - 1"):
            return f"{name}{'++' if text[-3] == '+' else '--'};"    # (moved by a record, held_moves)
        if memory.POINTER_SELF_MOVES and text in (f"{name} + 1", f"{name} - 1"):
            self.emitter.step7_used.add("POINTER_SELF_MOVES")
            return f"{name}{'++' if text[-3] == '+' else '--'};"
        if memory.POINTER_SELF_MOVES and text.startswith((f"{name} + ", f"{name} - ")) and re.fullmatch(r"\w+", text[len(name) + 3:]):
            self.emitter.step7_used.add("POINTER_SELF_MOVES")
            return f"{name} {text[len(name) + 1]}= {text[len(name) + 3:]};"    # (by a number or a variable)
        return f"{name} = {text};"

    def signature_pointers(self):
        """({register: structure} of the parameters, the structure of the result or None) that point at the
        start of one structure of the game's state, as pointer_locals decides for the function's own
        variables: the ones its signature makes C pointers. None for a function the board puts its own in
        place of, or that the runtime calls with other than its parameters."""
        if memory.STATE is None or self.emitter.names.get(self.entry) in self.emitter.replaced \
                or self.emitter.second_entries.get(self.entry) or self.entry in self.emitter.needs_return_address:
            return {}, None
        kinds = self.pointer_locals(with_params=True)
        params = {}
        for value in self.params:
            if value[0] != "r":
                continue
            name = self.vars.entry_name(value[1])
            if name is not None and name == self.emitter.param_name(self.entry, value) and name in kinds:
                params[value[1]] = kinds[name]
                entering = self.entry_offsets().get(name)
                if memory.STATE_ENTRY_OFFSETS and memory.STATE_WALK_RECORDS and entering is not None \
                        and entering[0] == kinds[name] and name in getattr(self, "signature_walks", ()):
                    self.emitter.param_offsets.setdefault(self.entry, {})[value[1]] = entering[1]
        result = None
        if self.returned is not None and self.returned[0] == "r":
            found = set()
            writing = self.current
            for block in self.function.blocks.values():
                if isinstance(block.end, ir.Return):
                    self.current = block.end
                    kind = kinds.get(self.register_value(self.returned[1]))
                    if kind is None and memory.HANDBACK_RETURNS:    # (a handback line's pointer returned, step 9 t9c)
                        kind = handback_returns.kind(self, self.returned[1], self.register_value(self.returned[1]))
                    found.add(kind)
                    if memory.STATE_ENTRY_OFFSETS and memory.STATE_WALK_RECORDS and self.walk_offset(self.returned[1]):
                        found.add(None)    # (a place inside a record: no pointer to one)
                elif isinstance(block.end, ir.TailCall):
                    # (what another function hands back: its own type; a handback line's pointer, of its kind)
                    self.current = block.end
                    handed = self.handed_struct(block.end, self.returned[1])
                    if handed is None and memory.HANDBACK_RETURNS:    # (one the callee leaves alone, step 9 t9c)
                        handed = handback_returns.passed(self, block.end, self.returned[1])
                    found.add(handed if handed in memory.array_kinds() else None)
            self.current = writing
            if len(found) == 1:
                result = found.pop()
        return params, result

    def retype(self):
        """The pointers again, once the emitter knows which parameters are (Emitter.param_structs)."""
        self.local_pointers = self.pointer_locals()
        draw_calls.typed(self)    # (the image records' variables: memory.DRAW_CALLS)
        self.pointer_names = self.typed_bases()
        self.pointer_names |= {self.vars.entry_name(index) for index in self.emitter.param_pointers.get(self.entry, ())
                               if self.vars.entry_live(index)}

    def struct_kin_locals(self, definitions, pointed):
        """memory.ROM_STRUCT_KIN: {name: S} of the variables every definition of which leaves pointing at the
        start of S, a structure of the state's (pointers.py's notes, 'pointed'), and that a call hands to a
        parameter that takes K, a record of the program ROM's S is kin of (pointer_argument casts it)."""
        kin_of = {other: kind for kind, others in memory.ROM_STRUCT_KIN.items() for other in others}
        candidates = {}
        for name, places in pointed.items():
            if not places or len(places) != len(definitions.get(name, ())):
                continue
            places = {self.state_place(place) if place is not None else None for place in places}
            if len(places) != 1 or None in places:
                continue
            place = places.pop()
            if place[1] == 0 and place[0] in kin_of:
                candidates[name] = place[0]
        handed = set()
        writing = self.current
        for block in self.function.blocks.values():
            for statement in block.statements + ([block.end] if block.end is not None else []):
                if not isinstance(statement, (ir.Call, ir.TailCall)) or statement.target is None:
                    continue
                target = self.emitter.resolve(statement.target & 0xFFFFFF, getattr(statement, "entry", None))[0]
                self.current = statement
                for value in self.emitter.by_value(target):
                    wanted = self.emitter.param_structs.get(target, {}).get(value[1]) if value[0] == "r" else None
                    name = self.implicit_value(value[1]) if wanted is not None else None
                    if name in candidates and kin_of[candidates[name]] == wanted:
                        handed.add(name)
        self.current = writing
        return {name: kind for name, kind in candidates.items() if name in handed}

    def pointer_argument(self, name, struct):
        """C for the pointer to a 'struct' a callee takes, where this function holds 'name': the pointer
        itself, one of another structure's to the same place, the pointer for an address."""
        held = self.local_pointers.get(name)
        if held is None and name in {self.emitter.context_name(index) for index in self.context}:
            held = next((self.kept_pointer(index) for index in self.context
                         if self.emitter.context_name(index) == name), None)
        if held == struct or held in memory.ROM_KIN.get(struct, ()) or held in pointers.ANY_KINDS.get(struct, ()) \
                or struct in pointers.ANY_KINDS.get(held, ()):
            return name
        if held is not None:
            return f"({self.emitter.pointer_ctype(struct)}){name}"
        return f"{self.pointer_from(struct)}({name})"

    def link_table_of(self, text):
        """The table of links (memory.ROM_LINK_TABLES) 'text', the C of a read, reads an element of, NAME[i]
        (NAME where it is read whole), or a part of one (TABLE16(NAME, i), AS16(NAME[i])); None for any other
        read, one through an element's pointer too (NAME[i]->member, NAME[i][j])."""
        if not self.emitter.link_tables:
            return None
        found = re.match(r"(?:[A-Z]+[0-9]+S?[(])?([A-Za-z_][A-Za-z_0-9]*)", text)
        if found is None or found.group(1) not in self.emitter.link_tables:
            return None
        rest, depth = text[found.end():], 0
        for index, char in enumerate(rest):
            depth += (char == "[") - (char == "]")
            if depth == 0:
                if char == "]" and rest[index + 1:index + 2] in ("[", "-"):
                    return None
                break
        return found.group(1)

    def records_after_value(self, value, state):
        """The kind of the records that follow the record a kept pointer points at (RECORD_ARRAYS: the member of a
        kind the loader makes native, memory.ROM_LINK_RECORDS), where 'value' is that pointer plus its record's size
        and 'state' pointers.py's note of where the registers point before (road_palettes + 4 is
        road_palettes->fades, a palette_fade_list); None for any other value."""
        node = value
        while isinstance(node, ir.Op) and node.name in ("zext", "fits") and node.bits >= 32:
            node = node.args[0]
        if not self.emitter.link_records or not state or not isinstance(node, ir.Op) or node.name != "add" \
                or not isinstance(node.args[0], ir.Reg) or not isinstance(node.args[1], ir.Const):
            return None
        held = state.get(node.args[0].index)
        if held is None or held[0] not in self.emitter.link_records or held[1] != 0:
            return None
        following = pointers.RECORD_ARRAYS.get((held[0], pointers.STRUCTS[held[0]]))
        if following is None or node.args[1].value != pointers.STRUCTS[held[0]]:
            return None
        return following[1]

    def link_element(self, node):
        """(C, structure) of the pointer 'node' reads when it is a whole element of a table of links
        (memory.ROM_LINK_TABLES): (sprite_palettes[current_object->palette], sprite_palette_words); else None."""
        while isinstance(node, ir.Op) and node.name in ("zext", "fits") and node.bits >= 32:
            node = node.args[0]
        if self.emitter.rom_flags and isinstance(node, ir.Op):
            link = self.flags_link(node)
            if link is not None:
                return link
        if self.emitter.link_records and isinstance(node, ir.Op):
            return self.word_link(node)
        if not (self.emitter.link_tables or self.emitter.link_records or self.emitter.rom_flags) \
                or not isinstance(node, ir.Load) or node.bits != pointers.POINTER_BITS:
            return None
        member = self.link_member(node)
        if member is not None:
            return member
        if not self.emitter.link_tables:
            return None
        walked = self.link_walked(node)
        if walked is not None:
            return walked
        place = self.memory(node.address, node.bits, id(node))
        name = self.link_table_of(place[0]) if place is not None else None
        if name is None or not place[0].startswith(name):
            return None    # (a part of one, which nothing may read)
        return place[0], self.emitter.link_tables[name]

    def link_walked(self, load):
        """(C, structure) of the pointer the 32-bit 'load' reads through a pointer that walks a table of links
        (Emitter.link_elements): (stage_course[0], course_entry); else None."""
        field = self.fields.get(id(load)) if self.emitter.link_elements else None
        if field is None or field[0] not in self.emitter.link_elements or load.bits != pointers.POINTER_BITS:
            return None
        held = self.kept_node(field[2])
        if held is None or held[1] != field[0]:
            return None
        place = self.memory(load.address, load.bits, id(load))
        return (place[0], self.emitter.link_elements[field[0]]) if place is not None else None

    def flags_field(self, load):
        """((struct, member), C of the bits beside the link, C of the link's pointer, C of the pointer to the record) of
        the record of a queue's (memory.ROM_FLAGS) the 32-bit access 'load' (a read or a store) reaches; None for any
        other."""
        if not self.emitter.rom_flags or load.bits != 32:
            return None
        place = self.memory(load.address, load.bits, id(load))
        field = self.rom_field(place[0]) if place is not None else None
        struct = (self.fields.get(id(load)) or (None,))[0]
        found = self.emitter.rom_flags.get((struct, field[2])) if field is not None and field[1] is None else None
        if found is None:
            return None
        return (struct, field[2]), self.rom_host(field[0], None, found[0]), \
            self.rom_host(field[0], None, field[2]), field[0]

    def flags_load(self, load):
        """(C, kind) of the bits beside a queue's link that 'load' reads with it: the number's place, and the kind the
        link leads to. Stops the decompile unless the value read is a temporary every use of which is the link (its
        other bits: flags_link) or those bits; None for any other read."""
        found = self.flags_field(load)
        if found is None:
            return None
        bits = self.emitter.rom_flags[found[0]][1]
        kind = pointers.link_kind(pointers.TARGETS[(found[0][0], next(
            f[2] for f in self.emitter.record_fields if (f[0], f[1]) == found[0]))][0])[0]
        for block in self.function.blocks.values():
            statements = block.statements + ([block.end] if block.end is not None else [])
            for number, statement in enumerate(statements):
                if not isinstance(statement, ir.SetTemp) or statement.value is not load:
                    continue
                for other in statements:
                    for expression in ir.statement_expressions(other):
                        uses = sum(node == statement.temp for node in ir.walk(expression))
                        cut = [node for node in ir.walk(expression) if isinstance(node, ir.Op) and node.name == "and"
                               and node.args[0] == statement.temp and isinstance(node.args[1], ir.Const)]
                        if uses != len(cut) or any(node.args[1].value not in (bits, ~bits & 0xFFFFFFFF) for node in cut):
                            raise SystemExit(f"ROM_FLAGS: {self.function.name}: {found[1]} read with its link, and "
                                             "neither is cut out of it")
                # (the link is the pointer's, read where the original cuts it out: nothing may move the base before)
                bases = {node.index for node in ir.walk(load.address) if isinstance(node, ir.Reg)}
                link = next((each for each, other in enumerate(statements) if each > number and any(
                    node == ir.op("and", (statement.temp, ir.Const(~bits & 0xFFFFFFFF, 32)), 32)
                    for expression in ir.statement_expressions(other) for node in ir.walk(expression))), number)
                if any(isinstance(other, (ir.Call, ir.Effect, ir.Store))
                       or bases & set(self.vars.statement_defs(other)) for other in statements[number + 1:link]):
                    raise SystemExit(f"ROM_FLAGS: {self.function.name}: {found[1]}'s link is cut out where its place may "
                                     "be another")
                return found[1], kind
        raise SystemExit(f"ROM_FLAGS: {self.function.name}: {found[1]} read into no temporary")

    def flags_link(self, node):
        """(C, kind) of the pointer 'node' is where it is the link cut out of a temporary that holds a queue's record's
        bits too (flags_load): (host_of(upload)->colour_record, palette_record); None for any other value."""
        if not (isinstance(node, ir.Op) and node.name == "and" and isinstance(node.args[0], ir.Temp)
                and isinstance(node.args[1], ir.Const)):
            return None
        for block in self.function.blocks.values():
            for statement in block.statements:
                if isinstance(statement, ir.SetTemp) and statement.temp == node.args[0] \
                        and isinstance(statement.value, ir.Load):
                    found = self.flags_field(statement.value)
                    if found is not None and node.args[1].value == ~self.emitter.rom_flags[found[0]][1] & 0xFFFFFFFF:
                        return found[2], self.flags_load(statement.value)[1]
        return None

    def flags_store(self, statement):
        """The C of a store of a link and the bits beside it into a queue's record (memory.ROM_FLAGS),
        host_set_palette_upload(record, link, bits); None for any other store. Stops the decompile where the value is not
        a pointer the C keeps of the field's kind put together with a number."""
        found = self.flags_field(statement)
        if found is None:
            place = self.queue_place(statement.address)
            if place is None:
                return None
            # (by its number from the place before the array: the count's, which counts this record too)
            struct, text = place
            member = next(f[1] for f in self.emitter.record_fields if f[0] == struct)
            if (struct, member) not in self.emitter.rom_flags or statement.bits != 32:
                raise SystemExit(f"ROM_QUEUES: {self.function.name}: {text} written by its address")
            found = (struct, member), f"{text}.{member}", None, f"&{text}"
        value = statement.value
        for link, number in (value.args, value.args[::-1]) if isinstance(value, ir.Op) and value.name == "or" else ():
            held = self.kept_node(link)
            if held is not None and held[1] == pointers.link_kind(pointers.TARGETS[(found[0][0], next(
                    f[2] for f in self.emitter.record_fields if (f[0], f[1]) == found[0]))][0])[0]:
                return [f"host_set_{found[0][0]}({found[3]}, {held[0]}, {self.stored(number, 32)});"]
        raise SystemExit(f"ROM_FLAGS: {self.function.name}: {found[1]} = {self.printer.any(value).text}: no pointer the C "
                         "keeps and its bits")

    def queue_place(self, address):
        """(structure, C) of the record of the state's array of a structure of memory.ROM_QUEUES that 'address', which
        pointers.py knows as no field, is the start of: a pointer the C keeps to the structure that holds the array, a
        number of records, and a distance that is the array's start or one record before it
        (upload_queue->palette_uploads[upload_count - 1u]); None for any other address."""
        terms, offset = [], 0

        def gather(part):
            nonlocal offset
            if isinstance(part, ir.Op) and part.name == "add" and part.bits == pointers.POINTER_BITS:
                gather(part.args[0])
                gather(part.args[1])
            elif isinstance(part, ir.Const):
                offset += part.value - (1 << 32 if part.value >= 0x80000000 else 0)
            else:
                terms.append(part)
        gather(address)
        held = [(term, self.kept_node(term)) for term in terms if self.kept_node(term) is not None]
        if len(held) != 1 or len(terms) != 2:
            return None
        term, (name, own) = held[0]
        if name in self.walks:
            offset += self.walk_offset(term.index)
        for struct in sorted(memory.ROM_QUEUES):
            size = pointers.STRUCTS[struct]
            count = pointers.scaled_count(next(other for other in terms if other is not term), size)
            for start, (member, inner, _count) in self.emitter.layouts.nested.get(own, {}).items():
                if inner != struct or count is None or offset not in (start, start - size):
                    continue
                if offset != start:
                    count = ir.op("sub", (count, ir.Const(1, count.bits)), count.bits)
                return struct, f"{name}->{member}[{self.record_number(count)}]"
        return None

    def queue_record(self, node, struct, shift):
        """C for the pointer to a record of the state's array of a 'struct' of memory.ROM_QUEUES by its number, in a
        structure a pointer the C keeps points at: &screen->unpack_queue[unpack_write_place]; None for any other."""
        if struct not in memory.ROM_QUEUES:
            return None
        terms, offset = [], shift

        def gather(part):
            nonlocal offset
            if isinstance(part, ir.Op) and part.name == "add" and part.bits == pointers.POINTER_BITS:
                gather(part.args[0])
                gather(part.args[1])
            elif isinstance(part, ir.Const):
                offset += part.value - (1 << 32 if part.value >= 0x80000000 else 0)
            else:
                terms.append(part)
        gather(node)
        held = [(term, self.kept_node(term)) for term in terms if self.kept_node(term) is not None]
        if len(held) != 1 or held[0][1][0] in self.walks:
            return None
        term, (name, own) = held[0]
        inside = self.emitter.layouts.member_at(own, offset, struct) if own in pointers.STRUCTS else None
        counts = [pointers.scaled_count(other, pointers.STRUCTS[struct]) for other in terms if other is not term]
        if inside is None or not inside.endswith("[0]") or len(counts) != 1 or counts[0] is None:
            return None
        # (a number known to be small needs no cast: an index cannot be a wrapped address)
        number = self.printer.any(counts[0]).text if self.largest(counts[0]) is not None \
            else self.record_number(counts[0])
        return f"&{name}->{inside[:-3]}[{number}]"

    def word_members(self, kind):
        """(the link's member, the kind it leads to, the member of the byte on top) of a native record that is one
        32-bit value, a 24-bit link with a byte on top (symbols.txt's top lines); None for any other kind."""
        members = self.emitter.link_records.get(kind, ())
        link = next((member for member in members if member[2] == "word"), None)
        if link is None:
            return None
        return link[0], link[3], next(member[0] for member in members if member[2] == "top" and member[1] == link[1])

    def word_record(self, load):
        """(C, structure) of the pointer to the record whose 24-bit link and the byte on top of it the 32-bit 'load'
        reads together: (&radio_songs[song_number], radio_song); None for any other read."""
        while isinstance(load, ir.Op) and load.name in ("zext", "fits") and load.bits >= 32:
            load = load.args[0]
        field = self.fields.get(id(load)) if self.emitter.link_records and isinstance(load, ir.Load) else None
        if field is None or field[0] not in self.emitter.link_records or load.bits != 32:
            return None
        name = next((member for member, offset, what, _detail, _count in self.emitter.link_records[field[0]]
                     if what == "word" and offset == field[1]), None)
        place = self.memory(load.address, load.bits, id(load)) if name is not None else None
        if place is None:
            return None
        for joint, address in (("->", ""), (".", "&")):
            if place[0].endswith(joint + name):
                return address + place[0][:-len(joint + name)], field[0]
        raise SystemExit(f"ROM_LINK_RECORDS: {self.function.name}: {place[0]} names no member {name}")

    def word_kept(self, node):
        """(the variable, its kind) when 'node' reads a register every definition of which that reaches there is such
        a read (word_record): the C's variable is the pointer to the record; None for anything else."""
        if not self.emitter.link_records or not isinstance(node, ir.Reg) or not hasattr(self, "vars"):
            return None
        kinds = set()
        for definition in self.vars.uses.get(id(node), ()):
            statement = self.vars.statement_of(definition[1]) if definition[0] == "def" else None
            found = self.word_record(statement.value) if isinstance(statement, ir.SetReg) else None
            kinds.add(found[1] if found is not None else None)
        kind = kinds.pop() if len(kinds) == 1 else None
        name = self.vars.use_name(node) if kind is not None else None
        if name is None:
            return None
        if getattr(self, "printing", False) and self.local_pointers.get(name) != kind:
            raise SystemExit(f"ROM_LINK_RECORDS: {self.function.name}: {name}, a link with a byte on top, is no pointer "
                             "to its record")
        return name, kind

    def word_link(self, node):
        """(C, structure) of the pointer 'node' is when it is the link of such a record, the low 24 bits of the value
        read whole: (song_entry->title, song_title_record); None for any other value."""
        if not (isinstance(node, ir.Op) and node.name == "and" and node.args[1] == ir.Const(0xFFFFFF, 32)):
            return None
        found = self.word_kept(node.args[0])
        if found is None and memory.WORD_RECORD_READS:
            found = word_reads.loaded(self, node.args[0])    # (the value read where it is taken apart: step 9 v9j)
        if found is None:
            return None
        link, kind, _top = self.word_members(found[1])
        return f"{found[0]}->{link}", kind

    def word_top(self, node):
        """C for the byte on top of such a value, the low byte of the value with its bytes the other way round:
        song_entry->sound; None for any other value."""
        while isinstance(node, ir.Op) and node.name in ("zext", "fits", "trunc"):
            node = node.args[0]
        found = self.word_kept(node.args[0]) if isinstance(node, ir.Op) and node.name == "helper:byte_swap" else None
        return f"{found[0]}->{self.word_members(found[1])[2]}" if found is not None else None

    def refuse_cut_links(self):
        """Stops the decompile where the function takes a whole link the loader made a pointer of (a table's, a native
        record's) apart: its low 24 bits, or its bytes the other way round. It holds a byte on top, which the pointer
        (NULL there) does not have, and no top line says so."""
        if not (self.emitter.link_tables or self.emitter.link_records):
            return
        writing = self.current
        for block in self.function.blocks.values():
            for statement in block.statements + ([block.end] if block.end is not None else []):
                self.current = statement
                for expression in ir.statement_expressions(statement):
                    for node in ir.walk(expression):
                        if not isinstance(node, ir.Op) or node.name != "helper:byte_swap" and not (
                                node.name == "and" and node.args[1] == ir.Const(0xFFFFFF, 32)):
                            continue
                        values = [node.args[0]]
                        if isinstance(values[0], ir.Reg):
                            found = [self.vars.statement_of(definition[1]) if definition[0] == "def" else None
                                     for definition in self.vars.uses.get(id(values[0]), ())]
                            values = [each.value for each in found if isinstance(each, ir.SetReg)]
                        for value in values:
                            link = self.link_element(value)
                            if link is not None:
                                raise SystemExit(f"ROM_LINK_RECORDS: {self.function.name}: {link[0]}, a whole link, taken "
                                                 "apart: no top line says it has a byte on top")
        self.current = writing

    def link_value_kind(self, node):
        """The kind of the program's data the value 'node' is a link to: a whole element of a table of links or a
        native record's link member (link_element), or one of those plus its record's size, the records that
        follow the record (RECORD_ARRAYS: frames[frame] + 2 is the frame's pieces); None for any other value."""
        word = self.word_record(node)
        if word is not None:
            return word[1]    # (a link with a byte on top, read together: the C has the record they are in)
        found = self.link_element(node)
        if found is not None:
            return found[1] if not self.mixed_link(node) else None
        while isinstance(node, ir.Op) and node.name in ("zext", "fits") and node.bits >= 32:
            node = node.args[0]
        if isinstance(node, ir.Op) and node.name == "add" and isinstance(node.args[1], ir.Const):
            # (a mixed link too: moved on by its record's size, the entry is a link, the pointer)
            found = self.link_element(node.args[0])
            following = pointers.RECORD_ARRAYS.get((found[1], pointers.STRUCTS.get(found[1], 0))) if found else None
            if following is not None and node.args[1].value == pointers.STRUCTS[found[1]]:
                return following[1]
        return None

    def link_crossing(self, node):
        """C of the pointer to the records that follow the record a link leads to, where 'node' is the link plus the
        record's size (RECORD_ARRAYS: frames[frame] + 2 is frames[frame]->pieces); None for any other value."""
        while isinstance(node, ir.Op) and node.name in ("zext", "fits") and node.bits >= 32:
            node = node.args[0]
        if not (isinstance(node, ir.Op) and node.name == "add" and isinstance(node.args[1], ir.Const)):
            return None
        found = self.link_element(node.args[0])
        following = pointers.RECORD_ARRAYS.get((found[1], pointers.STRUCTS.get(found[1], 0))) if found else None
        if following is None or node.args[1].value != pointers.STRUCTS[found[1]]:
            return None
        return self.pointer_value(node, following[1])

    def mixed_link(self, node):
        """True when 'node' reads a link member that holds a number at other times (memory.ROM_LINK_MIXED): a
        variable read from it is a number unless the code reads fields through it (pointer_locals), so the closure
        does not type it."""
        while isinstance(node, ir.Op) and node.name in ("zext", "fits") and node.bits >= 32:
            node = node.args[0]
        found = self.link_record_member(node) if isinstance(node, ir.Load) else None
        return found is not None and (found[0], found[1]) in self.emitter.link_mixed \
            and found[0] not in memory.ROM_BACK_LISTS    # (there the variable is the pointer: link_not_negative)

    def back_link(self, node):
        """The read of a link, or how far back its walk goes (a record of ROM_LINK_MIXED and ROM_BACK_LISTS), that the
        register 'node' holds, the one definition that reaches it: (the statement, the kind); None for any other."""
        if not isinstance(node, ir.Reg) or not self.own_web(node) or not memory.ROM_BACK_LISTS:
            return None
        definitions = [self.vars.statement_of(each[1]) if each[0] == "def" else None
                       for each in self.vars.uses.get(id(node), ())]
        if len(definitions) != 1 or not isinstance(definitions[0], ir.SetReg):
            return None
        read = definitions[0].value
        found = self.link_record_member(read) if isinstance(read, ir.Load) else None
        if found is None or found[0] not in memory.ROM_BACK_LISTS \
                or (found[0], found[1]) not in self.emitter.link_mixed:
            return None
        return definitions[0], found[0]

    def moved_back_link(self, pointer, value, struct):
        """moved_back() where 'value' is such a link, read through 'pointer' just before it moved on by one: the
        count is the number beside the link of the record before (step - (0u - step[-1].bytes_back) / 4u)."""
        found, kept = self.back_link(value), self.kept_node(pointer) if pointer is not None else None
        if found is None or found[1] != struct or kept is None or kept[1] != struct \
                or not self.negative_here(value.index, 32):
            return None
        size = pointers.STRUCTS[struct]
        for block in self.function.blocks.values():
            if found[0] not in block.statements or not isinstance(found[0].value.address, ir.Reg) \
                    or found[0].value.address.index != pointer.index:
                continue
            after = [each for each in block.statements[block.statements.index(found[0]) + 1:]
                     if pointer.index in self.vars.statement_defs(each)]
            here = next((other for other in self.function.blocks.values() if self.current in other.statements), None)
            moved = here is None or any(pointer.index in self.vars.statement_defs(each)
                                        for each in here.statements[:here.statements.index(self.current)])
            if moved or len(after) != 1 or not isinstance(after[0], ir.SetReg) \
                    or after[0].value != ir.op("add", (ir.Reg(pointer.index), ir.Const(size, 32)), 32):
                return None
            number = next(number for (kind, _member), number in self.emitter.link_mixed.items() if kind == struct)
            return f"{kept[0]} - (0u - {kept[0]}[-1].{number}) / {size}u"
        return None

    def refuse_back_numbers(self):
        """Stops the decompile where the function reads such a link (back_link) as a number other than in the test of
        its sign, and where it moves its walk back."""
        for block in self.function.blocks.values():
            for statement in block.statements + ([block.end] if block.end is not None else []):
                for expression in ir.statement_expressions(statement):
                    for node in ir.walk(expression):
                        for number, arg in enumerate(node.args) if isinstance(node, ir.Op) else ():
                            if self.back_link(arg) is None or node.name in ("lt", "le") \
                                    and node.args[1 - number] == ir.Const(0, 32) and number == (node.name == "le"):
                                continue
                            self.current = statement
                            other = node.args[1 - number] if len(node.args) == 2 else None
                            if not (node is expression and node.name == "add" and isinstance(statement, ir.SetReg)
                                    and self.moved_back_link(other, arg, self.back_link(arg)[1]) is not None):
                                raise SystemExit(f"ROM_BACK_LISTS: {self.function.name}: {self.vars.use_name(arg)}, a "
                                                 "link, or how far back its walk goes, read as a number")

    def self_link(self, node):
        """(C, kind) of the pointer 'node' is where it is a record's place plus the halfword there, how far from it a
        self line's link leads (group->item_list); None for any other value."""
        if not (self.emitter.link_records and isinstance(node, ir.Op) and node.name == "add"):
            return None
        for place, distance in (node.args, node.args[::-1]):
            while isinstance(distance, ir.Op) and distance.name in ("zext", "fits"):
                distance = distance.args[0]
            base, offset = constant_parts(place)
            kept = self.kept_node(base) if isinstance(distance, ir.Load) and distance.bits == 16 else None
            field = self.fields.get(id(distance)) if kept is not None else None
            if field is None or kept[1] not in self.emitter.link_records or field[0] != kept[1] or field[2] != base:
                continue
            offset += self.walk_offset(base.index) if kept[0] in self.walks else 0
            found = next((member for member in self.emitter.link_records[kept[1]]
                          if member[2] == "self" and member[1] == offset == field[1]), None)
            if found is not None:
                return f"{kept[0]}->{found[0]}", found[3]
        return None

    def function_member(self, load):
        """True when the 32-bit 'load' reads a function's number the loader made from the address the program's data
        holds: a function member of a record of a kind memory.ROM_LINK_RECORDS names (a field with target code), or
        an element of a list of functions (an elements kind with target code, in ROM_LINK_RECORDS too)."""
        if not self.emitter.link_records or not isinstance(load, ir.Load) or load.bits != 32:
            return False
        field = self.fields.get(id(load))
        if field is None or field[0] not in self.emitter.link_records:
            return False
        return any(what == "function" and (name is None or field[1] == offset)
                   for name, offset, what, _detail, _count in self.emitter.link_records[field[0]])

    def function_definitions(self, value):
        """For 'value', what a switch or a computed call goes by: [whether each definition of it that reaches there
        is a read of a function's number out of the program's data (function_member)]; [] where 'value' is no
        register's read nor such a read itself."""
        node = value
        while isinstance(node, ir.Op) and node.name in ("zext", "fits", "trunc"):
            node = node.args[0]
        if isinstance(node, ir.Load):
            return [self.function_member(node)]
        if not isinstance(node, ir.Reg) or not hasattr(self, "vars"):
            return []
        found = []
        for definition in self.vars.uses.get(id(node), ()):
            statement = self.vars.statement_of(definition[1]) if definition[0] == "def" else None
            inner = statement.value if isinstance(statement, ir.SetReg) else None
            while isinstance(inner, ir.Op) and inner.name in ("zext", "fits", "trunc"):
                inner = inner.args[0]
            found.append(isinstance(inner, ir.Load) and self.function_member(inner))
        return found

    def index_switch_across(self, value, choices, holder=None):
        """(the index, {case address: [index numbers]}) for a switch, or a computed call 'holder', on 'value' among the
        code addresses 'choices', where 'value' is a register whose one definition that reaches here is a read of a
        table of code by an index (emit.switch_index) in the block before (draw_object reads its draw mode's routine,
        then tests the sprite list for room), and nothing between the read and the switch writes memory or a
        register the index reads, so the index is still what it was: the switch goes on the index. None otherwise, and
        without memory.INDEX_SWITCHES."""
        if not memory.INDEX_SWITCHES:
            return None
        node = value
        while isinstance(node, ir.Op) and node.name in ("zext", "fits", "trunc"):
            node = node.args[0]
        if not isinstance(node, ir.Reg) or not hasattr(self, "vars"):
            return None
        definitions = [definition for definition in self.vars.uses.get(id(node), ()) if definition[0] == "def"]
        if len(definitions) != 1 or len(self.vars.uses.get(id(node), ())) != 1:
            return None
        setting = self.vars.statement_of(definitions[0][1])
        if not isinstance(setting, ir.SetReg) or setting.index != node.index:
            return None
        found = switch_index(setting.value, choices, self.emitter.read32)
        if found is None or not isinstance(setting.value, ir.Load):
            return None
        index = found[0]
        registers = {inner.index for inner in ir.walk(index) if isinstance(inner, ir.Reg)}
        # (the way from the read to the switch: the rest of the read's block, then the switch's block up to it, the
        # read's block the switch's one way in; nothing on it writes memory or the index's registers)
        blocks = list(self.function.blocks.values())
        setting_block = next((block for block in blocks if setting in block.statements), None)
        # (the switch's block: the call's, or the block a jump through the value ends)
        using_block = next((block for block in blocks if holder is not None and holder in block.statements
                            or holder is None and isinstance(block.end, ir.Switch) and block.end.address is value), None)
        if setting_block is None or using_block is None:
            return None
        if setting_block is using_block:
            between = using_block.statements[using_block.statements.index(setting) + 1:]
        else:
            label = next(label for label, block in self.function.blocks.items() if block is using_block)
            ways_in = [block for block in blocks if label in block.successors()]
            if ways_in != [setting_block] or not isinstance(setting_block.end, (ir.Branch, ir.Goto)):
                return None
            between = setting_block.statements[setting_block.statements.index(setting) + 1:] + using_block.statements
        if holder in between:
            between = between[:between.index(holder)]
        for statement in between:
            if not isinstance(statement, (ir.SetReg, ir.SetTemp, ir.SetFlag, ir.SetStack)):
                return None    # (a store, a call, an effect: memory may change)
            if isinstance(statement, ir.SetReg) and statement.index in registers:
                return None
        return found

    def function_labels(self, value, choices):
        """{code address: its case label} for a switch (or a computed call) on 'value' among the code addresses
        'choices': the functions' names (FUNCTION_x, enum game_function) where 'value' is a function's number read
        out of the program's data (function_definitions), which the loader made from the address with
        function_number(); the addresses as numbers otherwise. A value that is a function's number by some of its
        definitions and a number by others stops the decompile, as does a function number that reaches code that
        is no function's start."""
        kinds = self.function_definitions(value)
        if not kinds or not any(kinds):
            return {choice: self.emitter.code_case(choice) for choice in choices}
        if not all(kinds):
            raise SystemExit(f"ROM_LINK_RECORDS: {self.function.name}: a switch on {self.expr(value)}, a function's "
                             "number by some of its definitions and a number by others")
        names = self.emitter.names
        missing = [choice for choice in choices if choice not in names]
        if missing:
            raise SystemExit(f"ROM_LINK_RECORDS: {self.function.name}: a switch on function numbers reaches code that "
                             "is no function's start: " + ", ".join(f"{choice:06X}" for choice in missing))
        self.emitter.function_switches.update(choices)
        return {choice: f"FUNCTION_{names[choice]}" for choice in choices}

    def link_record_member(self, load):
        """(kind, member name, what, the kind it leads to, count) of the member of a record of a kind the loader
        makes native records of (memory.ROM_LINK_RECORDS) that the 32-bit 'load' reads whole, by pointers.py's
        note of it; None for any other read."""
        field = self.fields.get(id(load))
        if field is None or field[0] not in self.emitter.link_records or load.bits != 32:
            return None
        for name, offset, what, detail, count in self.emitter.link_records[field[0]]:
            if what != "link" and (what != "object" or detail is not None):
                continue    # (the link an object takes, alone: one to data of any kind; beside a number, the number)
            if field[1] == offset or (count == 0 and field[1] > offset and (field[1] - offset) % 4 == 0):
                return field[0], name, what, detail, count
        return None

    def link_member(self, load):
        """(C, structure) of the pointer the 32-bit 'load' reads when it is a link member of a record of a kind the
        loader makes native records of (memory.ROM_LINK_RECORDS): (car_handling->steering, wheel_steering),
        (sprite_animation->frames[frame], sprite_frame); else None."""
        found = self.link_record_member(load)
        if found is None:
            return None
        place = self.memory(load.address, load.bits, id(load))
        return (place[0], found[3]) if place is not None else None

    def link_member_number(self, load, text):
        """The C of the number a link member that holds a number at other times (memory.ROM_LINK_MIXED) has, when
        the 32-bit 'load' reads it whole and 'text' is the C of the member: the same place by the number's name
        (frame_orders[frame] for frames[frame]); None for any other read."""
        found = self.link_record_member(load)
        number = self.emitter.link_mixed.get((found[0], found[1])) if found is not None else None
        if number is None:
            return None
        for joint in ("->", "."):
            start = text.rfind(f"{joint}{found[1]}")
            if start >= 0 and (text[start + len(joint) + len(found[1]):] + "[").startswith("["):
                return text[:start + len(joint)] + number + text[start + len(joint) + len(found[1]):]
        raise SystemExit(f"ROM_LINK_MIXED: {self.function.name}: {text} names no member {found[1]}")

    def link_moved(self, node, offset, struct):
        """C for a pointer to a 'struct' the sum 'node' and 'offset' bytes more give from an element of a table of
        links (link_element): the element plus the whole elements of its kind each term is, or the record a
        number of bytes into what it points at (record_at) where a term is not whole ones (pointers.
        RECORD_OFFSETS); None where 'node' has no such element."""
        terms = []

        def gather(part):
            nonlocal offset
            if isinstance(part, ir.Op) and part.name == "add" and part.bits == pointers.POINTER_BITS:
                gather(part.args[0])
                gather(part.args[1])
            elif isinstance(part, ir.Const):
                offset += part.value - (1 << 32 if part.value >= 0x80000000 else 0)
            else:
                terms.append(part)
        gather(node)
        links = [(term, self.link_element(term)) for term in terms]
        links = [(term, found) for term, found in links if found is not None]
        if not links:
            return None
        link, (text, held) = links[0]
        if held is None:
            # (a link to data of any kind, const void *: the pointer itself where it stands whole, which the C converts)
            if len(links) > 1 or offset or len(terms) != 1:
                raise SystemExit(f"ROM_LINK_RECORDS: {self.function.name}: {text}, a link to data of any kind, moved")
            return text
        size = pointers.STRUCTS[struct]
        following = pointers.RECORD_ARRAYS.get((held, pointers.STRUCTS.get(held, 0)))
        if len(links) == 1 and held != struct and following is not None and following[1] == struct \
                and offset == pointers.STRUCTS[held] and len(terms) == 1:
            return f"{text}->{following[0]}"    # (the records that follow the record: frames[frame]->pieces)
        if len(links) > 1 or held != struct:
            raise SystemExit(f"ROM_LINK_TABLES: {self.function.name}: {text}, a pointer to {held}, read as one to {struct}")
        others = [term for term in terms if term is not link]
        moved = self.emitter.link_moves(self, text, struct, others, offset) if self.emitter.link_moves else None
        if moved is not None:
            return moved    # (the Z80's: a link moved by a 16-bit number of elements, z80/links.py)
        counts = [pointers.scaled_count(term, size) for term in others]
        if None in counts and offset % size == 0:
            counted = self.byte_counts(others, struct)
            if counted is not None:
                return f"{text} + {counted}" + (f" + {offset // size}" if offset else "")
        if offset % size or None in counts:
            if offset or not pointers.RECORD_OFFSETS or not others:
                raise SystemExit(f"ROM_LINK_TABLES: {self.function.name}: {text} moved by what is no whole number of "
                                 f"{struct}")
            return self.record_bytes(text, others)
        records = offset // size
        text += f" + {records}" if records > 0 else f" - {-records}" if records < 0 else ""
        for count in counts:
            text += f" + {self.printer.wrap(self.printer.any(count), cprint.ADD)}"
        return text

    def rom_field(self, text):
        """(base, family, member, struct, bias) when text ends with ->{family}.{member} of a ROM field, or
        with ->{member} or .{member} of a structure's with no families (family None, base a pointer to the
        record: &screen->car for screen->car.handling); else None."""
        for family, member, offset, ctype, bias in self.emitter.rom_fields:
            suffix = f"->{family}.{member}"
            if text.endswith(suffix) and len(text) > len(suffix):
                base = text[:-len(suffix)]
                kind = pointers.link_kind(pointers.SCOPED_TARGETS[(pointers.OBJECT, family, offset)][0])
                return base, family, member, kind[0], kind[1]
        for struct, member, offset, ctype, bias in self.emitter.record_fields:
            number = self.emitter.rom_mixed.get((struct, member))
            for joint in ("->", "."):
                for name in (member, number) if number is not None else (member,):
                    suffix = f"{joint}{name}"
                    if text.endswith(suffix) and len(text) > len(suffix):
                        base = text[:-len(suffix)]
                        kind = pointers.link_kind(pointers.TARGETS[(struct, offset)][0])
                        return (base if joint == "->" else f"&{base}"), None, member, kind[0], kind[1]
        if self.emitter.global_fields and text.startswith(f"{memory.STATE}->"):
            name = self.emitter.global_place_names.get(text[len(memory.STATE) + 2:])
            found = next((f for f in self.emitter.global_fields if f[0] == name), None)
            if found is not None:
                return memory.HOST, GLOBAL_FIELD, name, found[4], found[3]
        return None

    def mixed_board_access(self, node):
        """(the C of the host's pointer, its kind) for a read or a store of a variable's number that holds a link or a
        pointer into an array of the board's areas (Emitter.mixed_links), by its address; None for any other."""
        if not self.emitter.mixed_links or not isinstance(node, (ir.Load, ir.Store)) \
                or not isinstance(node.address, ir.Const) or node.bits != pointers.POINTER_BITS:
            return None
        found = self.emitter.mixed_link_addresses.get(node.address.value & 0xFFFFFF)
        return (f"{memory.HOST}->{found[0]}", found[1]) if found is not None else None

    def mixed_board_link(self, text):
        """(the C of the host's pointer, its kind) for the number of a variable that holds a link or a pointer into an
        array of the board's areas (Emitter.mixed_links) when 'text' names its place; None for any other place."""
        if not self.emitter.mixed_links:
            return None
        field = self.rom_field(text)
        if field is None or field[1] is not GLOBAL_FIELD:
            return None
        found = self.emitter.mixed_links.get(("global", field[2]))
        return (f"{memory.HOST}->{found[0]}", found[1]) if found is not None else None

    def mixed_number(self, text):
        """The C of the number a field that holds a link or a number (memory.ROM_MIXED) has when 'text' names
        its place, or None for any other place."""
        field = self.rom_field(text)
        if field is None or not self.emitter.rom_mixed:
            return None
        base, family, member = field[:3]
        if family is GLOBAL_FIELD:
            number = self.emitter.rom_mixed.get(("global", member))
            return f"{memory.STATE}->{number}" if number is not None else None
        if family is not None:
            # (an object family's field, memory.STATE_LOW_MIXED: the number's name in place of the field's)
            number = self.emitter.rom_mixed.get((f"object.{family}", member)) if isinstance(family, str) else None
            return text[:-len(member)] + number if number is not None and text.endswith(member) else None
        # (a record's: its member's name is no other structure's, ROM_FIELDS checks)
        number = next((self.emitter.rom_mixed.get((f[0], f[1])) for f in self.emitter.record_fields if f[1] == member),
                      None)
        if number is None:
            return None
        for name in (number, member):
            if text.endswith(name):
                return text[:-len(name)] + number
        return None

    def mixed_load_number(self, node):
        """The C of the number of a field that holds a link or a number (memory.ROM_MIXED) when 'node' reads
        it whole, or a variable every definition of which is such a read of one place; else None."""
        while isinstance(node, ir.Op) and node.name in ("zext", "fits") and node.bits >= 32:
            node = node.args[0]
        if not self.emitter.rom_mixed:
            return None
        if isinstance(node, ir.Load) and (node.bits == 32 or node.bits == 16 and memory.STATE_LOW_MIXED):
            place = self.memory(node.address, node.bits, id(node))
            return self.mixed_number(place[0]) if place is not None else None
        if not isinstance(node, ir.Reg):
            return None
        name = self.vars.use_name(node)
        found = set()
        writing = self.current
        for block in self.function.blocks.values():
            for statement in block.statements:
                if isinstance(statement, ir.SetReg) and self.vars.def_name(statement, statement.index) == name:
                    self.current = statement
                    value = statement.value
                    while isinstance(value, ir.Op) and value.name in ("zext", "fits") and value.bits >= 32:
                        value = value.args[0]
                    place = self.memory(value.address, value.bits, id(value)) \
                        if isinstance(value, ir.Load) and value.bits == 32 else None
                    found.add(self.mixed_number(place[0]) if place is not None else None)
        self.current = writing
        return found.pop() if len(found) == 1 and None not in found else None

    def state_setter(self, assigned, parts):
        """memory.STATE_OBJECT_SETTERS: host_set_MEMBER(object, pointer) for 'assigned', the store of a pointer's
        address (address_of(P), the whole value) into a member of struct object the profile names, which a sync
        follows (object_store_sync); None for any other store."""
        base_text, _arrow, member = parts
        prefix, ending = f"{base_text}->{member} = address_of(", ");"
        if member not in memory.STATE_OBJECT_SETTERS or not assigned.startswith(prefix) \
                or not assigned.endswith(ending):
            return None
        pointer = assigned[len(prefix):-len(ending)]
        depth = 0
        for character in pointer:
            depth += {"(": 1, ")": -1}.get(character, 0)
            if depth < 0:
                return None    # (address_of's parenthesis closes before the store's end: more than one value)
        if depth:
            return None
        self.emitter.state_setters.add(member)
        return f"host_set_{member}({base_text}, {pointer});"

    def object_store_sync(self, statement, field, base_text, place):
        """The sync after a store into an object's bytes (not through a ROM field's own name) that covers a slot
        of some family's ROM field: object_sync_field(base, &place), which makes that one slot of the host part
        again from the bytes, by the object's live family; None when there is nothing to make again: no
        family holds a ROM field there, or the object's family is known (the function's own object, or the
        family of the handler it gives it) and holds none there. A store of the known family's own ROM field
        under another name (the field written as a number) and one of fewer bytes than the field into an
        object of no known family (the bytes it leaves are the frame start's, not the host part's) are refused.
        Each store not synced is noted (Emitter.unsynced_stores) for write_c, which checks it against the family
        the projection gives the handlers whose closure the function is in."""
        offset = field[1]
        size = statement.bits // 8
        if "[" in place[len(base_text):]:
            # (an element of an array by an index: anywhere in the array, up to the next field)
            later = [start for start in self.emitter.layouts.names[pointers.OBJECT] if start > offset]
            for scoped in self.emitter.layouts.scoped.get(pointers.OBJECT, {}).values():
                later += [start for start in scoped if start > offset]
            size = max(size, (min(later) if later else 0x100) - offset)
        covered = [rom for rom in self.emitter.rom_fields if offset < rom[2] + 4 and offset + size > rom[2]]
        if not covered:
            return None
        family = self.field_family(field, statement)
        own = isinstance(field[2], ir.Reg) and field[2].index in self.own.get(id(statement), frozenset())
        if family is not None:
            held = [rom for rom in covered if rom[0] == family]
            if not held:
                self.emitter.unsynced_stores.setdefault(self.function.entry, []).append(
                    (place, offset, size, own))
                return None
            raise SystemExit(f"ROM_FIELDS: {self.function.name}: {place} writes {family}.{held[0][1]} "
                             f"(offset {held[0][2]:X}) as a number")
        partial = "[" in place[len(base_text):] or any(offset > rom[2] or offset + size < rom[2] + 4
                                                        for rom in covered)
        if own and partial:
            # (the function's own object, of a family the emitter does not know: rev_meter_update's palette over
            # palette_cycle's list. No sync can make a slot from part of its bytes, so it is left to write_c's
            # guard, which refuses it when a handler whose closure the function is in is projected as a family
            # that holds a ROM field there)
            self.emitter.unsynced_stores.setdefault(self.function.entry, []).append((place, offset, size, own))
            return None
        if "[" in place[len(base_text):]:
            raise SystemExit(f"ROM_FIELDS: {self.function.name}: {place} writes an array over a ROM field "
                             f"(offset {covered[0][2]:X}) in an object of no known family")
        # (a store of part of a slot, too: the slot is made again from the bytes by the family the object has
        # then, which holds no ROM field there in a program that writes no half link (road_object_stream_start_
        # object's position before the handler it gives the new object; a half link would stop rom_place))
        return f"object_sync_field({base_text}, &{place});"

    @staticmethod
    def rom_host(base, family, member):
        """The C of a ROM field's pointer in its record's host part (a variable's: HOST->NAME)."""
        if family is GLOBAL_FIELD:
            return f"{base}->{member}"
        return f"host_of({base})->{family}.{member}" if family is not None else f"host_of({base})->{member}"

    def pointer_from(self, struct):
        """The runtime's function that gives a pointer to a 'struct' for an address: rom_pointer for the
        program ROM's records (read in place), pointer_to for the rest. None for a kind the loader makes
        native records of (memory.ROM_LINK_RECORDS): no view is made from a number."""
        if struct in self.emitter.link_records and host_records.pointer_allowed(self, struct):
            return "pointer_to"    # (an object's own record, handed: host_records.rewrite, step 9 v9k)
        if struct in self.emitter.link_records:
            origin = getattr(self.current, "origin", None)
            where = f" (at {origin:06X})" if origin is not None else ""
            raise SystemExit(f"ROM_LINK_RECORDS: {self.function.name}: a pointer to {struct} made from a number{where}")
        if memory.STATE_PAGED_WALKS and pointers.paged((struct, 0)):
            return "record_in_page"
        return "rom_pointer" if struct in pointers.ROM_STRUCTS else "pointer_to"

    def converted(self, text, held, wanted):
        """'text', a value of a callee's that is a pointer to 'held' (None: a number), as a pointer to
        'wanted' (None: the address the original holds)."""
        if held == wanted:
            return text
        if wanted == NEXT_RECORD:
            if held not in pointers.ROM_STRUCTS:
                raise SystemExit(f"ROM_NEXT_RECORDS: {self.function.name}: {text}, no pointer into the program ROM, "
                                 "handed back")
            return text
        if held == NEXT_RECORD:
            # (a native record's too where the loader lays them out one after another as the data has them,
            # memory.CLOSED_RECORDS: past one's values is the next)
            if wanted not in pointers.ROM_STRUCTS \
                    or wanted in self.emitter.link_records and wanted not in memory.CLOSED_RECORDS:
                raise SystemExit(f"ROM_NEXT_RECORDS: {self.function.name}: {text} taken as {wanted or 'a number'}")
            return text    # (const void *, which the caller's pointer takes)
        if wanted is None:
            return f"address_of({text})"
        if held is None:
            return f"{self.pointer_from(wanted)}({text})"
        return f"({self.emitter.pointer_ctype(wanted)}){text}"

    def array_link(self, node, struct):
        """C for a pointer to a value of an array of the board's areas (memory.array_kinds) where the original
        moves a pointer into the array to another place of its 64 KB page by writing a constant low half
        ((cell & 0xFFFF0000) | 0xF6B8: LINKED): the value at that address (&video->text_layer[TEXT_CELL(28, 13)]);
        or a low half the code works out, the program's data's link into the array cut to its page, put to that pointer
        or to the page's constant high half (LINKED(cell, output->cell), 0x310000 | cursor_cells[cursor]): the value
        ARRAY_LINK gives (ARRAY_LINK(video->text_layer, output->cell)). None for any other value, and for an array
        that crosses a page."""
        if struct not in memory.array_kinds() or not isinstance(node, ir.Op) or node.name != "or" or node.bits != 32:
            return None
        arrays = [(start, member) for start, member, kind, count in memory.board_arrays()
                  if kind == struct and start >> 16 == (start + memory.element_bytes(kind) * count - 1) >> 16]
        if len(arrays) != 1:
            return None
        start, member = arrays[0]
        def masked(part):
            return isinstance(part, ir.Op) and part.name == "and" and part.args[1] == ir.Const(0xFFFF0000, 32)

        high, low = node.args
        if masked(low) or isinstance(low, ir.Const) and not masked(high):
            high, low = low, high    # (the pointer's high half, or the page's constant one, first)
        if isinstance(high, ir.Const):
            # (the page's high half, constant: a low half the code works out)
            if high.value != start & 0xFFFF0000 or isinstance(low, ir.Const):
                return None
        else:
            if not isinstance(high, ir.Op) or high.name != "and" or high.args[1] != ir.Const(0xFFFF0000, 32):
                return None
            kept = self.kept_node(high.args[0])
            if kept is None or kept[1] != struct:
                return None
        bare = low
        while isinstance(bare, ir.Op) and bare.name in ("zext", "fits"):
            bare = bare.args[0]
        if isinstance(bare, ir.Load) and bare.bits == 16 and self.emitter.board_link_tables:
            # (a link of a table the loader makes pointers of, memory.BOARD_LINK_TABLES: its pointer)
            place = self.memory(bare.address, bare.bits, id(bare))
            name = re.match(r"[A-Za-z_]\w*", place[0]) if place is not None else None
            if name is not None and self.emitter.board_link_tables.get(name.group(0)) == member \
                    and re.fullmatch(r"\w+(\[[^][]*(\[[^][]*\][^][]*)*\])?", place[0]):
                self.emitter.board_links_used.add(name.group(0))
                return place[0]
        walked = self.board_link_walked(bare, struct)
        if walked is not None:
            return walked
        held = self.board_member(self.board_member_kept(bare))
        if held is not None and held[0] == member:
            return held[1]
        if not isinstance(bare, ir.Const):
            return f"ARRAY_LINK({memory.block_owner(start)}->{member}, {self.expr(low)})"
        address = (start & 0xFFFF0000) | (bare.value & 0xFFFF)
        return self.named_place(address, struct) if memory.array_value(address) is not None else None

    def board_link_walked(self, node, struct):
        """C for the pointer to a value of the board's array of kind 'struct' that 'node' is, where it reads a value
        of a table through a pointer that walks it (memory.BOARD_LINK_WALKS: bar_cells[0]) or is a temporary that
        holds one (range_cell_a); None for any other."""
        if not self.emitter.board_link_walks:
            return None
        if isinstance(node, ir.Temp):
            if node.bits != 16 or not memory.ROM_TEMPS or self.temp_kind(node) != struct:
                return None
            return self.temp_name(node)
        kind = self.board_link_load(node)
        if kind is None or self.emitter.board_link_walks[kind] != struct:
            return None
        self.emitter.board_links_used.update(self.emitter.board_link_walk_tables[kind])
        return self.memory(node.address, node.bits, id(node))[0]

    def board_member(self, node):
        """(the array's member, C) of the member of a native record that holds a pointer into an array of the board's
        areas (memory.BOARD_LINK_MEMBERS) that the 16-bit load 'node' reads whole (text_layer, output->cell); None for
        any other node."""
        if not memory.BOARD_LINK_MEMBERS or not isinstance(node, ir.Load) or node.bits not in (16, 32):
            return None
        field = self.fields.get(id(node))
        if field is None:
            return None
        for _name, offset, what, detail, _count in self.emitter.link_records.get(field[0], ()):
            # (a 32-bit load reads a member of the whole address, memory.BOARD_LINK_ADDRESSES: no page)
            if what == "board" and offset == field[1] and (detail[1] is None) == (node.bits == 32):
                place = self.memory(node.address, node.bits, id(node))
                return (detail[0], place[0]) if place is not None else None
        return None

    def state_byte_member(self, node):
        """(the elements kind, the page's address, C) of the member of a native record that holds a pointer to a value
        of the state's by its low byte (memory.STATE_BYTE_MEMBERS) that the 8-bit load 'node' reads (output->variable);
        None for any other node."""
        if not memory.STATE_BYTE_MEMBERS or not isinstance(node, ir.Load) or node.bits != 8:
            return None
        field = self.fields.get(id(node))
        if field is None:
            return None
        for _name, offset, what, detail, _count in self.emitter.link_records.get(field[0], ()):
            if what == "state_byte" and offset == field[1]:
                place = self.memory(node.address, node.bits, id(node))
                return (detail[0], detail[1], place[0]) if place is not None else None
        return None

    def state_byte_place(self, node, struct):
        """C for the pointer to a value of the elements kind 'struct' where 'node' adds the page's address to the byte
        a member of memory.STATE_BYTE_MEMBERS holds (output->variable, not output->variable + 0x20E000u); None for any
        other node."""
        if not memory.STATE_BYTE_MEMBERS or not isinstance(node, ir.Op) or node.name != "add" or len(node.args) != 2:
            return None
        for page, byte in (node.args, node.args[::-1]):
            while isinstance(byte, ir.Op) and byte.name in ("zext", "fits"):
                byte = byte.args[0]
            held = self.state_byte_member(byte) if isinstance(page, ir.Const) else None
            if held is not None and held[0] == struct and held[1] == page.value:
                self.emitter.state_bytes_used.add((self.function.name, getattr(self.current, "origin", None)))
                return held[2]
        return None

    def board_address_member(self, node, struct):
        """C for the pointer a native record's 32-bit member of the whole address of a value of an array of the board's
        areas holds (memory.BOARD_LINK_ADDRESSES), where the 32-bit load 'node' reads it whole and the array's values
        are of kind 'struct'; None for any other."""
        if not memory.BOARD_LINK_ADDRESSES or not isinstance(node, ir.Load) or node.bits != 32:
            return None
        held = self.board_member(node)
        if held is None or not any(array == held[0] and kind == struct for _start, array, kind, _count
                                   in memory.board_arrays() + (memory.board_record_arrays()
                                                               if memory.BOARD_RECORD_ADDRESSES else ())):
            return None
        return held[1]

    def board_member_none(self, node):
        """The value of the member the 16-bit load 'node' reads (memory.BOARD_LINK_MEMBERS) that stands for no value:
        its closing value (memory.BOARD_LINK_CLOSINGS), else 0."""
        field = self.fields.get(id(node)) if isinstance(node, ir.Load) else None
        for _name, offset, what, detail, _count in self.emitter.link_records.get(field[0] if field else None, ()):
            if what == "board" and offset == field[1] and len(detail) > 3:
                return detail[3]
        return 0

    def board_member_kept(self, node):
        """The member 'node' ORs with a constant, where the member has a closing value (memory.BOARD_LINK_CLOSINGS:
        the loader refuses a value outside its array) and every value of the array has the constant's bits (the
        network check's 0xF000u | text_record->cell: the link itself); 'node' for any other."""
        if not memory.BOARD_LINK_CLOSINGS or not (isinstance(node, ir.Op) and node.name == "or" and len(node.args) == 2):
            return node
        for constant, other in (node.args, node.args[::-1]):
            while isinstance(other, ir.Op) and other.name in ("zext", "fits"):
                other = other.args[0]
            field = self.fields.get(id(other)) if isinstance(other, ir.Load) and other.bits == 16 else None
            if not isinstance(constant, ir.Const) or field is None:
                continue
            for _name, offset, what, detail, _count in self.emitter.link_records.get(field[0], ()):
                if what == "board" and offset == field[1] and len(detail) > 3:
                    first, last = detail[4], detail[5]
                    common = first & ~((1 << (first ^ last).bit_length()) - 1)    # (the bits all of them have)
                    if constant.value & ~common == 0:
                        return other
        return node

    def board_step_member(self, node):
        """(the array's member, C) of the member of a native record that holds a number of values of an array of the
        board's areas (memory.BOARD_STEP_MEMBERS) that the 32-bit load 'node' reads whole (text_layer,
        digit_step->cell_step); None for any other node."""
        if not memory.BOARD_STEP_MEMBERS or not isinstance(node, ir.Load) or node.bits != 32:
            return None
        field = self.fields.get(id(node))
        if field is None:
            return None
        for _name, offset, what, detail, _count in self.emitter.link_records.get(field[0], ()):
            if what == "step" and offset == field[1]:
                place = self.memory(node.address, node.bits, id(node))
                return (detail[0], place[0]) if place is not None else None
        return None

    def board_member_step(self, node, struct):
        """C for a pointer the C keeps into an array of the board's areas of kind 'struct' moved by a member of a native
        record that holds the number of its values the original moves it by in bytes (memory.BOARD_STEP_MEMBERS):
        cell + digit_step->cell_step; None for any other value."""
        if not memory.BOARD_STEP_MEMBERS:
            return None
        for left, right in (node.args, node.args[::-1]):
            found = self.board_step_member(right)
            kept = self.kept_node(left) if found is not None else None
            if kept is not None and kept[1] == struct and any(
                    member == found[0] and kind == struct for _start, member, kind, _count in memory.board_arrays()):
                return f"{kept[0]} + {found[1]}"
        return None

    def board_link_load(self, node):
        """The kind of memory.BOARD_LINK_WALKS of the pointer the 16-bit load 'node' reads through, a pointer the C keeps
        of that kind at a value's start; None for any other node."""
        if not self.emitter.board_link_walks or not isinstance(node, ir.Load) or node.bits != 16:
            return None
        field = self.fields.get(id(node))
        if field is None or field[0] not in self.emitter.board_link_walks or field[1] % 2:
            return None
        held = self.kept_node(field[2])
        if held is None or held[1] != field[0] or self.memory(node.address, node.bits, id(node)) is None:
            return None
        return field[0]

    def array_step(self, node, struct):
        """C for a pointer to a value of an array of the board's areas (memory.array_kinds) moved by a number of
        values the code works out, where the original adds that many times the value's bytes to a pointer the C
        keeps (cell + range_start * 2, cell + digit_count + digit_count): cell + range_start; None for any other."""
        if struct not in memory.array_kinds() or not isinstance(node, ir.Op) or node.name != "add" \
                or node.bits != pointers.POINTER_BITS:
            return None
        stepped = self.board_member_step(node, struct)
        if stepped is not None:
            return stepped
        size = memory.element_bytes(struct)
        left, right = node.args
        count = None
        if isinstance(right, ir.Op) and len(right.args) == 2 and isinstance(right.args[1], ir.Const):
            amount = right.args[1].value
            if right.name == "mul" and amount == size or right.name == "shl" and 1 << amount == size:
                count = right.args[0]
        if count is None and size == 2 and isinstance(left, ir.Op) and left.name == "add" and left.args[1] == right:
            left, count = left.args[0], right    # (p + n + n)
        kept = self.kept_node(left) if count is not None else None
        if kept is None or kept[1] != struct:
            return None
        return f"{kept[0]} + {self.expr(count)}"

    def array_count(self, node, struct):
        """C for a pointer to a value of an array of the board's areas (memory.array_kinds, memory.BOARD_ARRAY_COUNTS)
        where the original adds a number of its values the code works out to the address of one of them (701F14 +
        index * 2): &shared->bookkeeping[bookkeeping_games_a + screen->index]; None for any other value."""
        if not memory.BOARD_ARRAY_COUNTS or struct not in memory.array_kinds() or not isinstance(node, ir.Op) \
                or node.name != "add" or node.bits != pointers.POINTER_BITS:
            return None
        found = state_arrays.start_and_count(node.args)
        if found is None:
            return None
        constant, count = found
        address = constant.value & pointers.ADDRESS_MASK
        value = memory.array_value(address)
        if value is None or value[2] != struct or memory.half_kind(struct):
            return None
        index = memory.element_index(count, memory.element_bytes(struct) * 8)
        if index is None and memory.BOARD_ARRAY_HELD_COUNTS:
            index = self.held_count(count, memory.element_bytes(struct))
        if index is None and memory.BOARD_ARRAY_FIELD_COUNTS:
            index = field_counts.index(self, count, memory.element_bytes(struct))    # (a field's bytes, step 9 t9b)
        if index is None:
            return None
        place = memory.array_place(address)
        first = place[place.index("[") + 1:-1]
        self.emitter.array_counts_used.add(self.entry)
        text = self.expr(index)
        return f"&{place[:place.index('[')]}[{text if not value[4] else first + ' + ' + text}]"

    def state_array_count(self, node, struct):
        """memory.STATE_ARRAY_COUNTS: C for a pointer to a value of an array of values of the state's ('struct', their
        elements kind) where the original adds a number of them the code works out to the address of one (20E110 +
        screen_turn * 4): &game->analog_raw[screen_turn * 4u]; None for any other value."""
        if struct not in pointers.ELEMENTS or struct in pointers.ROM_STRUCTS or struct in memory.array_kinds() \
                or not isinstance(node, ir.Op) or node.name != "add" or node.bits != pointers.POINTER_BITS:
            return None
        found = state_arrays.start_and_count(node.args)
        if found is None:
            return None
        constant, count = found
        address = constant.value & pointers.ADDRESS_MASK
        page = self.page_bytes(address, struct)
        if page is not None:
            return f"{page} + {self.expr(count)}"
        place = state_place(address, struct, self.emitter.layouts) or self.named_place(address, struct)
        record = block_numbers.counted_record(self, node)
        if record is not None:
            found = element_place(record[1], record[2], struct, self.emitter.layouts)
            return f"&{record[0]}.{found[0]}" if found is not None else None
        if any(kind is not None and records > 1 and start <= address < start + records * pointers.STRUCTS.get(kind, 0)
               for start, _member, kind, records in memory.STATE_BLOCKS):
            return None    # (inside a record of an array of them: the number is no element's)
        index = memory.element_index(count, memory.element_bytes(struct) * 8)
        if place is None or not place.endswith("]") or index is None:
            return None
        array, _bracket, first = place[:-1].rpartition("[")
        self.emitter.state_array_counts_used.add(self.entry)
        text = self.expr(index)
        return f"{array}[{text if first == '0' else first + ' + ' + text}]"

    def page_bytes(self, address, struct):
        """memory.STATE_PAGE_WALKS: C for the bytes ('struct': an elements kind of bytes) of the block of the state that
        starts at 'address', the page the function walks by its places' numbers: (uint8_t *)&game->eeprom; None
        elsewhere."""
        walked = memory.STATE_PAGE_WALKS.get(self.function.name)
        if walked is None or walked[1] != address or pointers.ELEMENTS.get(struct) != "u8":
            return None
        for start, member, _struct, count in memory.STATE_BLOCKS:
            if start == address and count == 1:
                return f"(uint8_t *)&{memory.block_owner(start)}->{member}"
        raise SystemExit(f"STATE_PAGE_WALKS: {self.function.name}: no block of the state starts at {address:X}")

    def context_view(self, statement, text):
        """memory.CONTEXT_VIEWS: the assignment of a value to a register the whole program shares through the view
        of its union whose kind the C has a pointer of for it, where 'text', the register's own kind's, is none
        (pointer_to(...)): current.settings = &game->eeprom; None for any other."""
        views = memory.CONTEXT_VIEWS.get(statement.index)
        if views is None or self.kept_pointer(statement.index) is None \
                or not text.startswith(("pointer_to(", "rom_pointer(")):
            return None
        union, _member, kinds = views
        value = statement.value
        while isinstance(value, ir.Op) and value.name in ("trunc", "fits", "zext") and value.bits >= 32:
            value = value.args[0]
        held = {self.value_kind(value)}
        if memory.STATE_PAGE_WALKS and not isinstance(value, ir.Const):
            # (a place of the page the function walks, by its number)
            held |= {kind for kind, _view in kinds if self.function.name in memory.STATE_PAGE_WALKS
                     and (self.state_array_count(value, kind) or "").startswith("(uint8_t *)")}
        if isinstance(value, ir.Const):
            # (a place of the state at a constant address: a structure of a view's kind that starts there)
            address = value.value & pointers.ADDRESS_MASK
            held |= {kind for kind, _view in kinds if kind in pointers.STRUCTS and any(
                start <= address < start + count * pointers.STRUCTS[kind]
                and not (address - start) % pointers.STRUCTS[kind] for start, count in self.state_arrays_of(kind))}
        for kind, view in kinds:
            if kind not in held:
                continue    # (only a value of the view's own kind: not &screen->index for a byte's)
            other = self.pointer_value(statement.value, kind)
            if not other.startswith(("pointer_to(", "rom_pointer(", "record_in_page(")):
                self.emitter.context_views_used.add((statement.index, view))
                return f"{union}.{view} = {other};"
        return None

    def context_view_read(self, node):
        """memory.CONTEXT_VIEW_READS: (UNION.VIEW, the view's kind) for a read 'node' of a register of
        memory.CONTEXT_VIEWS where every definition that reaches it is an assignment of the function's own that
        context_view writes through that one view (current.settings = &game->eeprom); None for any other (the value
        the function came in with, a call's, an assignment of the register's own kind or of two views)."""
        views = memory.CONTEXT_VIEWS.get(node.index)
        reaching = self.reaching(node) if views is not None else None
        if not reaching:
            return None
        if not hasattr(self, "_statements_by_id"):
            self._statements_by_id = {id(statement): statement for block in self.function.blocks.values()
                                      for statement in block.statements}
        places = set()
        for each in reaching:
            definition = self._statements_by_id.get(each[1]) if each[0] == "def" else None
            if not isinstance(definition, ir.SetReg) or definition.index != node.index:
                return None
            written = self.context_view(definition, "pointer_to(")
            if written is None:
                return None
            places.add(written[:written.index(" = ")])
        if len(places) != 1:
            return None
        union, _member, kinds = views
        place = places.pop()
        view = place[len(union) + 1:]
        self.emitter.context_view_reads_used.add((node.index, view))
        return place, next(kind for kind, each in kinds if each == view)

    def held_count(self, count, size):
        """memory.BOARD_ARRAY_HELD_COUNTS: the number of values of 'size' bytes a register 'count' holds as a number
        of bytes, where every assignment of it that reaches here is a small value whose low bits show it a whole
        number of them (record_offset / 2u); None for any other (a register the whole program shares, one a call
        or the function's parameters set, one a value of any other kind reaches)."""
        if not isinstance(count, ir.Reg) or count.index in self.context or size & (size - 1) \
                or id(count) in state_arrays.INLINED:
            return None    # (a register inline_counts puts the number it holds in place of: indexed_place's)
        if not hasattr(self, "_statements_by_id"):
            self._statements_by_id = {id(statement): statement for block in self.function.blocks.values()
                                      for statement in block.statements}
        reaching = self.reaching(count)
        if not reaching:
            return None
        for each in reaching:
            definition = self._statements_by_id.get(each[1]) if each[0] == "def" else None
            if not isinstance(definition, ir.SetReg) or definition.index != count.index \
                    or not memory.small(definition.value) \
                    or pointers.low_zeros(definition.value, {}) < size.bit_length() - 1:
                return None
        self.emitter.held_counts_used.add(self.entry)
        return ir.op("udiv", (count, ir.Const(size, count.bits)), count.bits)

    def array_parts_store(self, statement):
        """memory.BOARD_ARRAY_PARTS: the C of a store of a constant word at a constant address of an array of 16-bit
        values of the board's areas, the two halfwords it writes, the low one first (shared->bookkeeping[
        bookkeeping_seat_1_credits] = 0u;); None for a store at no such place. Any other store there of another
        width than the values' (a word the code works out; a byte, but with memory.BOARD_BYTE_STORES: its byte of the
        halfword, the other kept) stops the decompile."""
        address = memory.constant_address(statement.address) if memory.BOARD_ARRAY_PARTS else None
        parts = memory.array_parts(address, statement.bits)
        if parts is None:
            return None
        constant = statement.value
        while isinstance(constant, ir.Op) and constant.name in ("zext", "fits", "trunc"):
            constant = constant.args[0]
        if len(parts) == 1 and memory.BOARD_BYTE_STORES:
            # (a byte of a halfword: the other byte kept)
            place, shift = parts[0]
            self.emitter.array_parts_used.add(self.entry)
            self.emitter.byte_stores_used.add(self.entry)
            if isinstance(constant, ir.Const):
                byte = constant.value & 0xFF
                return [f"{place} &= 0x{0xFF00 >> shift:X}u;" if not byte else
                        f"{place} = ({place} & 0x{0xFF00 >> shift:X}u) | 0x{byte << shift:X}u;"]
            byte = self.stored(statement.value, 8)
            return [f"{place} = ({place} & 0xFF00u) | {byte};" if not shift else
                    f"{place} = ({place} & 0xFFu) | ({byte} << 8u);"]
        if len(parts) != 2 or not isinstance(constant, ir.Const):
            raise EmitError(f"{self.function.name}: BOARD_ARRAY_PARTS: a store of {statement.bits} bits at "
                            f"{address:06X}, in an array of halfwords of the board's areas, that is no constant word")
        self.emitter.array_parts_used.add(self.entry)
        return [f"{place} = {self.stored(ir.Const((constant.value >> shift) & 0xFFFF, 16), 16)};"
                for place, shift in parts]

    def page_pointer(self, base, struct, distance=0, bare=False):
        """memory.STATE_PAGED_WALKS: the C pointer of the paged record 'base' is in, the page of a pointer the C
        keeps (sequence_player; (sequence_player + 1) a page on, sequence_player + 1 'bare'); None for any
        other."""
        if distance or not memory.STATE_PAGED_WALKS or not pointers.paged((struct, 0)):
            return None
        found = pointers.page_record(base)
        if found is None and memory.STATE_PAGE_STEPS and isinstance(pointers.stripped(base), ir.Reg):
            found = pointers.stripped(base), 0, 0
        kept = self.kept_node(found[0]) if found is not None else None
        if kept is None or kept[1] != struct:
            return None
        name, count, low = kept[0], found[1], found[2]
        if (self.walk_offset(found[0].index) if name in self.walks else 0) + low >= 0x100:
            return None    # (past its page: another record's)
        self.emitter.paged_walks_used.add((self.entry, None))
        if not count:
            return name
        if bare:
            return f"{name} + {count}" if count > 0 else f"{name} - {-count}"
        return f"({name} + {count})" if count > 0 else f"({name} - {-count})"

    def pointer_value(self, value, struct, shift=0):
        """C for the pointer to a 'struct' the C keeps where the original holds the address 'value' (and
        'shift' bytes on: the start of the record a value that points into it is in): the pointer another
        one is, moved by whole records; a block of the game's state, or a structure inside one, at a
        constant address (&game->screen_2.car); a structure inside one a pointer points at (&screen->car);
        else the pointer for that address (pointer_to(address)), which may be into any memory the
        original's register points into (the test mode's R20 walks the bookkeeping in the sound board's
        RAM)."""
        node = value
        while isinstance(node, ir.Op) and node.name in ("trunc", "fits", "zext") and node.bits >= 32:
            node = node.args[0]
        if isinstance(node, ir.Const) and node.value == 0 and not shift and struct in self.emitter.link_records:
            return "NULL"    # (no record: the loader makes the views, and 0 is no address of one)
        if isinstance(node, ir.Op) and node.name == ir.TABLE_PLACE and not shift:
            return table_places.pointer(self, node, struct)
        if isinstance(node, ir.Op) and node.name.startswith("record_next:") and not shift:
            kept = self.kept_node(node.args[0])
            if kept is None or kept[1] != struct:
                raise SystemExit(f"CLOSED_RECORD_WALKS: {self.function.name}: the next record of "
                                 f"{kept and kept[1]} kept as a {struct}")
            return f"{kept[0]}->{node.name[len('record_next:'):]}"    # (the record the loader made to follow:
            # memory.CLOSED_RECORD_NEXTS)
        state_byte = self.state_byte_place(node, struct) if memory.STATE_BYTE_MEMBERS and not shift else None
        if state_byte is not None:
            return state_byte    # (a value of the state's by its byte: memory.STATE_BYTE_MEMBERS)
        if memory.STATE_RING_SHIFTS and not shift and self.ring_shift_text(node) is not None:
            return self.ring_shift_text(node)    # (a ring's record moved by whole records: memory.STATE_RING_SHIFTS)
        if memory.STATE_RING_EVIDENCE_PLACES and not shift and self.ring_evidence_place(node, struct) is not None:
            return self.ring_evidence_place(node, struct)    # (memory.STATE_RING_EVIDENCE_PLACES)
        walked = self.record_walk(node, struct, shift) if memory.STATE_RECORD_WALKS else None
        if walked is not None:
            return walked
        linked = (self.board_address_member(node, struct) or self.array_link(node, struct) or self.array_step(node, struct) or self.array_count(node, struct)
                  or state_arrays.indexed_place(self, node, struct) or self.page_link_step(node, struct)
                  or self.board_link_walked(node, struct)) \
            if not shift else None
        if linked is not None:
            return linked
        ring = self.ring_offset_place(node, struct) if not shift and pointers.RING_OFFSETS else None
        if ring is not None:
            return ring    # (the ring's start plus a byte offset of a record of it: memory.STATE_RING_OFFSETS)
        if isinstance(node, ir.Stack) and self.slot_kind(node.offset) == struct \
                and not shift + (self.slot_record(node.offset)[1] if pointers.SLOTS else 0):
            return self.slot_name(node)    # (a stack slot that holds a pointer of that kind)
        if isinstance(node, ir.Temp) and not shift and memory.ROM_TEMPS and self.temp_kind(node) == struct:
            return self.temp_name(node)    # (a temporary that is a pointer of that kind)
        word = self.word_record(node) if not shift else None
        if word is not None and word[1] == struct:
            return word[0]    # (a 24-bit link and the byte on top of it, read together: the record they are in)
        text = self.page_pointer(node, struct, bare=True)
        if text is not None:
            return text    # (a value in the page of a pointer's paged record, wherever in it: that record)
        base, offset = constant_parts(node)
        offset += shift
        if memory.STATE_HELD_MOVES and isinstance(base, ir.Op) and base.name in ("add", "sub") \
                and isinstance(base.args[1], ir.Reg) and self.kept_node(base.args[0]) is not None \
                and self.kept_node(base.args[0])[1] == struct:
            # (on by a register that holds a constant, a whole number of its records: the Z80's add ix,de)
            held = getattr(self.fields, "held", {}).get(id(self.current), {})
            amount = held.get(base.args[1].index)
            if amount is not None:
                amount = (amount & 0xFFFF) - 0x10000 if amount & 0x8000 else amount & 0xFFFF
                if amount % pointers.STRUCTS[struct] == 0:
                    offset += amount if base.name == "add" else -amount
                    base = base.args[0]
                    self.emitter.held_moves_used.add(self.entry)
        if pointers.SLOTS and isinstance(base, ir.Stack) and base.offset != 0 and self.slot_kind(base.offset) == struct:
            # (a stack slot that keeps a pointer to a record of that kind, wherever in it, read moved by whole
            # records: the sound program's voice popped at its MIDI channel and moved 6 on, pushed_music_voice + 1;
            # the move at the pointer's width, so the Z80's FFFA is 6 back: take_voice's oldest voice, popped at
            # its allocation_order)
            half = 1 << (pointers.POINTER_BITS - 1)
            moved = (offset + half) % (2 * half) - half + self.slot_record(base.offset)[1]
            size = pointers.STRUCTS[struct]
            if moved % size == 0:
                count, name = moved // size, self.slot_name(base)
                return name if not count else f"{name} + {count}" if count > 0 else f"{name} - {-count}"
        back = self.moved_back(base, struct) if not offset and struct in memory.ROM_BACK_LISTS else None
        if back is not None:
            return back
        kept = self.kept_node(base)
        if kept is not None and kept[0] in self.walks:
            offset += self.walk_offset(base.index)    # (one that walks its record: from where it points in it)
        if kept is not None:
            name, own = kept
            size = pointers.STRUCTS[struct]
            if own == struct and offset % size == 0:
                count = offset // size
                return name if not count else f"{name} + {count}" if count > 0 else f"{name} - {-count}"
            inside = self.place_in(name, own, base, offset, struct) if offset >= 0 \
                else self.below_record(name, own, offset, struct)
            if inside is not None:
                return inside
        if pointers.RINGS and struct in pointers.RINGS:
            ring = self.ring_value(node, struct, shift)
            if ring is not None:
                return ring
        if (self.emitter.rom_fields or self.emitter.record_fields) and isinstance(base, ir.Op) and base.name == "add":
            moved = self.rom_local_moved(base, offset, struct)
            if moved is not None:
                return moved
        if self.function.name in memory.BOARD_SCALED_MOVES:
            moved = self.board_scaled_move(base, offset, struct)    # (memory.BOARD_SCALED_MOVES)
            if moved is not None:
                return moved
        if self.emitter.mixed_links and isinstance(base, ir.Load) and not offset:
            place = self.memory(base.address, base.bits, id(base))
            linked = self.mixed_board_link(place[0]) if place is not None else None
            if linked is not None and linked[1] == struct:
                return linked[0]
        if (self.emitter.rom_fields or self.emitter.record_fields or self.emitter.global_fields) \
                and isinstance(base, ir.Load):
            place = self.memory(base.address, base.bits, id(base))
            if place is not None:
                field = self.rom_field(place[0])
                if field is not None:
                    base_text, family, member, fstruct, fbias = field
                    if fstruct == struct:
                        moved = offset + fbias
                        size = pointers.STRUCTS[struct]
                        host = self.rom_host(base_text, family, member)
                        if moved % size == 0:
                            count = moved // size
                            return host if not count else f"{host} + {count}" if count > 0 else f"{host} - {-count}"
                        raise SystemExit(f"ROM_FIELDS: {self.function.name}: {host} read as a pointer to {struct} {moved} bytes on")
                    if self.emitter.state_link(family, member) \
                            and offset + fbias >= 0:
                        # (a state link's record: a structure inside it, &host_of(screen)->race_copy->link_inputs)
                        inside = self.place_in(self.rom_host(base_text, family, member), fstruct, base, offset + fbias,
                                               struct)
                        if inside is not None:
                            return inside
                    other = self.emitter.rom_aliases.get((family, member))
                    if other is not None:
                        if other[1] != struct or offset:
                            raise SystemExit(f"ROM_ALIASES: {self.function.name}: {place[0]} read as a pointer to "
                                             f"{struct}, {offset} bytes on")
                        return self.rom_host(base_text, family, other[0])    # (the link it holds at other times)
        if (self.emitter.rom_fields or self.emitter.record_fields) and isinstance(base, ir.Op) \
                and base.name == "add" and not offset:
            # (a ROM field's pointer moved by a count of bytes the code works out: whole records of it, the count
            # shifted or multiplied by their size, RACE_CAR_RIDER(r12)->seat_places + (view << 4))
            for field_load, count in ((base.args[0], base.args[1]), (base.args[1], base.args[0])):
                if not isinstance(field_load, ir.Load):
                    continue
                place = self.memory(field_load.address, field_load.bits, id(field_load))
                field = self.rom_field(place[0]) if place is not None else None
                if field is None:
                    continue
                base_text, family, member, fstruct, fbias = field
                host = self.rom_host(base_text, family, member)
                size = pointers.STRUCTS[fstruct]
                records = None
                if fstruct == struct and not fbias and isinstance(count, ir.Op) \
                        and isinstance(count.args[1], ir.Const):
                    amount = count.args[1].value
                    if count.name == "shl" and size & (size - 1) == 0 and (1 << amount) % size == 0:
                        shift = amount - (size.bit_length() - 1)
                        inner = self.expr(count.args[0])
                        records = f"({operand_text(inner)} << {shift})" if shift else inner
                    elif count.name == "mul" and amount % size == 0:
                        records = f"{operand_text(self.expr(count.args[0]))} * {amount // size}" if amount != size \
                            else self.expr(count.args[0])
                if records is None:
                    raise SystemExit(f"ROM_FIELDS: {self.function.name}: {host} read as a pointer to {struct} moved "
                                     f"by {self.expr(count)} bytes, no count of whole records")
                return f"{host} + {records}"
        if self.emitter.link_tables or self.emitter.link_records:
            moved = self.link_moved(base, offset, struct)
            if moved is not None:
                return moved
        if isinstance(node, ir.Const) and memory.CODE_LIST_ELEMENTS is not None \
                and struct == memory.CODE_LIST_ELEMENTS and node.value in self.emitter.code_lists:
            return self.emitter.code_lists[node.value][0]
        if pointers.RECORD_POINTERS:
            element = self.record_element(node, struct, shift)
            if element is not None:
                return element
        if isinstance(node, ir.Const):
            place = state_place((node.value + shift) & 0xFFFFFF, struct, self.emitter.layouts) \
                or self.named_place((node.value + shift) & 0xFFFFFF, struct)
            if place is not None:
                return place
        plain = self.plain_element(node, struct) if not shift else None
        if plain is not None:
            return plain
        led = self.self_link(node) if not shift else None
        if led is not None and led[1] == struct:
            return led[0]
        counted = self.counted_move(node, shift, struct) or self.queue_record(node, struct, shift)
        if counted is not None:
            return counted
        numbered = self.state_array_count(node, struct) if memory.STATE_ARRAY_COUNTS and not shift else None
        if numbered is not None:
            return numbered
        record = block_numbers.counted_record(self, node) if memory.STATE_COUNTED_RECORDS and not shift else None
        if record is not None and record[1:] == (struct, 0):
            return f"&{record[0]}"    # (memory.STATE_COUNTED_RECORDS)
        native = state_tables.record(self, node, struct) if not shift else None
        if native is not None:
            return native    # (by its number: memory.STATE_OFFSET_TABLES, STATE_SHIFTED_NUMBERS)
        if shift:
            if isinstance(base, ir.Const):
                value = ir.Const((base.value + offset) & 0xFFFFFFFF, 32)
            elif offset:
                value = ir.op("add" if offset > 0 else "sub", (base, ir.Const(abs(offset), 32)), 32)
            else:
                value = base
        moved = self.emitter.link_moves(self, None, struct, [node], 0) if self.emitter.link_moves and not shift \
            else None
        if moved is not None:
            return moved    # (the Z80's: a pointer the C keeps moved by a 16-bit number of elements, z80/links.py)
        element = self.field_element_place(node, struct) if not shift else None
        if element is not None:
            return element    # (an element of an array of the structure a kept pointer points at)
        return f"{self.pointer_from(struct)}({self.stored(value, 32)})"

    def ring_value(self, node, struct, shift):
        """C for a pointer to a 'struct' of a ring of the state's (memory.STATE_RINGS) where 'node' is what the code
        makes of a pointer the C keeps into it ('shift' bytes on: the start of the record it lands in): the same
        pointer moved by records (sprite_place + 1), or, where the masks bring it back to the start, the record by
        its number (&screen->sprite_places[(sprite_place - screen->sprite_places + 1) & 0xFFu]). Worked out at every
        record of the ring of every record of the state that holds it, and the one past its last; None where any
        does not land on the start of the record it says, or the value takes another register than constants."""
        owner, start, count = pointers.RINGS[struct]
        size = pointers.STRUCTS[struct]
        before = getattr(self.fields, "moves", {}).get(id(self.current), ({}, None))[0]
        registers = {}
        for each in ir.walk(node):
            if isinstance(each, ir.Reg):
                registers.setdefault(each.index, each)
        pointer = [index for index in registers if (before.get(index) or (None,))[0] == struct]
        if len(pointer) != 1:
            return None
        index = pointer[0]
        kept = self.kept_node(registers[index])
        if kept is None or kept[1] != struct:
            return None
        inside = before[index][1]
        constants = {}
        for other, register in registers.items():
            if other != index:
                constants[other] = self.single_constant(register)
                if constants[other] is None:
                    return None
        bases = [block + record * pointers.STRUCTS[owner] + start
                 for block, _member, block_struct, records in memory.STATE_BLOCKS if block_struct == owner
                 for record in range(records or 0)]
        moved, wraps = None, False
        for base in bases:
            # (a record's start moved by whole records may be past the last, by less than the ring: the profile's
            # evidence; anywhere in a record, a record of the ring)
            for number in range(2 * count if not inside and not shift
                                and not self.ring_within(registers[index], struct) else count):
                result = ring_evaluate(node, index, base + number * size + inside, constants)
                if result is None:
                    return None
                place = (result + shift - base) & 0xFFFFFFFF
                if place % size or place // size > 3 * count:
                    return None
                if moved is None:
                    moved = place // size - number
                if place // size == number + moved:
                    continue
                if place // size != (number + moved) % count:
                    return None
                wraps = True
        context = [self.emitter.context_name(each) for each, kind in pointers.CONTEXT_KINDS.items()
                   if kind[:2] == (owner, 0) and self.emitter.pointer_struct(each) == owner]
        if moved is None or not bases or len(context) != 1:
            return None
        self.emitter.rings_used.add(pointers.RINGS[struct])
        name = kept[0]
        if not wraps:
            return name if not moved else f"{name} + {moved}" if moved > 0 else f"{name} - {-moved}"
        ring = f"{context[0]}->{self.emitter.layouts.nested[owner][start][0]}"
        step = f" + {moved}" if moved > 0 else f" - {-moved}" if moved < 0 else ""
        return f"&{ring}[({name} - {ring}{step}) & 0x{count - 1:X}u]"

    def page_link_step(self, node, struct):
        """C for a pointer to a 'struct' of the state's that the original moves in its 64 KB page by a number of
        bytes ((p & 0xFFFF0000) | (uint16_t)(p + n), LINKED(p, p + n)): the pointer the C keeps moved by whole
        records (depth_list + 1), where n is a constant or a variable that only ever holds one (single_constant)
        and no record of the structure in the state leaves its page by the move, to the one past the last of its
        array; None for any other value."""
        if struct not in pointers.STRUCTS or not isinstance(node, ir.Op) or node.name != "or" or node.bits != 32:
            return None
        high, low = node.args
        if not (isinstance(high, ir.Op) and high.name == "and" and high.args[1] == ir.Const(0xFFFF0000, 32)):
            high, low = low, high
        if not (isinstance(high, ir.Op) and high.name == "and" and high.args[1] == ir.Const(0xFFFF0000, 32)):
            return None
        base = high.args[0]
        if self.emitter.state_low:
            # (an object's 16-bit link into its own page, read into the page of a pointer the C keeps into the state:
            # the host part's pointer)
            link = low
            while isinstance(link, ir.Op) and link.name in ("zext", "fits"):
                link = link.args[0]
            if isinstance(link, ir.Load) and link.bits == 16:
                place = self.memory(link.address, link.bits, id(link))
                field = self.rom_field(place[0]) if place is not None else None
                kept = self.kept_node(base)
                if field is not None and (field[1], field[2]) in self.emitter.state_low and field[3] == struct \
                        and kept is not None and kept[1] in pointers.STRUCTS \
                        and kept[1] not in pointers.ROM_STRUCTS and kept[1] not in pointers.BOARD_STRUCTS:
                    self.emitter.state_low_used = True
                    return self.rom_host(field[0], field[1], field[2])
        if self.emitter.board_low:
            # (a 16-bit link into an array of the board's areas, read into the page of a pointer the C keeps into the
            # same array: the host's pointer)
            link = low
            while isinstance(link, ir.Op) and link.name in ("zext", "fits"):
                link = link.args[0]
            if isinstance(link, ir.Load) and link.bits == 16:
                place = self.memory(link.address, link.bits, id(link))
                field = self.rom_field(place[0]) if place is not None else None
                kept = self.kept_node(base)
                if field is not None and field[1] is None and field[3] == struct \
                        and kept is not None and kept[1] == struct \
                        and any(member == field[2] for _owner, member in self.emitter.board_low):
                    return self.rom_host(field[0], None, field[2])
        if not memory.STATE_LINK_STEPS:
            return None
        amount = cprint.page_offset(low, base)
        kept = self.kept_node(base) if amount is not None else None
        if kept is None or kept[1] != struct:
            return None
        while isinstance(amount, ir.Op) and amount.name in ("zext", "fits", "trunc"):
            amount = amount.args[0]
        if isinstance(amount, ir.Reg):
            amount = self.single_constant(amount)
        elif isinstance(amount, ir.Const):
            amount = amount.value
        else:
            return None
        if amount is None:
            return None
        amount = (amount & 0xFFFF) - 0x10000 if amount & 0x8000 else amount & 0xFFFF
        size = pointers.STRUCTS[struct]
        if not amount or amount % size:
            return None
        arrays = list(self.state_arrays_of(struct))
        if not arrays:
            return None
        for start, count in arrays:
            for number in range(count + 1):
                place = start + number * size
                moved = place + amount
                if place >> 16 != moved >> 16:    # (out of its array too)
                    return None
        count = amount // size
        self.emitter.step7_used.add("STATE_LINK_STEPS")
        return f"{kept[0]} + {count}" if count > 0 else f"{kept[0]} - {-count}"

    def record_walk(self, node, struct, shift):
        """memory.STATE_RECORD_WALKS: C for the next record of the array the function walks, where the original moves
        its pointer, at a member of the record ('shift' bytes back to its start), on by a record inside its page:
        request + 1; None for any other value. Stops the decompile where the move leaves the page before the array's
        last record, or something outside the loop reads the pointer moved."""
        claim = memory.STATE_RECORD_WALKS.get(self.function.name)
        if claim is None or claim[0] != struct or not isinstance(node, ir.Op) or node.name != "or" or node.bits != 32:
            return None
        bases = [part.args[0] for part in node.args if isinstance(part, ir.Op) and part.name == "and"
                 and part.args[1] == ir.Const(0xFFFF0000, 32)]
        if len(bases) != 1 or not isinstance(bases[0], ir.Reg):
            return None
        base = bases[0]
        low = node.args[1] if isinstance(node.args[0], ir.Op) and node.args[0].name == "and" \
            and node.args[0].args[0] is base else node.args[0]
        amount, kept = cprint.page_offset(low, base), self.kept_node(base)
        while isinstance(amount, ir.Op) and amount.name in ("zext", "fits", "trunc"):
            amount = amount.args[0]
        if isinstance(amount, ir.Reg):
            amount = self.single_constant(amount)
        elif isinstance(amount, ir.Const):
            amount = amount.value
        size = pointers.STRUCTS[struct]
        if amount != size or kept is None or kept[1] != struct \
                or kept[0] not in self.walks or self.walk_offset(base.index) != -shift:
            return None
        _struct, start, count = claim
        where = f"STATE_RECORD_WALKS: {self.function.name}"
        if (start, count) not in list(self.state_arrays_of(struct)):
            raise SystemExit(f"{where}: no array of {count} {struct} records at {start:X}")
        first, last = start - shift, start - shift + (count - 1) * size
        if first >> 16 != last >> 16:
            raise SystemExit(f"{where}: the array's records lie in two pages")
        blocks = self.function.blocks
        mine = next(label for label, block in blocks.items() if self.current in block.statements)

        def reached(label):
            seen, pending = set(), [label]
            while pending:
                for successor in blocks[pending.pop()].successors():
                    if successor in blocks and successor not in seen:
                        seen.add(successor)
                        pending.append(successor)
            return seen

        for label, block in blocks.items():
            for statement in block.statements + ([block.end] if block.end is not None else []):
                for expression in ir.statement_expressions(statement):
                    for each in ir.walk(expression):
                        if isinstance(each, ir.Reg) and each.index == base.index \
                                and any(definition[:2] == ("def", id(self.current)) for definition in self.reaching(each)) \
                                and mine not in reached(label):
                            raise SystemExit(f"{where}: {kept[0]} is read past its loop, at {label:X}")
        self.emitter.record_walks_used.add(self.function.name)
        return f"{kept[0]} + 1"

    def state_arrays_of(self, struct):
        """(address, count) of every array of 'struct' records in the state (a single record a count of 1): in its
        blocks (memory.STATE_BLOCKS) and the structures inside them (Layouts.nested), at every record of theirs."""
        nested = self.emitter.layouts.nested

        def inside(owner, address):
            for offset, (_name, inner, count) in sorted(nested.get(owner, {}).items()):
                if inner is None:
                    continue
                records = count or 1
                if inner == struct:
                    yield address + offset, records
                for number in range(records):
                    yield from inside(inner, address + offset + number * pointers.STRUCTS.get(inner, 0))

        for block, _member, block_struct, records in memory.STATE_BLOCKS:
            if block_struct is None:
                continue
            if block_struct == struct:
                yield block, records or 1
            for number in range(records or 1):
                yield from inside(block_struct, block + number * pointers.STRUCTS.get(block_struct, 0))
        if memory.STATE and getattr(memory, "WORK_RAM", None):
            yield from inside(memory.STATE, memory.WORK_RAM[0])    # (the state's own members, from the work RAM's start)

    def single_constant(self, register):
        """The constant every definition of the variable 'register' is read from gives it, where it has one and
        that is its only definition in the function; None otherwise."""
        name = self.vars.use_name(register)
        if name is None or name in {self.vars.entry_name(each) for each in self.vars.entry_registers}:
            return None
        values = set()
        for block in self.function.blocks.values():
            for statement in block.statements + ([block.end] if block.end is not None else []):
                for index in self.vars.statement_defs(statement):
                    if self.vars.def_name(statement, index) != name:
                        continue
                    if not isinstance(statement, ir.SetReg) or statement.index != index \
                            or not isinstance(statement.value, ir.Const):
                        return None
                    values.add(statement.value.value)
        return values.pop() if len(values) == 1 else None

    def counted_move(self, node, shift, struct):
        """C for a pointer to a 'struct' the code moves by a count of bytes that is whole records
        (memory.ROM_BYTE_COUNTS): 'node' the sum of a pointer the C keeps, a ROM field's among them, and the count,
        'shift' bytes more; or of a pointer to the structure that holds an array of them, the array's place in it and
        the count (&chute_entry->variants[chute_entry_offset / 20u]). None for any other value."""
        if (self.function.name, struct) not in pointers.BYTE_COUNTS:
            return None
        terms, offset = [], shift

        def gather(part):
            nonlocal offset
            if isinstance(part, ir.Op) and part.name == "add" and part.bits == pointers.POINTER_BITS:
                gather(part.args[0])
                gather(part.args[1])
            elif isinstance(part, ir.Const):
                offset += part.value - (1 << 32 if part.value >= 0x80000000 else 0)
            else:
                terms.append(part)
        gather(node)
        size = pointers.STRUCTS[struct]
        for term in terms:
            others = [other for other in terms if other is not term]
            kept = self.kept_node(term)
            if not others:
                return None
            if kept is None:
                host = self.printer.names.rom_field_pointer(term)
                place = self.memory(term.address, term.bits, id(term)) if host is not None else None
                if host is not None and self.rom_field(place[0])[3:] == (struct, 0) and not offset:
                    counted = self.byte_counts(others, struct)
                    return f"{host} + {counted}" if counted is not None else None
                continue
            name, own = kept
            moved = offset + (self.walk_offset(term.index) if name in self.walks else 0)
            if own == struct and moved % size == 0:
                counted = self.byte_counts(others, struct)
                records = moved // size
                return f"{name} + {counted}" + (f" + {records}" if records else "") if counted is not None else None
            inside = self.emitter.layouts.member_at(own, moved, struct) if own not in pointers.ELEMENTS else None
            if inside is not None and inside.endswith("[0]"):
                counted = self.byte_counts(others, struct)
                return f"&{name}->{inside[:-3]}[{counted}]" if counted is not None else None
            if moved < 0 and memory.STATE_BELOW and own in pointers.BELOW and -moved <= pointers.BELOW[own][0]:
                # (an array of the structure below the one the pointer points at: object_area_of(screen)->objects)
                below, under = pointers.BELOW[own]
                inside = self.emitter.layouts.member_at(under, below + moved, struct)
                if inside is not None and inside.endswith("[0]"):
                    counted = self.byte_counts(others, struct)
                    if counted is not None:
                        self.emitter.below_used.add(under)
                        return f"&{under}_of({name})->{inside[:-3]}[{counted}]"
        return None

    def byte_counts(self, terms, struct):
        """C for how many records of 'struct' the bytes 'terms' add up to are, where the function and the kind are a
        pair of memory.ROM_BYTE_COUNTS; None for any other. "proved" ones stop the decompile where 'multiple' does not
        show that they are whole records."""
        pair = (self.function.name, struct)
        if pair not in pointers.BYTE_COUNTS:
            return None
        size = pointers.STRUCTS[struct]
        count = None
        for term in terms:
            widened = term if term.bits >= 32 else ir.op("zext", (term,), 32)
            count = widened if count is None else ir.op("add", (count, widened), 32)
        # (a constant factor of it all: (setup_base + route_branches * 5u) * 4u bytes in records of 20)
        factor = 1
        while isinstance(count, ir.Op) and (count.name == "mul" and isinstance(count.args[1], ir.Const)
                                            or count.name == "shl" and isinstance(count.args[1], ir.Const)):
            step = count.args[1].value if count.name == "mul" else 1 << count.args[1].value
            if size // math.gcd(size, factor) == 1 or math.gcd(size // math.gcd(size, factor), step) != step:
                break
            factor, count = factor * step, count.args[0]
        divisor = size // factor
        if pointers.BYTE_COUNTS[pair] == "proved" and not self.multiple(count, divisor):
            option = "ROM_BYTE_COUNTS" if pair in memory.ROM_BYTE_COUNTS else "STATE_BYTE_COUNTS"
            raise SystemExit(f"{option}: {self.function.name}: {self.expr(count)} is not shown to be a multiple "
                             f"of {divisor}, for whole records of {struct}")
        self.emitter.byte_counts_used.add(pair)
        text = self.printer.wrap(self.printer.any(count), cprint.MULTIPLY)
        return f"{text} / {cprint.literal(divisor, 32)}" if divisor != 1 else text

    def multiple(self, node, divisor, seen=()):
        """True where 'node', a number the function works out, is shown to be a multiple of 'divisor': from its
        factors, masks and sums, and those of every value its registers hold, none of which goes over 32 bits."""
        if divisor == 1:
            return True
        power = divisor & (divisor - 1) == 0
        if isinstance(node, ir.Const):
            return node.value % divisor == 0
        if isinstance(node, ir.Reg):
            definitions = self.vars.uses.get(id(node), ())
            statements = [self.vars.statement_of(each[1]) if each[0] == "def" else None for each in definitions]
            return bool(statements) and all(isinstance(each, ir.SetReg) and id(each) not in seen
                                            and self.multiple(each.value, divisor, seen + (id(each),))
                                            for each in statements)
        if not isinstance(node, ir.Op):
            return False
        if node.name in ("zext", "fits") or power and node.name == "trunc" and divisor <= 1 << node.bits:
            return self.multiple(node.args[0], divisor, seen)
        if node.name == "or":
            return power and all(self.multiple(arg, divisor, seen) for arg in node.args)
        if node.name == "and":
            return power and any(isinstance(arg, ir.Const) and arg.value % divisor == 0
                                 or not isinstance(arg, ir.Const) and self.multiple(arg, divisor, seen)
                                 for arg in node.args)
        if node.name == "add":
            return (power or self.largest(node) is not None) \
                and all(self.multiple(arg, divisor, seen) for arg in node.args)
        if node.name in ("mul", "shl") and isinstance(node.args[1], ir.Const):
            factor = node.args[1].value if node.name == "mul" else 1 << node.args[1].value
            return (power or self.largest(node) is not None) \
                and self.multiple(node.args[0], divisor // math.gcd(divisor, factor), seen)
        return False

    def largest(self, node, seen=()):
        """The largest value 'node' can have, from its widths, factors and sums, and what its registers hold; None where
        it may go over its bits."""
        found = None
        if isinstance(node, (ir.Const, ir.Load)):
            found = node.value if isinstance(node, ir.Const) else (1 << node.bits) - 1
        elif isinstance(node, ir.Reg):
            definitions = self.vars.uses.get(id(node), ())
            values = [self.vars.statement_of(each[1]) if each[0] == "def" else None for each in definitions]
            if values and all(isinstance(each, ir.SetReg) and id(each) not in seen for each in values):
                values = [self.largest(each.value, seen + (id(each),)) for each in values]
                found = max(values) if None not in values else None
        elif isinstance(node, ir.Op) and node.name in ("zext", "fits"):
            found = self.largest(node.args[0], seen)
            if found is None and node.args[0].bits < node.bits:
                found = (1 << node.args[0].bits) - 1
        elif isinstance(node, ir.Op) and node.name in ("add", "mul", "shl"):
            left, right = (self.largest(arg, seen) for arg in node.args)
            if left is not None and right is not None:
                found = left + right if node.name == "add" else left * right if node.name == "mul" else left << right
        elif isinstance(node, ir.Op) and node.name == "and":
            values = [value for value in (self.largest(arg, seen) for arg in node.args) if value is not None]
            found = min(values) if values else None
        return found if found is not None and found < 1 << getattr(node, "bits", 32) else None

    def low_bound(self, node, bits, seen=()):
        """The largest value the low 'bits' bits of 'node' can have, through what its registers were set to
        (BOUNDS_THROUGH_DEFINITIONS); their mask where nothing bounds them."""
        mask = (1 << bits) - 1
        if isinstance(node, ir.Const):
            return node.value & mask
        if isinstance(node, ir.Load):
            return min((1 << node.bits) - 1, mask)
        if isinstance(node, ir.Reg):
            definitions = self.vars.uses.get(id(node), ())
            values = [self.vars.statement_of(each[1]) if each[0] == "def" else None for each in definitions]
            if not values or not all(isinstance(each, ir.SetReg) and id(each) not in seen for each in values):
                return mask
            return max(self.low_bound(each.value, bits, seen + (id(each),)) for each in values)
        if not isinstance(node, ir.Op):
            return mask
        if node.name in ("zext", "fits", "trunc"):
            return self.low_bound(node.args[0], min(bits, node.bits, node.args[0].bits), seen)
        if node.name == "or":
            # (a part written over a value: the value's bits kept by the mask are none of the low ones)
            for kept, other in (node.args, node.args[::-1]):
                if isinstance(kept, ir.Op) and kept.name == "and" and isinstance(kept.args[1], ir.Const) \
                        and not kept.args[1].value & mask:
                    return self.low_bound(other, bits, seen)
            width = max(self.low_bound(arg, bits, seen).bit_length() for arg in node.args)
            return min((1 << width) - 1, mask)
        if node.name == "and":
            return min(self.low_bound(arg, bits, seen) for arg in node.args)
        if node.name == "shr" and isinstance(node.args[1], ir.Const):
            count = node.args[1].value
            return min(self.low_bound(node.args[0], min(bits + count, node.args[0].bits), seen) >> count, mask)
        if node.name == "shl" and isinstance(node.args[1], ir.Const):
            count = node.args[1].value
            if count >= bits:
                return 0
            return min(self.low_bound(node.args[0], bits - count, seen) << count, mask)
        if node.name in ("add", "mul"):
            left, right = (self.low_bound(arg, bits, seen) for arg in node.args)
            return min(left + right if node.name == "add" else left * right, mask)
        return mask

    def reached_offset(self, node):
        """largest_offset(node), and with BOUNDS_THROUGH_DEFINITIONS what its registers' values bound it to."""
        bound = largest_offset(node)
        if not BOUNDS_THROUGH_DEFINITIONS:
            return bound
        reached = self.low_bound(node, node.bits)
        if reached >= (1 << node.bits) - 1:
            return bound
        return reached if bound is None else min(bound, reached)

    def rom_local_moved(self, base, offset, struct):
        """C for a pointer of the ROM fields' closure (a variable of the function's own that holds a ROM field's
        pointer, rom_closure_locals) moved by counts of bytes, 'base' the sum of it and the counts, 'offset'
        bytes more: the pointer plus the counts, where each is whole elements of its 'struct' (any count for
        bytes: data + 0x18u + screen->index * 4u, road_tiles_change_run's data list); None otherwise."""
        terms = []

        def gather(node):
            nonlocal offset
            if isinstance(node, ir.Op) and node.name == "add" and node.bits == pointers.POINTER_BITS:
                gather(node.args[0])
                gather(node.args[1])
            elif isinstance(node, ir.Const):
                offset += node.value - (1 << 32 if node.value >= 0x80000000 else 0)    # (data - 12 + ...)
            else:
                terms.append(node)
        gather(base)
        # (or one into an array of halfwords of the board's areas, memory.BOARD_MOVED_POINTERS: the car select's line
        # scroll places, rowscroll_address + 104 + ((near_page & 0xCu) << 7) * 2)
        board = memory.BOARD_MOVED_POINTERS and struct in memory.array_kinds()
        pointer = [term for term in terms if (self.kept_node(term) or (None, None))[0]
                   in getattr(self, "rom_closure_locals", ()) or board and self.kept_node(term) is not None]
        if len(pointer) != 1:
            return None
        name, own = self.kept_node(pointer[0])
        size = memory.element_bytes(struct) if board else pointers.STRUCTS[struct]
        if own != struct or name in self.walks or offset % size:
            return None
        counts = []
        for term in terms:
            if term is pointer[0]:
                continue
            count = pointers.scaled_count(term, size)
            if count is None:
                return None
            counts.append(count)
        if board and name not in getattr(self, "rom_closure_locals", ()):
            self.emitter.moved_fills_used.add(self.entry)
        records = offset // size
        text = name + (f" + {records}" if records > 0 else f" - {-records}" if records < 0 else "")
        for count in counts:
            part = self.expr(count)
            if isinstance(count, ir.Op) and count.name not in ("mul", "zext", "fits", "trunc"):
                part = f"({part})"
            text += f" + {part}"
        return text

    def board_scaled_move(self, base, offset, struct):
        """C for a pointer into an array of values of the board's areas (memory.BOARD_MOVED_POINTERS) moved back by a
        variable, 'base' the pointer less the variable and 'offset' 0, where every assignment of the variable that
        reaches here makes it a multiple of a value's bytes (memory.BOARD_SCALED_MOVES): the pointer less the
        variable's quotient (scroll_place - line_count / 2u); None otherwise."""
        if offset or not (memory.BOARD_MOVED_POINTERS and struct in memory.array_kinds()) \
                or not (isinstance(base, ir.Op) and base.name == "sub" and base.bits == pointers.POINTER_BITS):
            return None
        pointer, moved = base.args
        kept = self.kept_node(pointer)
        if kept is None or kept[1] != struct or not isinstance(moved, ir.Reg) \
                or kept[0] in self.walks and self.walk_offset(pointer.index):
            return None    # (one that walks the array: from a value's start)
        size = memory.element_bytes(struct)
        if size & (size - 1) or self.held_zeros(moved, 3) < size.bit_length() - 1:
            return None
        count = ir.op("udiv", (moved, ir.Const(size, moved.bits)), moved.bits) if size > 1 else moved
        self.emitter.scaled_moves_used.add(self.function.name)
        return f"{kept[0]} - {self.expr(count)}"

    def record_element(self, node, struct, shift):
        """C for the pointer to the 'struct' at the address 'node' ('shift' bytes on) where that is a record
        of a table of the program ROM's records of that structure (pointers.RECORD_TABLES): the table's
        address plus whole records, &traffic_path[path_step]; the table's name for its first record. None
        for any other address."""
        terms, constant = [], 0

        def gather(n, sign):
            nonlocal constant
            if isinstance(n, ir.Const):
                constant += sign * n.value
            elif isinstance(n, ir.Op) and n.name == "add" and n.bits == pointers.POINTER_BITS:
                gather(n.args[0], sign)
                gather(n.args[1], sign)
            elif isinstance(n, ir.Op) and n.name == "sub" and n.bits == pointers.POINTER_BITS \
                    and isinstance(n.args[1], ir.Const):
                gather(n.args[0], sign)
                constant -= sign * n.args[1].value
            else:
                terms.append(n)
        gather(node, 1)
        address = (constant + shift) & 0xFFFFFFFF
        table = pointers.RECORD_TABLES.get(address)
        if table is None or table[1] != struct:
            return None
        if CHECKED_TABLES and terms:
            raise EmitError(f"{self.function.name}: a pointer to a record of {table[0]} by its number "
                            "(CHECKED_TABLES does not follow what is read through it)")
        size = pointers.STRUCTS[struct]
        parts = []
        for term in terms:
            part = pointers.scaled_count(term, size)
            if part is None and pointers.RECORD_OFFSETS:
                part = pointers.outer_scaled_count(term, size)
            if part is None:
                counted = self.byte_counts(terms, struct)
                if counted is not None:
                    return f"&{table[0]}[{counted}]"
                return self.record_bytes(table[0], terms) if pointers.RECORD_OFFSETS else None
            parts.append(part)
        if not parts:
            return table[0]
        index = parts[0]
        for part in parts[1:]:
            widened_index = index if index.bits >= 32 else ir.op("zext", (index,), 32)
            widened_part = part if part.bits >= 32 else ir.op("zext", (part,), 32)
            index = ir.op("add", (widened_index, widened_part), 32)
        if (self.function.name, struct) in memory.ROM_OWN_POINTERS and self.largest(index) is not None:
            return f"&{table[0]}[{self.printer.any(index).text}]"    # (a small number: no cast)
        return f"&{table[0]}[{self.record_number(index)}]"

    def record_bytes(self, name, terms):
        """C for the record a number of bytes into the table 'name' that is not whole records, the sum of
        'terms' (record_at, the runtime's): record_at(sprite_size_steps, piece->sprite * 4u)."""
        offset = terms[0]
        for term in terms[1:]:
            widened_offset = offset if offset.bits >= 32 else ir.op("zext", (offset,), 32)
            widened_term = term if term.bits >= 32 else ir.op("zext", (term,), 32)
            offset = ir.op("add", (widened_offset, widened_term), 32)
        return f"record_at({name}, {self.stored(offset, 32)})"

    def place_in(self, name, own, base, offset, struct):
        """C for a pointer to the 'struct' at 'offset' bytes into the 'own' that pointer 'name' (read from
        register node 'base') points at: a structure inside it (&screen->car); for an array of values, the
        field or element there whose values are as wide (&screen->stretch_ends[0], and by the family's names
        through the function's own object: &current_object->sunset_fade.fade_slots[0]), cast where its values
        are of the other signedness; None where none is there."""
        layouts = self.emitter.layouts
        if pointers.RECORD_ARRAYS.get((own, offset), (None, None))[1] == struct:
            return f"{name}->{pointers.RECORD_ARRAYS[(own, offset)][0]}"    # (the records that follow it)
        if pointers.RECORD_VALUES.get((own, offset), (None, None))[1] == struct:
            return f"{name}->{pointers.RECORD_VALUES[(own, offset)][0]}"    # (an array of its values)
        if memory.STATE_RING_RECORDS:
            for start, (member, kind, number) in layouts.nested.get(own, {}).items():
                if kind == struct and number and number > 1 and offset == start - pointers.STRUCTS[struct]:
                    # (the record before an array of them, where a walk of it starts: &screen->projected_segments[-1];
                    # ring_walks starts the walk at [0] in the function's lines, write)
                    self.emitter.ring_records_used.add(self.entry)
                    self.ring_walk_starts.add(f"&{name}->{member}[-1]")
                    return f"&{name}->{member}[-1]"
        inside = layouts.member_at(own, offset, struct)
        if inside is None and own == "object" and layouts.scoped_nested.get(own):
            family = self.family_through(base, self.current)
            inside = layouts.scoped_member_at(own, family, offset, struct) if family is not None else None
        if inside is not None and struct in memory.ROM_QUEUES and inside.endswith("[0]"):
            return f"{name}->{inside[:-3]}"    # (the first of the array's)
        if inside is not None:
            return f"&{name}->{inside}"
        if struct not in pointers.ELEMENTS:
            return None
        bits, signed = layouts.TYPES[pointers.ELEMENTS[struct]]
        found = None
        family = self.family_through(base, self.current) if own == pointers.OBJECT else None
        scoped = layouts.scoped_field(own, family, offset) if family is not None else None
        if scoped is not None and scoped[2] == offset and scoped[3] == bits:
            found = f"{scoped[0]}.{scoped[1]}" + (self.scoped_element(own, family, offset, None) or ""), scoped[4]
            if not found[0].endswith("]") and pointers.SCOPED_ARRAYS.get((own, family, offset)) is not None:
                found = found[0] + "[0]", found[1]
        elif scoped is None:
            found = element_place(own, offset, struct, layouts)
        if found is None and scoped is None and self.function.name in memory.FOLDED_STEP_PLACES:
            # (inside a structure that is a member of it: &screen->mixer_values.colour_offsets[0], where a register
            # moved on from a kept pointer plus a constant is, memory.FOLDED_STEP_PLACES; before the nested elements'
            # rule, which reaches such places too: the functions this one names are its own)
            path, inner, inner_offset = layouts.member_target(own, offset)
            deeper = element_place(inner, inner_offset, struct, layouts) if path else None
            found = (f"{path}.{deeper[0]}", deeper[1]) if deeper is not None else None
        if found is None and scoped is None and memory.STATE_NESTED_ELEMENTS:
            found = nested_element_place(own, offset, struct, layouts)
            if found is not None:
                self.emitter.nested_elements_used.add(self.entry)
        if found is None:
            return None
        cast = f"({self.emitter.pointer_ctype(struct)})" if found[1] != signed else ""
        return f"{cast}&{name}->{found[0]}"

    def named_place(self, address, struct):
        """C for a pointer to a 'struct' at the constant 'address' where a table or a variable has it by
        name: a table of those records (stage_end_sound_cues, its first), a table of the values of an array
        of values, or a variable of the game's state that is (or is an element of) an array of them
        (&game->race_order[2]); None elsewhere."""
        found = pointers.record_table_name(address)
        if found is not None and found[1] == struct and found[2] == 0:
            return found[0]
        if found is not None and pointers.RECORD_VALUES.get((found[1], found[2]), (None, None))[1] == struct:
            # (an array of its first record's)
            return f"{found[0]}->{pointers.RECORD_VALUES[(found[1], found[2])][0]}"
        if struct not in pointers.ELEMENTS:
            return None
        if struct in memory.array_kinds():
            found = memory.array_value(address)
            return f"&{memory.array_place(address)}" if found is not None and found[2] == struct else None
        bits, signed = self.emitter.layouts.TYPES[pointers.ELEMENTS[struct]]
        item = self.emitter.memory.tables.get(memory.own_copy(address))
        if struct in pointers.ROM_STRUCTS:
            if item is None or item.bits != bits or item.signed != signed:
                return None
            return item.name if item.indexed else f"&{item.name}"    # (a table read whole is its value)
        found = self.variable_at(address, bits) if memory.STATE is not None else None
        return f"&{found[0]}" if found is not None and found[1] == bits and found[2] == signed else None

    def register_read(self, node):
        if node.index in self.context and node.index not in self.scratch_context:
            if self.emitter.pointer_struct(node.index) is not None:
                # (a pointer the C keeps, read where the C needs the address the original holds)
                return f"address_of({self.emitter.context_name(node.index)})", 32
            return self.emitter.context_name(node.index), 32
        name = self.vars.use_name(node) or cpu.variable_name(node.index)
        if name in self.walks:
            return self.walk_place(name, node.index), 32    # (the place in its record it points at)
        if name in self.local_pointers:
            if self.word_members(self.local_pointers[name]) is not None:
                raise SystemExit(f"ROM_LINK_RECORDS: {self.function.name}: {name}, a link with a byte on top, read as a "
                                 "number")
            return f"address_of({name})", 32    # (a pointer the C keeps, where the C needs the address)
        return name, self.widths.get(name, 32)

    def float_kinds(self):
        """{C name of a variable, or "temp " and a temporary's IR name: "f64"} for those that hold
        floating-point values (floats.py): a double, as the floating-point unit's registers."""
        if getattr(self, "_float_kinds", None) is not None:
            return self._float_kinds
        floating = getattr(cpu.current, "float_registers", ())
        kinds = self._float_kinds = {}
        saved = self.current
        changed = True
        while changed:
            changed = False
            for block in self.function.blocks.values():
                for statement in block.statements + ([block.end] if block.end is not None else []):
                    self.current = statement
                    if isinstance(statement, ir.SetReg) and statement.index in floating:
                        names = [self.register_set(statement.index)]
                    elif isinstance(statement, ir.SetTemp) and (floats.is_float(statement.value)
                                                                or self.float_kind(statement.value)):
                        names = ["temp " + statement.temp.name]
                    elif isinstance(statement, (ir.Call, ir.TailCall)) and statement.target is not None:
                        # what a call hands back in one of the registers (a double it returns)
                        target = self.emitter.resolve(statement.target & 0xFFFFFF, getattr(statement, "entry", None))[0]
                        names = [self.register_set(value[1]) for value in self.emitter.float_results(target)]
                    else:
                        continue
                    for name in names:
                        if kinds.get(name) != "f64":
                            kinds[name] = "f64"     # the floating-point unit's registers are doubles (floats.py)
                            changed = True
        self.current = saved
        return kinds

    def float_kind(self, node):
        """"f32" or "f64" for a register or temporary an expression reads that holds a floating-point
        value; None for any other."""
        kinds = self.float_kinds()
        if isinstance(node, ir.Reg):
            if node.index not in getattr(cpu.current, "float_registers", ()):
                return None
            return kinds.get(self.register_read(node)[0], "f64")
        if isinstance(node, ir.Temp):
            return kinds.get("temp " + node.name)
        return None

    def register_value(self, index):
        """The variable a call or the end of the function reads for a register."""
        if index in self.context and index not in self.scratch_context:
            return self.emitter.context_name(index)
        return self.vars.def_name(self.current, index) or self.vars.implicit_name(self.current, index) \
            or cpu.variable_name(index)

    def register_set(self, index):
        """The variable a statement writes for a register."""
        if index in self.context and index not in self.scratch_context:
            return self.emitter.context_name(index)
        return self.vars.def_name(self.current, index) or cpu.variable_name(index)

    def implicit_value(self, index):
        """The variable a call reads as an argument (before the call writes anything)."""
        if index in self.context and index not in self.scratch_context:
            return self.emitter.context_name(index)
        return self.vars.implicit_name(self.current, index) or cpu.variable_name(index)

    # ---- names ----

    def use(self, value):
        """C name of a register or flag, noting it as used."""
        if value[0] == "r" and value[1] in self.context:
            return self.emitter.context_name(value[1])
        self.used.add(value)
        return value_name(value)

    def temp_name(self, temp):
        if temp.name not in self.temps:
            named = self.chosen_temp(temp)
            if named is None:
                named = self.temp_hint(temp)
            if named is None:
                self.unnamed_temps = getattr(self, "unnamed_temps", 0) + 1
                named = f"t{self.unnamed_temps}"
            self.temps[temp.name] = named
            self.temp_bits[temp.name] = temp.bits
        return self.temps[temp.name]

    def chosen_temp(self, temp):
        """symbols.txt's name for a temporary (a "local" line with tN, or pN for a Z80 pair's value), when no
        other variable has it."""
        found = pointers.TEMP_SPOT.fullmatch(temp.name)
        if found is None:
            return None
        named = self.chosen.get((int(found.group(2), 16), f"{found.group(1)}{found.group(3)}"))
        if named is None or named in self.vars.declarations() or named in self.temps.values():
            return None
        return self.vars.unused(named)

    def variable_sites(self):
        """{C name of a local: where its values come from, as "local" lines name them}."""
        found = self.vars.variable_sites()
        for temp, name in self.temps.items():
            spot = pointers.TEMP_SPOT.fullmatch(temp)
            if spot is not None:
                found.setdefault(name, []).append((int(spot.group(2), 16), f"{spot.group(1)}{spot.group(3)}", "temp"))
        # the stack slots: by the instructions that store to them ("s" and the slot's distance below the
        # function's start)
        for offset, name in self.slots.items():
            for statement in self.slot_stores(offset):
                origin = getattr(statement, "origin", None)
                if origin is not None:
                    found.setdefault(name, []).append((origin, f"s{-offset:X}", "set"))
        return found

    def slot_stores(self, offset):
        return [statement for block in self.function.blocks.values() for statement in block.statements
                if isinstance(statement, ir.SetStack) and statement.offset == offset]

    def slot_kind(self, offset):
        """The kind of the program's data the stack slot at 'offset' holds a link to, where every store to it is a
        whole link of that one kind (link_value_kind: ranking_background_load's saved_fades, a table of links'
        element kept for later): the C keeps the pointer in the slot, and where the code reads the slot as a number
        the address the pointer stands for (address_of). None for any other slot."""
        if offset in self.slot_kinds:
            return self.slot_kinds[offset]
        kinds = set()
        for statement in self.slot_stores(offset):
            kinds.add(self.link_value_kind(statement.value) if statement.bits == pointers.POINTER_BITS else None)
        kind = kinds.pop() if len(kinds) == 1 else None
        if kind is None and pointers.SLOTS:
            kind = self.slot_record(offset)[0]
        elements = slot_elements.kind(self, offset) if kind is None and memory.SLOT_ELEMENT_POINTERS else None
        if elements is not None:
            self.slot_kinds[offset] = elements    # (a pointer into an array of values: memory.SLOT_ELEMENT_POINTERS)
            return elements
        self.slot_kinds[offset] = kind if kind in pointers.ROM_STRUCTS \
            or (self.function.name, kind) in memory.STATE_SLOTS else None
        return self.slot_kinds[offset]

    def temp_kind(self, temp):
        """The kind of the pointer the temporary 'temp' is (memory.ROM_TEMPS): a link, or a pointer of the function's
        own to a record of that kind, by pointers.py's note of it; None for any other."""
        if not hasattr(self, "_temp_kinds"):
            self._temp_kinds = {}
            moves = getattr(self.fields, "moves", {})
            for block in self.function.blocks.values():
                for statement in block.statements:
                    if isinstance(statement, ir.SetTemp) and statement.temp.bits == 16 and self.emitter.board_link_walks:
                        writing, self.current = self.current, statement
                        kind = self.board_link_load(statement.value)
                        self.current = writing
                        if kind is not None:
                            # (a value of a table of memory.BOARD_LINK_WALKS read through its pointer: the pointer)
                            self._temp_kinds[statement.temp.name] = self.emitter.board_link_walks[kind]
                    if not isinstance(statement, ir.SetTemp) or statement.temp.bits != pointers.POINTER_BITS:
                        continue
                    writing, self.current = self.current, statement
                    link = self.link_element(statement.value)
                    kind = link[1] if link is not None else None
                    self.current = writing
                    base, distance = constant_parts(statement.value)
                    held = moves.get(id(statement), ({}, None))[0].get(base.index) if isinstance(base, ir.Reg) else None
                    if held is not None and len(held) == 2 and held[0] in pointers.STRUCTS \
                            and not (held[1] + distance) % pointers.STRUCTS[held[0]]:
                        kind = held[0]    # (one to a whole record from the one it points into)
                    if (self.function.name, kind) in memory.ROM_TEMPS:
                        self._temp_kinds[statement.temp.name] = kind
                        self.emitter.temps_used.add((self.function.name, kind))
                    elif kind in memory.array_kinds() and memory.BOARD_POINTERS:
                        # (a copy of a pointer into an array of the board's areas, the cell an instruction writes
                        # before it moves the pointer on: xor.h R0, [R10+])
                        self._temp_kinds[statement.temp.name] = kind
                    elif self.mixed_board_access(statement.value) is not None:
                        # (a variable's number that holds a pointer into an array of the board's areas, read whole:
                        # the host's pointer, Emitter.mixed_links)
                        self._temp_kinds[statement.temp.name] = self.mixed_board_access(statement.value)[1]
                    elif memory.STATE_LINK_TEMPS and link_temps.kind(self, statement.value) is not None:
                        # (a native record's link into the state read whole: the pointer, memory.STATE_LINK_TEMPS)
                        self._temp_kinds[statement.temp.name] = link_temps.kind(self, statement.value)
                    elif self.emitter.ram_fields and isinstance(statement.value, ir.Load) \
                            and statement.value.bits == pointers.POINTER_BITS:
                        # (a state link read whole: the pointer its host part keeps)
                        field = self.fields.get(id(statement.value))
                        if self.state_link_field(field):
                            self._temp_kinds[statement.temp.name] = self.rom_field_kind(field)
        return self._temp_kinds.get(temp.name)

    def slot_record(self, offset):
        """(kind, how far into its record) of the pointer the stack slot at 'offset' keeps (memory.ROM_SLOTS), by
        pointers.py's notes of the register each store to it takes; (None, 0) for any other slot."""
        moves = getattr(self.fields, "moves", {})
        found = set()
        for statement in self.slot_stores(offset):
            value, page = statement.value, False
            if memory.STATE_PAGE_SLOTS and pointers.is_page_mask(pointers.stripped(value)):
                # (a pointer's page: ld l,0 on a pointer into a paged record, the record's start)
                value, page = pointers.stripped(pointers.stripped(value).args[0]), True
            base, distance = constant_parts(value)
            held = moves.get(id(statement), ({}, None))[0].get(base.index) if isinstance(base, ir.Reg) else None
            if held is None or len(held) != 2 or statement.bits != pointers.POINTER_BITS \
                    or (self.function.name, held[0]) not in pointers.SLOTS \
                    or page and not pointers.paged((held[0], 0)):
                return None, 0
            if page:
                self.emitter.page_slots_used.add((self.function.name, offset))
            found.add((held[0], 0 if page else (held[1] + distance) % pointers.STRUCTS[held[0]]))
        if len(found) != 1:
            return None, 0
        kind, inside = found.pop()
        self.emitter.slots_used.add((self.function.name, kind))
        return kind, inside

    def slot_chosen(self, offset):
        """The name symbols.txt's "local" lines give a stack slot by an instruction that stores to it, or
        None."""
        for statement in self.slot_stores(offset):
            name = self.emitter.local_sites.get((getattr(statement, "origin", None), f"s{-offset:X}"))
            if name is not None:
                return self.vars.unused(name)
        return None

    def read_field_name(self, load, statement=None):
        """The name of the whole field 'load' reads (the family's name for it when the function's own
        object is read), or None."""
        hit = self.fields.get(id(load))
        if hit is None or hit[0] not in pointers.STRUCTS:
            return None
        layouts = self.emitter.layouts
        found = layouts.lookup(hit[0], hit[1])
        if found is None or found[0] != hit[1]:
            # no field of the structure starts there: the one of a member structure that holds it
            member_path, member_struct, member_offset = layouts.member_target(hit[0], hit[1])
            if member_path:
                hit = (member_struct, member_offset) + tuple(hit[2:])
                found = layouts.lookup(hit[0], hit[1])
        exact = found == (hit[1], load.bits)
        family = self.field_family(hit, statement)
        if family is not None:
            scoped = layouts.scoped_field(hit[0], family, hit[1])
            if scoped is not None:
                if scoped[2] == hit[1] and scoped[3] == load.bits:
                    return scoped[1]
                overlay = layouts.scoped_overlay(hit[0], family, hit[1], load.bits) if scoped[2] == hit[1] else None
                if overlay is not None:
                    return overlay[0]
                if not exact or (hit[1] - scoped[2]) * 8 + load.bits <= scoped[3]:
                    return None    # a part of the family's field (field_access)
        overlay = layouts.overlay(hit[0], hit[1], load.bits)
        if overlay is not None and not exact:
            return overlay[0]
        if found is None or found[0] != hit[1]:
            for (array_struct, start), (element_bits, count) in pointers.FIELD_ARRAYS.items():
                width = element_bits // 8
                if array_struct == hit[0] and count and start < hit[1] < start + count * width \
                        and not (hit[1] - start) % width:
                    # (an element at a constant place: lcd_text_4 for lcd_text[4] and the ones after it)
                    return f"{layouts.names[hit[0]][start]}_{(hit[1] - start) // width}"
            return None
        name = layouts.names[hit[0]][found[0]]
        return None if name.startswith(("unk_", "var_")) else name

    @staticmethod
    def member_local(name):
        """A structure's or a field's name as a local variable's (LOCAL_CASE)."""
        return LOCAL_CASE(name) if LOCAL_CASE is not None and name is not None else name

    def temp_hint(self, temp):
        """A name for a temporary that holds a field it was read from (the value before the code changes
        it: "wait_timer = OBJECT(...)->wait_timer; OBJECT(...)->wait_timer = wait_timer - 1u")."""
        if not hasattr(self, "_temp_values"):
            self._temp_values = {statement.temp.name: (statement.value, statement)
                                 for block in self.function.blocks.values()
                                 for statement in block.statements if isinstance(statement, ir.SetTemp)}
        value, statement = self._temp_values.get(temp.name, (None, None))
        while isinstance(value, ir.Op) and value.name in ("zext", "fits", "trunc", "sext"):
            value = value.args[0]
        name = self.member_local(self.read_field_name(value, statement)) if isinstance(value, ir.Load) else None
        if name is None or self.emitter.local_name(name) is None:
            return None
        return self.vars.unused(name)

    def slot_hint(self, offset):
        """saved_NAME for a stack slot every store of which saves the same named thing (a context register,
        a variable, a field of the function's object), to put it back later; None otherwise."""
        saved = set()
        for block in self.function.blocks.values():
            for statement in block.statements:
                if not isinstance(statement, ir.SetStack) or statement.offset != offset:
                    continue
                value = statement.value
                while isinstance(value, ir.Op) and value.name in ("zext", "trunc", "fits"):
                    value = value.args[0]
                if isinstance(value, ir.Reg) and value.index in self.context:
                    saved.add(self.emitter.context_name(value.index))
                elif isinstance(value, ir.Load):
                    writing = self.current
                    self.current = statement
                    try:
                        found = self.memory(value.address, value.bits, id(value))
                    finally:
                        self.current = writing
                    text = found[0] if found is not None else None
                    match = None if text is None else re.fullmatch(r"(?:(?:\w+\(\w+\)|\w+)->(?:\w+\.)?)?(\w+)", text)
                    saved.add(match.group(1) if match else None)
                elif isinstance(value, ir.Reg) and self.emitter.saved_locals:
                    # a local variable pushed to get it back later (the Z80's PUSH HL ... POP HL)
                    writing = self.current
                    self.current = statement
                    try:
                        saved.add(self.register_read(value)[0])
                    finally:
                        self.current = writing
                else:
                    saved.add(None)
        if len(saved) != 1 or None in saved:
            return None
        name = self.vars.unused("saved_" + saved.pop())
        return self.emitter.local_name(name)

    def slot_name(self, node):
        if node.offset == 0:
            if self.entry not in self.emitter.needs_return_address:
                raise EmitError(f"{self.function.name}: reads its return address")
            return "return_address"
        if node.offset > 0 and not stack.STACK_ARGUMENTS:
            raise EmitError(f"{self.function.name}: reads its caller's stack at {node.offset:+d}")
        # (function.slot_names: the names a frontend gives the offsets it made up, a place of the stack used at two
        # widths kept in two variables; no function has it unless a frontend sets it)
        # (with STACK_ARGUMENTS the slots at a positive offset are the copies of the arguments' registers: stackargs.py)
        name = self.slots.get(node.offset) or self.slot_chosen(node.offset) or self.slot_hint(node.offset) \
            or getattr(self.function, "slot_names", {}).get(node.offset) \
            or (f"stack_{-node.offset:X}" if node.offset < 0 else f"argument_{node.offset:X}")
        self.slots[node.offset] = name
        bits = self.slot_widths.setdefault(node.offset, node.bits)
        if bits != node.bits:
            raise EmitError(f"{self.function.name}: stack slot {node.offset} used at {bits} and {node.bits} bits")
        return name

    def slot_bits(self, node):
        return self.slot_widths.get(node.offset, node.bits)

    def float_slots(self):
        """The offsets of the stack slots that hold a float: each is written only with a float stored as its
        bits (f.bits32, floats.py), and at least once. A slot like that is a float in the C, not the word of
        a float's bits: written rounded to a float, read as the double the floating-point unit loads, or, by
        the code that moves words, as its bits."""
        if getattr(self, "_float_slots", None) is None and not cpu.current.slot_values:
            self._float_slots = set()       # (the slots of a profile that has none keep their words)
        if getattr(self, "_float_slots", None) is None:
            floating, other = set(), set()
            for block in self.function.blocks.values():
                for statement in block.statements:
                    if isinstance(statement, ir.SetStack):
                        if statement.bits == 32 and isinstance(statement.value, ir.Op) \
                                and statement.value.name == "f.bits32":
                            floating.add(statement.offset)
                        else:
                            other.add(statement.offset)
            self._float_slots = floating - other
        return self._float_slots

    def memory(self, address, bits, key):
        """(C text, signed, an lvalue in work RAM) for an access of 'bits' at 'address' that has a name:
        a variable, a table, or a field of a structure the address points into ('key' finds the access
        in pointers.py's notes)."""
        if memory.CELL_WORD_READS:
            read = cell_reads.text(self, address, bits, key, self.memory_plain)
            if read is not None:
                return read    # (a cell read back as the layer's read call, step 9 t9h)
        if memory.TEXT_CELL_STORAGE:
            cell_storage.guard(self, key, address, bits)    # (no cell's word left in the C, step 9 t9h)
        return self.memory_plain(address, bits, key)

    def memory_plain(self, address, bits, key):
        """memory() but for memory.CELL_WORD_READS (step 9, t9h)."""
        found = self.named_memory(address, bits, key)
        if not CHECKED_TABLES or found is None or found[0].startswith(f"{memory.ROM_MACRO}{bits}("):
            return found    # (nothing by name, or by the program's address already)
        read = self.table_read(address, bits, key)
        if read is None:
            return found
        name, end, length, why = read
        proved = end is not None and length is not None and end <= length
        if not proved and why is None:
            why = "no length" if length is None else "no bound" if end is None else f"up to {end} of {length} bytes"
        self.emitter.table_reads[(self.entry, key)] = (self.function.name, name, found[0], None if proved else why)
        if proved:
            return found
        return f"{memory.ROM_MACRO}{bits}({self.exact(address)})", False, False

    def half_access(self, address, bits, key):
        """True for an access of 16 bits to a value of an array of a memory that keeps a byte for each halfword of
        address (memory.HALF_AREAS), at its constant address or through a pointer into the array: memory() gives the
        byte's place, which a write keeps the value's low byte in and a read gives as 0xFF00 and the byte."""
        if bits != 16 or not memory.HALF_AREAS:
            return False
        value = memory.constant_address(address)
        field = self.fields.get(key)
        if value is None and field is not None and field[0] == "global":
            value = memory.constant_address(field[1])
        if value is not None:
            return memory.half_access(value, bits)
        return field is not None and field[0] in pointers.ELEMENTS and memory.half_kind(field[0]) \
            and not self.half_bus(key)

    def half_bus(self, key):
        """True for an access to a value of an array of a memory of a byte for each halfword (memory.HALF_AREAS)
        through an address that is no pointer the C keeps into it (the link board's memory through the network
        check's R12, the memory test's bytes): the bus, as the original reaches it (io_read8...)."""
        field = self.fields.get(key) if memory.HALF_AREAS else None
        if field is None or field[0] not in pointers.ELEMENTS or not memory.half_kind(field[0]) \
                or isinstance(field[2], ir.Const):
            return False
        kept = self.kept_node(field[2])
        return kept is None or kept[1] != field[0]

    def half_unnamed(self, name, kind):
        """True for a variable a pointer of the kind of a memory of a byte for each halfword (memory.HALF_AREAS) would
        type, where symbols.txt gives it none: the address the original holds, the bus's."""
        return memory.half_kind(kind) and (self.function.name, name) not in self.emitter.half_pointers

    def table_read(self, address, bits, key):
        """For a read of a table the game loads: (its name, how many bytes of it from its start the read can
        reach at most or None where nothing bounds it, its length or None where symbols.txt gives none, why it
        is taken as not bounded where neither says so or None); None for any other access."""
        size = bits // 8
        tables = self.emitter.memory.tables

        def length_of(item):
            return item.count * (item.bits // 8) if item.count is not None else None
        field = self.fields.get(key)
        if field is not None and field[0] not in ("table_index",) + tuple(pointers.REGIONS):
            base = field[2] if len(field) > 2 else None
            record = pointers.record_table_name(base.value & memory.ADDRESS_MASK) if isinstance(base, ir.Const) else None
            if record is None:
                return None
            first = (len(field) < 6 or field[5] is None or field[5] == ir.Const(0, field[5].bits)) \
                and (len(field) < 7 or field[6] is None) and not field[3]
            length = pointers.STRUCTS[record[1]]
            return record[0], field[1] + size if first else None, length, None if first else "a record past the first"
        if field is not None and field[0] == "table_index":
            item = tables.get(memory.own_copy(field[1]))
            if item is None:
                return None
            bound = self.reached_offset(field[2])
            return item.name, None if bound is None else bound + size, length_of(item), None
        value = memory.constant_address(address)
        if value is not None:
            value = memory.own_copy(value)
            rest = ir.Const(0, 32)
        else:
            parts = memory.based(address) or memory.paged(address)
            if parts is None:
                return None
            value, rest = memory.own_copy(parts[0]), parts[1]
        if not memory.program_rom(value):
            return None
        item = tables.get(value)
        start = 0
        if item is None:
            found = self.emitter.memory.element(tables, value)
            item = found[0] if found is not None else None
            start = value - item.address if item is not None else 0
        if item is None and memory.constant_address(address) is not None:
            item = self.emitter.memory.inside(tables, value)
            start = value - item.address if item is not None else 0
        if item is None:
            following = tables.get(value + size)
            return None if following is None else (following.name, None, length_of(following), "it starts before its table")
        bound = self.reached_offset(rest)
        length = length_of(item)
        if length is None and isinstance(rest, ir.Const):
            length = item.bits // 8    # (one element, at its own address)
        return item.name, None if bound is None else start + bound + size, length, None

    def table_place(self, address, bits, bus):
        """memory.TABLE_OFFSETS: (name, its address, the offset) for a read of the program ROM at a table's or data
        label's address plus an offset worked out; None for any other read, which stays as it is, as does one over the
        'bus' whose address can leave TABLE_OFFSETS' areas."""
        parts = memory.based(address)
        if parts is None or bits not in memory.TYPES:
            return None
        base, rest = memory.own_copy(parts[0]), parts[1]
        # (the last 256 bytes of the space hold no table: a constant there added to a register is a small negative
        # number, x + 0xFFFFFFh for x - 1)
        if not memory.program_rom(base) or base > memory.ADDRESS_MASK - 0x100:
            return None
        found = self.emitter.memory.labelled(base)
        if found is None:
            return None
        name, start = found
        if bus:
            low, high = offset_range(rest)
            if not any(first <= base + low and base + high + bits // 8 <= end for first, end in memory.TABLE_OFFSETS):
                return None
        if base != start:
            rest = ir.op("add", (rest, ir.Const(base - start, rest.bits)), rest.bits)
        return name, start, rest

    def table_offset(self, address, bits, place, seen):
        """TABLE{bits}(NAME, offset) for a read at table_place's 'place', which reads by the address (past the table
        it is what the cartridge has there). 'seen' is how many new_marks there were before the read's text by its
        address was made: the names that text recorded are taken back, as it is not in the C."""
        name, start, rest = place
        for key in self.new_marks[seen:]:
            self.emitter.printed_marks.pop(key, None)
        del self.new_marks[seen:]
        self.emitter.table_labels[name] = start
        self.emitter.offset_reads.add((self.entry, id(address)))
        return f"TABLE{bits}({name}, {table_offset_text(self.exact(rest))})"

    def named_memory(self, address, bits, key):
        """memory(), with every table the game loads read by its name."""
        if bits not in memory.TYPES:
            return None
        field = self.fields.get(key)
        if field is not None and field[0] == "table_index":
            # a table read by a register that holds a multiple of its elements' size: that element
            item = self.emitter.memory.tables.get(memory.own_copy(field[1]))
            size = bits // 8
            if item is not None and item.bits == bits and field[3] % size == 0:
                # (the register's read in this address: a copy of the code has reads of its own)
                read = next((node for node in ir.walk(address) if node == field[2]), field[2])
                register = self.printer.any(read).text
                return (f"{item.name}[{register}]" if size == 1 else f"{item.name}[{register} / {size}u]"), item.signed, False
            field = ("rom", 0, address, 0, None)
        if self.half_bus(key):
            device_calls.read(self, place=address)    # (memory.DEVICE_CALLS: the layer's devices are only written)
            place = self.device_places.text(address) if memory.DEVICE_PLACES else None
            if place is not None:
                return f"{memory.DEVICE_READ_AT}{bits}_at({place})", False, False    # (at a place of a device)
            return f"io_read{bits}({self.printer.any(address).text})", False, False
        if field is not None and field[0] == "io":
            # through a pointer into a device of the board: the bus, at the address the code works out (a
            # register by its name where that address is one)
            called = device_reads.call(self, f"read{bits}_at", field[2]) if memory.DEVICE_PLACES else None
            if called is not None:    # (memory.DEVICE_READ_CALLS: a read of the layer's)
                return f"{called}({self.device_places.text(field[2])})", False, False
            device_calls.read(self, place=field[2])    # (memory.DEVICE_CALLS: the layer's devices are only written)
            device = self.named_device(field[2])
            if device is not None:
                return f"{self.printer.names.device_reader}{bits}({device})", False, False
            place = self.device_places.text(field[2]) if memory.DEVICE_PLACES else None
            if place is not None:
                return f"{memory.DEVICE_READ_AT}{bits}_at({place})", False, False    # (at a place of a device)
            return f"io_read{bits}({self.printer.any(field[2]).text})", False, False
        if field is not None and field[0] in pointers.BOARD_PLACES:
            return f"{self.board_function(field[0], 'read', bits)}({self.board_place(field)})", False, False
        if field is not None and field[0] in pointers.REGIONS:
            # through a pointer into the ROM: a table with a name, or the data read straight
            named = self.emitter.memory.access(address, bits, self.exact)
            if named is not None:
                return named
            return f"{memory.ROM_MACRO}{bits}({self.printer.any(field[2]).text})", False, False
        if field is not None and field[0] == "global":
            # through a pointer to a variable: as the variable (the family's own name for it at a constant address,
            # or the bytes an index on from it), else the variable's element
            value = memory.constant_address(field[1])    # (an address expression: a constant one only)
            own = self.own_variable(value, bits) if value is not None else self.own_bytes(field[1], bits)
            if own is not None:
                return own
            block_result = self.block_field(value, bits) if value is not None else None
            if block_result is not None:
                return block_result
            if value is not None and memory.array_place(value, bits) is not None:
                return memory.array_access(value, bits)    # (a value of an array of the board's areas)
            block_result = self.block_variable_field(field[1], bits) or block_numbers.place(self, field[1], bits)
            if block_result is not None:
                return block_result
            return self.emitter.memory.access(field[1], bits, self.exact, indexed=True)
        if field is not None:
            text, signed = self.field_access(field, bits)
            return text, signed, True
        value = memory.constant_address(address)
        if value is not None:
            own = self.own_variable(value, bits)
            if own is not None:
                return own
            block_result = self.block_field(value, bits)
            if block_result is not None:
                return block_result
            if memory.array_place(value, bits) is not None:
                return memory.array_access(value, bits)    # (a value of an array of the board's areas)
            parts = memory.array_parts(value, bits)
            if parts is not None:
                # (values of an array of the board's areas of another width: the halfwords of a word, a halfword's
                # byte)
                self.emitter.array_parts_used.add(self.entry)
                if bits == 8:
                    place, shift = parts[0]
                    return (f"(uint8_t){place}" if not shift else f"(uint8_t)({place} >> 8u)"), False, False
                return f"({parts[0][0]} | ((uint32_t){parts[1][0]} << 16u))", False, False
        own = self.own_element(address, bits) or self.own_bytes(address, bits) or block_numbers.place(self, address, bits)
        if own is not None:
            return own
        return self.emitter.memory.access(address, bits, self.exact, indexed=self.counted_index(address),
                                          signed_text=self.signed_text)

    def block_field(self, value, bits):
        """(text, signed, True) for a field of a STATE_BLOCKS block at 'value', or None."""
        if memory.STATE is None:
            return None
        for block_addr, member, structure, count in memory.all_blocks():
            if structure is None:
                continue
            block_size = pointers.STRUCTS.get(structure, 0)
            if block_size == 0 or not (block_addr <= value < block_addr + block_size * count):
                continue
            result = self.variable_at(value, bits)
            if result is not None:
                if result[1] < bits:
                    return (cprint.part(bits, result[0], 0, result[1], result[2]), False, True)
                return result[0], result[2], True
        return None

    def block_variable_parts(self, node):
        """(constant, variable) for an address that is one constant plus one variable, or None."""
        constant = 0
        variables = []
        stack = [node]
        while stack:
            item = stack.pop()
            if isinstance(item, ir.Const):
                constant += item.value
            elif isinstance(item, ir.Op) and item.name == "add":
                stack.extend(item.args)
            else:
                variables.append(item)
        if len(variables) == 1:
            return constant & 0xFFFFFFFF, variables[0]
        return None

    def block_variable_field(self, address, bits):
        """(text, signed, True) for a variable offset into a one-record STATE_BLOCKS block, or None."""
        if memory.STATE is None:
            return None
        parts = self.block_variable_parts(address)
        if parts is None:
            return None
        constant, variable = parts
        for block_addr, member, structure, count in memory.all_blocks():
            if structure is None or count != 1:
                continue
            block_size = pointers.STRUCTS.get(structure, 0)
            if block_size == 0 or not (block_addr <= constant < block_addr + block_size):
                continue
            prefix = f"{memory.block_owner(block_addr)}->{member}."
            result = self.block_element(structure, constant - block_addr, variable, bits, prefix)
            if result is not None:
                return result
            macro = {8: "AT8", 16: "AT16", 32: "AT32"}.get(bits)
            if macro is None:
                return None
            offset = constant - block_addr
            place = variable if offset == 0 else ir.op("add", (variable, ir.Const(offset, 32)), 32)
            return f"{macro}({memory.block_owner(block_addr)}->{member}, {self.printer.any(place).text})", False, True
        return None

    def block_element(self, structure, offset, variable, bits, prefix):
        """(text, signed, True) for an element of an array field of 'structure' at 'offset' plus
        'variable', or None."""
        width = bits // 8
        if width > 1:
            count = pointers.scaled_count(variable, width)
            if count is None:
                return None
        else:
            count = variable
        for probe in (offset, offset + width):
            found = self.layout_lvalue(structure, probe, width, prefix)
            if found is None or found[1][0] != "scalar":
                continue
            matched = re.fullmatch(r"(.*)\[(\d+)\]", found[0])
            if matched is None:
                continue
            element = int(matched.group(2)) - (probe - offset) // width
            index = count if element == 0 else ir.op("add", (count, ir.Const(element & 0xFFFFFFFF, 32)), 32)
            return f"{matched.group(1)}[{self.record_number(index)}]", found[1][2], True
        return None

    def signed_text(self, node):
        """C for a signed value as the number it is (an index from a table's middle: 64 + steering)."""
        return self.printer.wrap(self.printer.any(node), cprint.UNARY)

    def counted_index(self, address):
        """True for "constant + register" where the register holds a count, not an address: every value that
        reaches it there is a byte or a halfword (memory.small), or the register itself counted on by a
        constant (car_select_entries_run's players_left, from player_count down to 1: car_numbers[players_left
        - 1u])."""
        if not (isinstance(address, ir.Op) and address.name == "add" and len(address.args) == 2):
            return False
        constant, register = address.args
        if isinstance(register, ir.Const):
            constant, register = register, constant
        return isinstance(constant, ir.Const) and isinstance(register, ir.Reg) and self.counted(register, set())

    def counted(self, read, seen):
        """counted_index() for one read of a register, 'seen' the definitions already looked at."""
        definitions = self.vars.uses.get(id(read))
        if not definitions:
            return False
        for definition in definitions:
            if definition in seen:
                continue
            seen.add(definition)
            statement = self.vars.statement_of(definition[1]) if definition[0] == "def" else None
            if not isinstance(statement, ir.SetReg):
                return False    # (what the function starts with, or what a call leaves)
            value = statement.value
            if memory.small(value):
                continue
            stepped = value.args[0] if isinstance(value, ir.Op) and value.name in ("add", "sub") \
                and isinstance(value.args[1], ir.Const) else None
            if not (isinstance(stepped, ir.Reg) and stepped.index == read.index and self.counted(stepped, seen)):
                return False
        return True

    def board_function(self, kind, way, bits):
        """The runtime's function that reads or writes 'bits' of one of the board's memories (pointers.BOARD_PLACES)"""
        name = pointers.BOARD_PLACES[kind].get((way, bits))
        if name is None:
            raise EmitError(f"{self.function.name}: the profile has no function to {way} {bits} bits of a {kind}")
        return name

    def board_place(self, field):
        """The C of the place an access of one of the board's memories is given: the address, or, for what lies a fixed
        distance from the place the code holds (a tile's colour), that place"""
        kind, _, address = field[:3]
        distance = next((far for far, neighbour in pointers.BOARD_NEIGHBOURS.values() if neighbour == kind), 0)
        if distance < 0:
            base, moved = address, -distance
            if isinstance(address, ir.Op) and address.name in ("add", "sub") and isinstance(address.args[1], ir.Const):
                base = address.args[0]
                moved += address.args[1].value if address.name == "add" else -address.args[1].value
            moved = pointers.signed(moved)
            address = ir.op("add" if moved > 0 else "sub", (base, ir.const(abs(moved), 16)), 16) if moved else base
        return self.printer.any(address).text

    def own_element(self, address, bits):
        """(C, signed, True) for an element of a table in work RAM the function's family names its own way
        ("scoped global" of the elements' type), read or written by index; None for any other access."""
        items = self.emitter.memory.family_items(self.global_family) if self.global_family else None
        parts = memory.based(address) if items else None
        if parts is None:
            return None
        item = items.get(parts[0])
        index = memory.element_index(parts[1], bits)
        if item is None or not item.indexed or item.bits != bits or index is None:
            return None
        return f"{item.c}[{self.exact(index)}]", item.signed, True

    def own_variable(self, address, bits):
        """(C, signed, True) for work RAM the function's family names its own way ("scoped global"): the
        variable, or the part of it a narrower access reads (AS8(tornado_kind) for its low byte); None
        when no such variable holds the whole access."""
        items = self.emitter.memory.family_items(self.global_family) if self.global_family else None
        if not items:
            return None
        item = items.get(address)
        if item is not None and item.bits == bits:
            return (f"{item.c}[0]" if item.indexed else item.c), item.signed, True
        overlay = self.emitter.memory.family_items(self.global_family, True).get((address, bits))
        if overlay is not None:
            return overlay.c, overlay.signed, True
        for start, item in items.items():
            if start <= address and address + bits // 8 <= start + item.bits // 8 and bits < item.bits:
                name = f"{item.c}[0]" if item.indexed else item.c
                return cprint.part(bits, name, address - start, item.bits, item.signed), False, True
        return None

    def own_bytes(self, address, bits):
        """(C, False, True) for work RAM an index on from a variable the function's family names its own way
        ("scoped global") and that is no array: RAM8(results_places_ADDRESS + index), the 2 players version's
        bonus_1_results reading its byte by the character; None otherwise, and without memory.ARRAYS_ONLY_INDEXED."""
        if not memory.ARRAYS_ONLY_INDEXED:
            return None
        items = self.emitter.memory.scoped.get(self.global_family) if self.global_family else None
        parts = memory.based(address) if items else None
        item = items.get(parts[0]) if parts is not None else None
        if item is None or item.indexed:
            return None
        return f"{memory.RAM_MACRO}{bits}({item.name}_ADDRESS + {self.exact(parts[1])})", False, True

    def family_splits(self, statement):
        """True for a store through an object of a family whose own field at that place is narrower than
        the store: the family's fields say more than a name the structure has for all those bytes (the
        timer objects' started and step, not the flags' low half)."""
        field = self.fields.get(id(statement))
        if field is None or field[0] not in pointers.STRUCTS:
            return False
        family = self.field_family(field)
        scoped = self.emitter.layouts.scoped_field(field[0], family, field[1]) if family is not None else None
        return scoped is not None and scoped[2] == field[1] and scoped[3] < statement.bits

    def split_store(self, statement):
        """A store over several named fields or variables at once, as one assignment each, when it writes
        a constant or copies the same fields from elsewhere: AS16(OBJECT(o)->sprite_offset_x) = 0xA00u is
        sprite_offset_x = 0 and sprite_offset_y = 0xA. None when the store is not that."""
        pieces = self.tiling(statement.address, statement.bits, id(statement))
        if pieces is None or len(pieces) < 2:
            return None
        value = statement.value
        while isinstance(value, ir.Op) and value.name in ("trunc", "fits") and value.bits == statement.bits:
            value = value.args[0]
        if isinstance(value, ir.Const):
            lines = []
            for start, bits, text in pieces:
                part = (value.value >> cpu.byte_shift(start, statement.bits // 8, bits // 8)) & ((1 << bits) - 1)
                signed = self.signed_pieces.get(text, False)
                lines.append(f"{text} = {cprint.signed_literal(part, bits) if signed else cprint.literal(part, bits)};")
            return lines
        if isinstance(value, ir.Load) and value.bits == statement.bits:
            sources = self.tiling(value.address, value.bits, id(value))
            if sources is not None and [piece[:2] for piece in sources] == [piece[:2] for piece in pieces]:
                return [f"{target} = {source};" for (_, _, target), (_, _, source) in zip(pieces, sources)]
        return None

    def tiling(self, address, bits, key):
        """The named fields or variables an access of 'bits' at 'address' covers exactly, one after the
        other, or the elements of an array it runs over (element_run): [(byte in the access, bits, C)], or
        None."""
        pieces = self.named_tiling(address, bits, key)
        if pieces is not None:
            return pieces
        run = self.element_run(address, bits, key)
        if run is None:
            return None
        for _, _, text, _, signed, _ in run:
            self.signed_pieces[text] = signed
        return [(position, width, text) for position, _, text, width, _, _ in run]

    def named_tiling(self, address, bits, key):
        """tiling() over the named fields or variables"""
        size = bits // 8
        pieces = []
        field = self.fields.get(key)
        if field is not None and field[0] in pointers.STRUCTS:
            struct, offset, base, base_offset, kind_family = field[:5]
            layouts = self.emitter.layouts
            family = self.field_family(field)
            element = field[6] if len(field) > 6 else None
            if element is not None:
                # an element of a field that is an array: from where that element is, by a constant number only
                width = self.array_width(struct, family, offset)
                if width is None or not isinstance(element, ir.Const):
                    return None
                offset += (element.value & 0xFFFFFFFF) * width
                field = field[:6]
            position = offset
            while position < offset + size:
                scoped = layouts.scoped_field(struct, family, position) if family else None
                if scoped is not None:
                    if scoped[2] != position:
                        return None
                    piece = scoped[3]
                else:
                    piece = layouts.fields.get(struct, {}).get(position)
                start, number = position, None
                if piece is None and scoped is None:
                    # (an element of a field that is an array, past its first: name[k])
                    for array_start, bits in layouts.fields.get(struct, {}).items():
                        elements = layouts.array_count(struct, array_start)
                        if elements and array_start < position < array_start + elements * (bits // 8) \
                                and (position - array_start) % (bits // 8) == 0:
                            start, number, piece = array_start, (position - array_start) // (bits // 8), bits
                            break
                if piece is None or position + piece // 8 > offset + size:
                    return None
                text, signed = self.field_access((struct, start, base, base_offset, kind_family) + field[5:], piece)
                if number is not None:
                    if not text.endswith("[0]"):
                        return None
                    text = f"{text[:-3]}[{number}]"
                self.signed_pieces[text] = signed
                pieces.append((position - offset, piece, text))
                position += piece // 8
            return pieces
        if (field is None or field[0] == "global") and memory.STATE_BLOCK_NUMBERS:
            numbered = block_numbers.tiling(self, address if field is None else field[1], bits)    # (step 7, views)
            if numbered is not None:
                return numbered
        start = memory.constant_address(address)
        if field is not None or start is None:
            return None
        position = start
        while position < start + size:
            piece = self.variable_at(position, bits)
            if piece is None or position + piece[1] // 8 > start + size or memory.bus_only(position, piece[1]):
                return None
            self.signed_pieces[piece[0]] = piece[2]
            pieces.append((position - start, piece[1], piece[0]))
            position += piece[1] // 8
        return pieces

    def element_run(self, address, bits, key):
        """The elements of an array an access of 'bits' reads or writes when it starts at one and runs on into
        the next ones (a sprite list's two halfwords at once, four characters of the LCD's text), as
        covering() gives pieces; None when it is not that. An element whose signedness is not known reads as
        a signed one, cast to its unsigned type."""
        found = self.memory(address, bits, key)
        pieces = cprint.element_run(found[0], bits) if found is not None else None
        if pieces is None:
            return None
        return [piece[:4] + (True if piece[4] is None else piece[4],) + piece[5:] for piece in pieces]

    def covering(self, address, bits, key):
        """The named fields or variables an access of 'bits' at 'address' reads or writes bytes of, one after
        the other, wholly or in part (an access that starts inside one, or runs on into the next), or the
        elements of an array it runs over (element_run): [(byte in the access, bytes, C, the field's bits, its
        signedness, byte in the field)], or None when some byte has no name."""
        pieces = self.named_covering(address, bits, key)
        return pieces if pieces is not None else self.element_run(address, bits, key)

    def named_covering(self, address, bits, key):
        """covering() over the named fields or variables"""
        size = bits // 8
        pieces = []
        field = self.fields.get(key)
        if field is not None and field[0] in pointers.STRUCTS:
            struct, offset, base, base_offset, kind_family = field[:5]
            layouts = self.emitter.layouts
            family = self.field_family(field)
            element = field[6] if len(field) > 6 else None
            if element is not None:
                # an element of a field that is an array: from where that element is, by a constant number only
                width = self.array_width(struct, family, offset)
                if width is None or not isinstance(element, ir.Const):
                    return None
                offset += (element.value & 0xFFFFFFFF) * width
                field = field[:6]
            position = offset
            while position < offset + size:
                scoped = layouts.scoped_field(struct, family, position) if family else None
                found = (scoped[2], scoped[3]) if scoped is not None else layouts.lookup(struct, position)
                number = None
                if found is None and scoped is None:
                    # (an element of a field that is an array, past its first: name[k])
                    for start, bits in layouts.fields.get(struct, {}).items():
                        elements = layouts.array_count(struct, start)
                        if elements and start <= position < start + elements * (bits // 8):
                            number = (position - start) // (bits // 8)
                            found = (start, bits)
                            break
                if found is None and scoped is None:
                    # (a field of a structure that is a member of this one, by where it is in this one)
                    _, inner, inner_position = layouts.member_target(struct, position)
                    held = layouts.lookup(inner, inner_position) if inner != struct else None
                    if held is not None:
                        found = (position - inner_position + held[0], held[1])
                if found is None:
                    return None
                start, width = found
                element_start = start + (number or 0) * (width // 8)
                count = min(element_start + width // 8, offset + size) - position
                if position == start and count * 8 < width and (
                        layouts.overlay(struct, start, count * 8) if scoped is None
                        else layouts.scoped_overlay(struct, family, start, count * 8)) is not None:
                    width = count * 8    # the narrower name its first bytes have (sprite_frame in part_list)
                text, signed = self.field_access((struct, start, base, base_offset, kind_family) + field[5:], width)
                if text.startswith(("AS", "AT")):
                    return None
                if number:
                    if not text.endswith("[0]"):
                        return None
                    text = f"{text[:-3]}[{number}]"
                pieces.append((position - offset, count, text, width, signed, position - element_start))
                position += count
            return pieces
        first = memory.constant_address(address)
        if field is not None or first is None:
            return None
        position = first
        while position < first + size:
            found = next((self.variable_at(start, bits) + (start,) for start in range(position, position - 4, -1)
                          if self.variable_at(start, bits) is not None
                          and start + self.variable_at(start, bits)[1] // 8 > position), None)
            if found is None or memory.bus_only(found[3], found[1]):
                return None
            text, width, signed, start = found
            count = min(start + width // 8, first + size) - position
            pieces.append((position - first, count, text, width, signed, position - start))
            position += count
        return pieces

    def composed_read(self, address, bits, key):
        """C for a read of the bytes of several named fields or variables at once (a long over two
        halfwords, a halfword from a field's second byte on), as those fields shifted into place and ORed:
        (uint32_t)OBJECT(o)->sprite_flags | (uint32_t)OBJECT(o)->sprite_frame << 16u. None when it is not
        that."""
        pieces = self.covering(address, bits, key)
        if pieces is None or len(pieces) < 2:
            return None
        terms = []
        for position, count, text, width, signed, within in pieces:
            value = f"({cprint.UNSIGNED[width]}){text}" if signed else text
            # (where the bytes sit in the field, and where they go in the access: the CPU's byte order)
            down = cpu.byte_shift(within, width // 8, count)
            up = cpu.byte_shift(position, bits // 8, count)
            if down:
                value = f"({value} >> {cprint.shift_count(down)})"
            if count * 8 < width - down:
                value = f"({value} & 0x{(1 << count * 8) - 1:X}u)"
            if position == count == 1 and width == 8 and bits == 16 and not signed \
                    and self.function.name in memory.BYTE_PAIRS:
                value = f"({value} << 8u)"
            elif up:
                cast = "" if cprint.PLAIN_C and up + count * 8 <= 16 else "(uint32_t)"    # (an int holds it)
                value = f"({cast}{value} << {cprint.shift_count(up)})"
            terms.append(value)
        return "(" + " | ".join(terms) + ")"

    def composed_store(self, statement):
        """A store over the bytes of several named fields or variables, or over a part of one, as one
        assignment each: the whole ones get their bytes of the value, the others keep the bytes the store
        does not reach. None when some byte has no name."""
        pieces = self.covering(statement.address, statement.bits, id(statement))
        if pieces is None:
            return None
        value = statement.value
        while isinstance(value, ir.Op) and value.name in ("trunc", "fits") and value.bits == statement.bits:
            value = value.args[0]
        lines = []
        if isinstance(value, ir.Const):
            text = None
        else:
            text = self.expr(value)
            narrow = cprint.narrow_cast(text)
            if narrow is not None and cpu.current.byte_order == "little" \
                    and all(not within and (position * 8 >= narrow or (position == 0 and count * 8 == width == narrow))
                            for position, count, target, width, signed, within in pieces):
                # a value narrower than the store (its first field's width): that field takes it, the others 0
                return [f"{target} = {text if position == 0 else '0u'};"
                        for position, count, target, width, signed, within in pieces]
            if len(pieces) > 1 and not re.fullmatch(r"\w+", text):
                # (the value once, before its bytes go to their fields: named after the first of them and
                # the access, bounce_direction_halfword)
                first = re.split(r"->|\.", pieces[0][2])[-1]
                element = re.fullmatch(r"(\w+)\[\w+\]", first)
                if element is not None and self.emitter.state_pointer(element[1]):
                    # (an element through a link into the state, by the link's name: page_register[0], page_register)
                    first = element[1]
                # (an array's element by its array's name and number: time_difficulty[2], time_difficulty_2)
                first = re.sub(r"\[(\w+)\]", r"_\1", first)
                if memory.RAM_ELEMENT is not None:
                    # (or written NAME(index), memory.RAM_ELEMENT's: turtle_inputs(0), turtle_inputs_0)
                    first = re.sub(r"\((\w+)\)$", r"_\1", first)
                named = re.fullmatch(r"\w+\[(\w+) \+ .*\]", first) if memory.BOARD_INDEXED_VALUES else None
                if named is not None and named[1] in memory.array_names.values():
                    # (a value of an array of the board's areas by a number from a named one, by that name:
                    # registers[nbg0_scroll_x + other_layer * 2u], nbg0_scroll_x; memory.BOARD_INDEXED_VALUES)
                    first = named[1]
                if not re.fullmatch(r"\w+", first):
                    # (an element of a view of an address, or of an array by a worked-out number, by the view's
                    # or the array's name: SPRITE_WORDS(p)[0], sprite_words; NBG0_SCROLL_X[layer * 2u], nbg0_scroll_x)
                    # (the view first: PAGE_SELECT(current_object->road_surface.page_register)[0], page_select)
                    view = re.match(r"([A-Za-z_]\w*)[(\[]", pieces[0][2]) or \
                        re.match(r"([A-Za-z_]\w*)[(\[]", re.split(r"->|\.", pieces[0][2])[-1])
                    first = view[1].lower() if view else "value"
                temp = self.fresh(f"{first}_{ {8: 'byte', 16: 'halfword', 32: 'long'}[statement.bits] }")
                lines.append(f"{temp} = {text};")
                text = temp
        for position, count, target, width, signed, within in pieces:
            mask = (1 << count * 8) - 1
            whole = not within and count * 8 == width
            # (where the bytes go in the field, and where they come from in the value: the CPU's byte order)
            down = cpu.byte_shift(within, width // 8, count)
            up = cpu.byte_shift(position, statement.bits // 8, count)
            keep = ~(mask << down) & ((1 << width) - 1)
            # (NARROW_STORE_PARTS: bytes above a value widened from fewer bits are 0)
            narrow = NARROW_STORE_PARTS and isinstance(value, ir.Op) and value.name == "zext" \
                and up >= value.args[0].bits
            if text is None or narrow:
                part = (value.value >> up) & mask if text is None else 0
                if whole:
                    literal = cprint.signed_literal(part, width) if signed else cprint.literal(part, width)
                    lines.append(f"{target} = {literal};")
                elif part == 0:
                    lines.append(f"{target} &= 0x{keep:X}u;")
                else:
                    lines.append(f"{target} = ({target} & 0x{keep:X}u) | 0x{part << down:X}u;")
                continue
            part = text if not up else f"({text} >> {cprint.shift_count(up)})"
            if whole:
                lines.append(f"{target} = ({cprint.UNSIGNED[width]}){part};")
                continue
            shifted = f"({part} & 0x{mask:X}u)" if not down \
                else f"(({part} & 0x{mask:X}u) << {cprint.shift_count(down)})"
            lines.append(f"{target} = ({target} & 0x{keep:X}u) | {shifted};")
        return lines

    def variable_at(self, address, bits=None):
        """(C, bits, signed) of the variable that starts at a work RAM address, or of the element of an
        array that does, or of the board's variable at an address of its plain memories (io lines there: the
        bookkeeping's halfwords in the RAM the sound program shares); None if none does."""
        if bits is not None and memory.all_blocks() and memory.STATE is not None:
            for block_addr, member, structure, count in memory.all_blocks():
                if structure is None:
                    continue
                block_size = pointers.STRUCTS.get(structure, 0)
                if block_size == 0 or not (block_addr <= address < block_addr + block_size * count):
                    continue
                element_index = (address - block_addr) // block_size
                element_offset = (address - block_addr) % block_size
                if element_index >= count:
                    continue
                prefix = (f"{memory.block_owner(block_addr)}->{member}." if count == 1
                          else f"{memory.block_owner(block_addr)}->{member}"
                               f"[{memory.record_index(member, element_index, structure)}].")
                result = self.layout_lvalue(structure, element_offset, bits // 8, prefix)
                if result is not None and result[1][0] == "scalar":
                    return result[0], result[1][1], result[1][2]
                for length in (4, 2, 1):
                    if length >= bits // 8:
                        continue
                    narrower = self.layout_lvalue(structure, element_offset, length, prefix)
                    if narrower is not None and narrower[1][0] == "scalar":
                        return narrower[0], narrower[1][1], narrower[1][2]
        board = memory.plain_hardware(address)
        variables = self.emitter.memory.board if board else self.emitter.memory.variables
        scoped = self.emitter.memory.family_items(self.global_family) if self.global_family and not board else None
        if scoped and address in scoped:
            item = scoped[address]
            return (f"{item.c}[0]" if item.indexed else item.c), item.bits, item.signed
        memory_ = self.emitter.memory
        item = variables.get(address)
        if item is not None:
            return (memory_.indexed_text(variables, item, "0") if item.indexed else item.c), item.bits, item.signed
        for start in range(address - 1, address - 0x40, -1):
            item = variables.get(start)
            if item is None:
                continue
            if item.indexed and (address - start) % (item.bits // 8) == 0:
                return (memory_.indexed_text(variables, item, str((address - start) // (item.bits // 8))), item.bits,
                        item.signed)
            return None
        return None

    def local_hint(self, variables, root, items):
        """A name for a local variable from what it holds: an object or a player the code reads fields
        through, else the field all its values are read from. None when nothing says."""
        if not hasattr(self, "_through"):
            # the structures each web points at, from the fields read and written through it
            self._through = {}
            for hit in self.fields.values():
                # (a run of values is no name for what walks it: the walk keeps its own)
                if hit[0] in pointers.STRUCTS and hit[0] not in pointers.ELEMENTS and isinstance(hit[2], ir.Reg):
                    for definition in variables.uses.get(id(hit[2]), ()):
                        self._through.setdefault(variables.webs.find(definition), set()).add(hit[0])
        # a player's block set from its address: by the player's number (player_2), not the order
        first, size, count = pointers.PLAYERS
        blocks = set()
        for item in items:
            statement = variables.statement_of(item[1]) if item[0] == "def" else None
            if not isinstance(statement, ir.SetReg) or not isinstance(statement.value, ir.Const) \
                    or not first <= statement.value.value < first + size * count \
                    or (statement.value.value - first) % size:
                blocks = None
                break
            blocks.add((statement.value.value - first) // size + 1)
        if blocks is not None and len(blocks) == 1:
            return self.emitter.local_name(f"player_{blocks.pop()}")
        structs = self._through.get(root, set())
        if len(structs) == 1:
            return self.emitter.local_name(self.member_local(next(iter(structs))))
        if self.emitter.handbacks:
            # (a web of what calls hand back in a register their callee takes as another value, handback lines: the
            # result's name, palette_words for race_car_put_frame's R13)
            handed = {self.handback_name(variables.statement_of(item[1]), item[2]) if item[0] == "def" else None
                      for item in items}
            if len(handed) == 1 and None not in handed:
                return self.emitter.local_name(handed.pop())
        sources = set()
        for item in items:
            if item[0] != "def":
                sources = None
                break
            statement = variables.statement_of(item[1])
            if not isinstance(statement, ir.SetReg):
                sources = None
                break
            value = statement.value
            while isinstance(value, ir.Op) and value.name in ("zext", "fits", "trunc", "sext"):
                value = value.args[0]
            name = self.read_field_name(value, statement) if isinstance(value, ir.Load) else None
            if name is None:
                sources = None
                break
            sources.add(name)
        if sources is not None and len(sources) == 1:
            return self.emitter.local_name(self.member_local(sources.pop()))
        passed = self.passed_name(variables, root, items)
        if passed is None and NAMES_BY_STORES:
            stored = self.stored_names(variables).get(root, set())
            if len(stored) == 1 and None not in stored:
                return self.emitter.local_name(next(iter(stored)))
        if passed is None and self.counts_loop(variables, items):
            return self.emitter.local_name(COUNTER_NAME)
        if passed is None and NAMES_BY_COMPARISONS:
            compared = self.compared_names(variables).get(root, set())
            if len(compared) == 1:
                return self.emitter.local_name(next(iter(compared)))
        return passed

    def counts_loop(self, variables, items):
        """True for a web an instruction of COUNTER_SITES writes (the 68000's dbcc: the count of a loop)."""
        if not COUNTER_SITES:
            return False
        if not hasattr(self, "_counter_defs"):
            self._counter_defs = {id(statement) for block in self.function.blocks.values()
                                  for statement in block.statements
                                  if isinstance(statement, ir.SetReg) and getattr(statement, "origin", None) in COUNTER_SITES}
        return any(item[0] == "def" and item[1] in self._counter_defs for item in items)

    def compared_names(self, variables):
        """{web: the names of the fields of structures its values are compared with} (NAMES_BY_COMPARISONS): a
        value compared with an object's screen x only is a screen x."""
        if not hasattr(self, "_compared"):
            self._compared = {}
            if not hasattr(self, "_temp_values"):
                self._temp_values = {statement.temp.name: (statement.value, statement)
                                     for block in self.function.blocks.values()
                                     for statement in block.statements if isinstance(statement, ir.SetTemp)}

            def stripped(node):
                while isinstance(node, ir.Op) and node.name in ("zext", "fits", "trunc", "sext"):
                    node = node.args[0]
                return node

            for block in self.function.blocks.values():
                for statement in block.statements + [block.end]:
                    for expression in ir.statement_expressions(statement):
                        for node in ir.walk(expression):
                            if not isinstance(node, ir.Op) or node.name not in COMPARISONS or len(node.args) != 2:
                                continue
                            for mine, other in (node.args, node.args[::-1]):
                                mine, other = stripped(mine), stripped(other)
                                if not isinstance(mine, ir.Reg):
                                    continue
                                where = statement
                                if isinstance(other, ir.Temp):
                                    other, where = self._temp_values.get(other.name, (None, None))
                                    other = stripped(other)
                                name = self.read_field_name(other, where) if isinstance(other, ir.Load) else None
                                if name is None:
                                    continue
                                for definition in variables.uses.get(id(mine), ()):
                                    self._compared.setdefault(variables.webs.find(definition), set()).add(name)
        return self._compared

    def stored_names(self, variables):
        """{web: the names of the fields its values are stored into} (NAMES_BY_STORES); None for a store of it
        anywhere else (a variable, a computed address): a web stored into one field only is what that field holds."""
        if not hasattr(self, "_stored"):
            self._stored = {}
            for block in self.function.blocks.values():
                for statement in block.statements:
                    if not isinstance(statement, ir.Store):
                        continue
                    value = statement.value
                    while isinstance(value, ir.Op) and value.name in ("zext", "fits", "trunc", "sext"):
                        value = value.args[0]
                    if not isinstance(value, ir.Reg):
                        continue
                    name = self.read_field_name(statement, statement) if id(statement) in self.fields else None
                    for definition in variables.uses.get(id(value), ()):
                        self._stored.setdefault(variables.webs.find(definition), set()).add(name)
        return self._stored

    def passed_name(self, variables, root, items):
        """The name of the parameter or result a web is passed as, or gets back from, in the calls that
        take it (symbols.txt), when they all have one and agree; also the function's own result it hands
        back. What a call hands back counts only where the function reads it, and a call that only hands
        the register back (it may leave it as it was) does not count at all: the dust offset R0 holds
        before queue_sprite_at_depth, which leaves a bucket head there that nothing reads, is no
        bucket_head."""
        if not hasattr(self, "_statement_ids"):
            self._statement_ids = {}
            for block in self.function.blocks.values():
                for statement in block.statements + [block.end]:
                    self._statement_ids[id(statement)] = statement
        found = set()
        register = root[2] if root[0] == "def" else root[1]
        definitions = set(items)
        # what the function itself does with the values says more than what it passes them on as: a web
        # its own expressions read takes no parameter's name (the tens digit build_ranking_display works
        # out is no piece_count because spawn_object_with_pieces finds it in R1 next)
        read_here = any(reaching & definitions for node, reaching in variables.uses.items()
                        if not NAMES_PAST_STORES or node not in self.stored_registers())
        # and what it puts in the register itself, more than what a call hands back in it
        own_values = any(item[0] == "entry" or not isinstance(self._statement_ids.get(item[1]), (ir.Call, ir.TailCall))
                         for item in items)
        for (statement_id, index), reaching in variables.implicit.items():
            if index != register or not reaching & definitions:
                continue
            statement = self._statement_ids.get(statement_id)
            if not self.really_reads(statement, index):
                continue    # a call that only hands the register back says nothing about what it held
            if read_here and not isinstance(statement, ir.Return):
                continue
            found |= self.names_at(statement, index)
        left = set()    # what calls that do not read the register leave in it, beside the function's own values
        for item in items:
            if item[0] != "def":
                continue
            statement = self._statement_ids.get(item[1])
            if own_values and isinstance(statement, (ir.Call, ir.TailCall)) \
                    and not self.really_reads(statement, register):
                left |= self.names_at(statement, register)
                continue
            if item in variables.read and not own_values:
                # what a call hands back, when the function reads it
                found |= self.names_at(statement, register)
        # the function's own value, and what a call leaves in the same register (boulder_roll's sound number,
        # then whatever find_floor leaves in R0): no one name for both, unless the call calls it what the rest
        # does (check_hit hands back the previous object of the list check_hits walks, as check_hits does)
        if left and left != found:
            return None
        # a call that takes it without a name for it (a value only passed on, a leftover) says nothing
        # either: the name of one call must not spread through chains of leftovers
        if None in found or len(found) != 1:
            return None
        return self.emitter.local_name(found.pop())

    def stored_registers(self):
        """The ids of the register nodes that are what a store writes, whole, and of those an assignment to the same
        register reads (NAMES_PAST_STORES): the value kept in memory as it is, or moved on from itself (pitch += step),
        which says nothing of what it is."""
        if not hasattr(self, "_stored_registers"):
            found = set()
            for block in self.function.blocks.values():
                for statement in block.statements:
                    if isinstance(statement, ir.Store):
                        value = statement.value
                        while isinstance(value, ir.Op) and value.name in ("zext", "fits", "trunc"):
                            value = value.args[0]
                        if isinstance(value, ir.Reg):
                            found.add(id(value))
                    elif isinstance(statement, ir.SetReg):
                        found |= {id(node) for node in ir.walk(statement.value)
                                  if isinstance(node, ir.Reg) and node.index == statement.index}
            self._stored_registers = found
        return self._stored_registers

    def names_at(self, statement, register):
        """Names symbols.txt gives 'register' where 'statement' passes it on: a call's parameters or
        results, a tail call's, and the function's own result at a return."""
        if isinstance(statement, ir.Return):
            if any(value[0] == "r" and value[1] == register for value in self.results) \
                    or (self.returned is not None and self.returned == ("r", register)):
                return {self.emitter.param_names.get((self.entry, register))}
            return set()
        if isinstance(statement, ir.TailCall):
            targets = [statement.target & 0xFFFFFF]
        elif isinstance(statement, ir.Call) and statement.slot is None:
            targets = [statement.target & 0xFFFFFF] if statement.target is not None else list(statement.choices)
        else:
            return set()
        return {self.emitter.param_names.get((self.emitter.resolve(target)[0], register)) for target in targets}

    def entry_hints(self):
        """{register: name} for the parameters and results symbols.txt gives no name (PARAMS_BY_USE), from what
        the function does with them: the one structure the function reads fields through it, else, for a value
        the function only passes on (its own code neither reads it nor sets it: what goes into the calls that
        take it and comes back from them), the name those functions give it, when they all have one and agree.
        The webs are the one with what the register holds at the start and, for a result, the ones that reach
        the function's end."""
        variables = self.vars
        if not hasattr(self, "_through_entry"):
            self._through_entry = {}
            for hit in self.fields.values():
                if hit[0] in pointers.STRUCTS and hit[0] not in pointers.ELEMENTS and isinstance(hit[2], ir.Reg):
                    for definition in variables.uses.get(id(hit[2]), ()):
                        self._through_entry.setdefault(variables.webs.find(definition), set()).add(hit[0])
        statements = {}
        returns = []
        for block in self.function.blocks.values():
            for statement in block.statements + [block.end]:
                statements[id(statement)] = statement
                if isinstance(statement, (ir.Return, ir.TailCall)):
                    returns.append(statement)
        members = {}
        for item in list(variables.webs.parent):
            members.setdefault(variables.webs.find(item), []).append(item)
        result_registers = {value[1] for value in self.results if value[0] == "r"}
        found = {}
        for value in self.params + self.results:
            if value[0] != "r" or value[1] in found:
                continue
            register = value[1]
            roots = set()
            if ("entry", register) in variables.webs.parent:
                roots.add(variables.webs.find(("entry", register)))
            if register in result_registers:
                for statement in returns:
                    for definition in variables.implicit.get((id(statement), register), ()):
                        roots.add(variables.webs.find(definition))
            items = [item for root in roots for item in members.get(root, [root])]
            if not items:
                continue
            # (what "local" lines call its webs, when they agree: every site's name, not the first one found, which
            # would hang on the order the webs' items come in)
            chosen = {variables.chosen.get((spot, value)) for spot, value, _ in variables.sites(register, items)} - {None}
            if len(chosen) > 1 and register in result_registers:
                # (for a result, the names of what reaches the function's end, when those agree)
                ends = [definition for statement in returns
                        for definition in variables.implicit.get((id(statement), register), ())]
                chosen = {variables.chosen.get((spot, value))
                          for spot, value, _ in variables.sites(register, ends)} - {None}
            if len(chosen) == 1:
                found[register] = next(iter(chosen))
                continue
            structs = set()
            for root in roots:
                structs |= self._through_entry.get(root, set())
            if len(structs) == 1:
                name = self.emitter.local_name(next(iter(structs)))
                if name is not None:
                    found[register] = name
                continue
            if structs:
                continue
            definitions = set(items)
            if any(reaching & definitions for reaching in variables.uses.values()):
                # (its own code reads it: what it is there says more than a call's name; the one field it
                # goes into, with NAMES_BY_STORES)
                stored = set()
                for root in roots:
                    stored |= self.stored_names(variables).get(root, {None}) if NAMES_BY_STORES else {None}
                name = None
                if len(stored) == 1 and None not in stored:
                    name = self.emitter.local_name(next(iter(stored)))
                elif self.counts_loop(variables, items):
                    name = self.emitter.local_name(COUNTER_NAME)
                elif NAMES_BY_COMPARISONS and register not in result_registers:
                    # (not for a result: what a function hands back in a register it also works with is too
                    # many things for one comparison to name)
                    compared = set()
                    for root in roots:
                        compared |= self.compared_names(variables).get(root, set())
                    name = self.emitter.local_name(next(iter(compared))) if len(compared) == 1 else None
                if name is not None:
                    found[register] = name
                continue
            names = set()
            plumbing = True
            for item in items:
                if item[0] == "entry":
                    continue
                statement = statements.get(item[1])
                if not isinstance(statement, (ir.Call, ir.TailCall)) or statement.target is None and (
                        isinstance(statement, ir.TailCall) or statement.slot is not None):
                    plumbing = False    # (its own code sets it, or a call through memory leaves it)
                    break
                names |= self.names_at(statement, register)
            if not plumbing:
                continue
            for (statement_id, index), reaching in variables.implicit.items():
                if index != register or not reaching & definitions:
                    continue
                statement = statements.get(statement_id)
                if isinstance(statement, ir.Return):
                    continue    # (the function's own result: the name being worked out)
                if isinstance(statement, (ir.Call, ir.TailCall)) and statement.target is None and (
                        isinstance(statement, ir.TailCall) or statement.slot is not None):
                    plumbing = False
                elif isinstance(statement, ir.TailCall) or (isinstance(statement, ir.Call)
                                                            and self.really_reads(statement, index)):
                    names |= self.names_at(statement, register)
                elif not isinstance(statement, ir.Call):
                    plumbing = False
            if plumbing and len(names) == 1 and None not in names:
                name = self.emitter.local_name(names.pop())
                if name is not None:
                    found[register] = name
        return found

    def passed_names(self):
        """{(function called, register): the names of this function's variables it passes in the register} for
        PARAMS_BY_USE's names from the callers: a variable named for what it holds by its name, a constant by
        CONSTANT_PASSED, anything else (a variable still named after the register) by None."""
        variables = self.vars
        members = {}
        for item in list(variables.webs.parent):
            members.setdefault(variables.webs.find(item), []).append(item)
        statements = {}
        for block in self.function.blocks.values():
            for statement in block.statements + [block.end]:
                statements[id(statement)] = statement
        plain = re.compile(r"(?:p_)?(?:" + "|".join(sorted({cpu.variable_name(index) for index in range(64)}, key=len,
                                                           reverse=True)) + r")(?:_\d+)?|ignored(?:\d+)?(?:_\d+)?")
        found = {}
        for (statement_id, register), reaching in variables.implicit.items():
            statement = statements.get(statement_id)
            if isinstance(statement, ir.TailCall) and statement.target is not None:
                targets = [statement.target & 0xFFFFFF]
            elif isinstance(statement, ir.Call) and statement.slot is None:
                targets = [statement.target & 0xFFFFFF] if statement.target is not None else list(statement.choices)
            else:
                continue
            names = set()
            for definition in reaching:
                root = variables.webs.find(definition)
                name = variables.names.get(root)
                constant = all(item[0] == "def" and isinstance(statements.get(item[1]), ir.SetReg)
                               and isinstance(statements[item[1]].value, ir.Const)
                               for item in members.get(root, [root]))
                names.add(CONSTANT_PASSED if constant else None if name is None or plain.fullmatch(name) else name)
            for target in targets:
                found.setdefault((self.emitter.resolve(target)[0], register), set()).update(names)
        return found

    def callees(self):
        """The functions this one calls or goes on in."""
        found = set()
        for block in self.function.blocks.values():
            for statement in block.statements + [block.end]:
                if isinstance(statement, ir.TailCall) and statement.target is not None:
                    found.add(self.emitter.resolve(statement.target & 0xFFFFFF)[0])
                elif isinstance(statement, ir.Call) and statement.slot is None:
                    targets = [statement.target & 0xFFFFFF] if statement.target is not None else list(statement.choices)
                    found |= {self.emitter.resolve(target)[0] for target in targets}
        return found

    def own_object(self):
        """{id(statement): registers that point at the object the function's code runs on, before it}: the
        object loop's (OWN_OBJECT: R20 and R23) when the function starts, and copies of them."""
        blocks = self.function.blocks
        own = set(OWN_OBJECT)
        if pointers.HINTS_OVER_FAMILY:
            # (a parameter symbols.txt says points at another family's object is not the function's object)
            for index, kind in self.emitter.param_kinds.get(self.function.entry, {}).items():
                if pointers.family_of(kind) not in (None, self.family):
                    own.discard(index)
        start = {self.function.entry: frozenset(own)}
        pending = [self.function.entry]
        before = {}
        while pending:
            label = pending.pop()
            current = set(start[label])
            block = blocks[label]
            for statement in block.statements + [block.end]:
                before[id(statement)] = frozenset(current)
                if isinstance(statement, ir.SetReg):
                    value = statement.value
                    if isinstance(value, ir.Reg) and value.index in current:
                        current.add(statement.index)
                    elif OWN_THROUGH_STACK and isinstance(value, ir.Stack) and ("stack", value.offset) in current:
                        current.add(statement.index)    # (put back from where the function kept it)
                    else:
                        current.discard(statement.index)
                elif OWN_THROUGH_STACK and isinstance(statement, ir.SetStack):
                    # (the object kept on the function's stack while a call uses the register: PUSH IX ... POP IX)
                    if isinstance(statement.value, ir.Reg) and statement.value.index in current:
                        current.add(("stack", statement.offset))
                    else:
                        current.discard(("stack", statement.offset))
                elif isinstance(statement, (ir.Call, ir.Effect)):
                    before_call = set(current)
                    current -= {variable[1] for variable in self.emitter.flow.statement_writes(statement)
                                if variable[0] == "r"}
                    restored = self.emitter.restores_current(statement.target & 0xFFFFFF) \
                        if isinstance(statement, ir.Call) and statement.target is not None else (None, None)
                    # the object loop's cursor as it was on some way out, and the current object set from it
                    # (current_object = object_cursor at the end) or left as it was
                    if restored[1] == "kept" and 23 in before_call:
                        current.add(23)
                        if restored[0] == "cursor" or (restored[0] == "mixed" and 20 in before_call):
                            current.add(20)
            for successor in block.successors():
                merged = frozenset(current) if successor not in start else start[successor] & frozenset(current)
                if merged != start.get(successor):
                    start[successor] = merged
                    pending.append(successor)
        return before

    def field_lvalue(self, field, bits):
        return self.field_access(field, bits)[0]

    def member_array_path(self, struct, offset):
        """(member path, array field name, signed, element bits) for an element of an array field of a
        structure that is a member of 'struct' (pointers.MEMBERS), at 'offset' bytes into 'struct'; None
        otherwise."""
        members = pointers.MEMBERS.get(struct)
        if not members:
            return None
        layouts = self.emitter.layouts
        for start, (name, inner, count) in members.items():
            inner_size = pointers.STRUCTS.get(inner)
            if not inner_size:
                continue
            count = 1 if count is None else int(count)
            if not start <= offset < start + inner_size * count:
                continue
            member_number = (offset - start) // inner_size
            if member_number >= count:
                continue
            inner_offset = (offset - start) % inner_size
            for (array_struct, field_start), (element_bits, element_count) in pointers.FIELD_ARRAYS.items():
                if array_struct != inner or inner_offset != field_start:
                    continue
                array_name = layouts.names.get(inner, {}).get(field_start)
                if array_name is None or array_name.startswith(("unk_", "var_")):
                    continue
                signed = layouts.signed.get(inner, {}).get(field_start, False)
                path = name + (f"[{member_number}]" if count > 1 else "")
                return path, array_name, signed, element_bits
        return None

    def field_access(self, field, bits):
        """(C, signed) for an access of 'bits' to a field: by the name of the family's own field when the
        function's object is accessed, or the structure's; a name that holds exactly those bytes first."""
        struct, offset, base, base_offset, _ = field[:5]
        if bits == 16 and memory.HALF_AREAS and struct in pointers.ELEMENTS and memory.half_kind(struct):
            bits = 8    # (the halfword of a byte of a memory of HALF_AREAS: the byte, as memory() has it)
        index = field[5] if len(field) > 5 else None
        element_number = field[6] if len(field) > 6 else None    # (an element of a field that is an array)
        after = field[7] if len(field) > 7 else None    # ((struct, member): the records that follow a record of it)
        if pointers.REVERSED and pointers.ELEMENT_READS and struct in pointers.ELEMENTS:
            return self.element_read(struct, offset, base, base_offset, index, bits)
        family = self.field_family(field)
        layouts = self.emitter.layouts
        below_member = False    # (a record inside the structure below a kept pointer's: by its path, then '.')
        behind_record = False    # (a record behind a walking pointer's: name[-k], then '.')
        if base_offset and isinstance(base, ir.Op) and base.name == "add" and isinstance(base.args[0], ir.Const):
            # a constant place in the structure plus the rest: the structure's own address plus the rest
            base = ir.op("add", (ir.Const((base.args[0].value - base_offset) & 0xFFFFFFFF), base.args[1]), 32)
            base_offset = 0
        table = pointers.record_table_name(base.value & 0xFFFFFF) if isinstance(base, ir.Const) else None
        block = state_block(base.value & 0xFFFFFF, struct) \
            if isinstance(base, ir.Const) and not base_offset and table is None else None
        if block is not None and block[1] is None and index is not None:
            block = None    # (records counted on from a block that is one: by its address)
        if block is None and table is None and not isinstance(base, ir.Const) and not base_offset and index is None:
            # a pointer at the start of a structure the game's state holds only one of: that block, as a
            # constant address of it is (test_mode_game_assignments_time's current_object: game->eeprom)
            only = only_block(struct)
            held = self.kept_node(base)
            if only is not None and (held is None or held[1] != struct):
                block = only
        walking = isinstance(base, ir.Reg) and self.own_web(base) and self.vars.use_name(base) in self.walks
        held = self.kept_node(base) if (not base_offset or walking) and table is None and block is None else None
        kept = held is not None and held[1] == struct
        if not kept and isinstance(base, ir.Stack) and pointers.SLOTS and table is None and block is None \
                and self.slot_kind(base.offset) == struct and self.slot_record(base.offset) == (struct, base_offset):
            held, kept = (self.slot_name(base), struct), True    # (through a pointer kept on the stack)
        if not kept and isinstance(base, ir.Temp) and not base_offset and table is None and block is None \
                and memory.ROM_TEMPS and self.emitter.ram_fields and self.temp_kind(base) == struct:
            held, kept = (self.temp_name(base), struct), True    # (a state link's pointer the temporary holds)
        if after is not None and held is not None and held[1] == after[0]:
            # (a record of the ones that follow the record a pointer the C keeps points at, by its number:
            # frames->pieces[0].sprite)
            held, kept = (f"{held[0]}->{after[1]}", struct), True
        if not kept and (self.emitter.rom_fields or self.emitter.record_fields or self.emitter.global_fields) \
                and table is None \
                and block is None and not base_offset \
                and isinstance(base, ir.Load):
            place = self.memory(base.address, base.bits, id(base))
            if place is not None:
                rom = self.rom_field(place[0])
                if rom is not None:
                    # (the field's own family is not the one of the record it points at, 'family')
                    base_text, rom_family, member, fstruct, _fbias = rom
                    if fstruct == struct:
                        held = (self.rom_host(base_text, rom_family, member), struct)
                        kept = True
                    elif self.emitter.rom_aliases.get((rom_family, member), (None, None))[1] == struct:
                        held = (self.rom_host(base_text, rom_family, self.emitter.rom_aliases[(rom_family, member)][0]),
                                struct)
                        kept = True
        if not kept and table is None and block is None and not base_offset:
            # through a pointer a table of links holds (sprite_animations[animation]->frame_time)
            link = self.link_element(base)
            if link is not None and link[1] == struct:
                held, kept = link, True
        if not kept and table is None and block is None and not base_offset and index is None:
            # (by its number: memory.STATE_OFFSET_TABLES; a record of an array of the board's by the variable that
            # holds its number: memory.BOARD_BLOCKS)
            native = state_tables.record(self, base, struct) or block_numbers.record(self, base, struct)
            block = (native[1:], None) if native is not None else None
        if table is not None:
            # a table of records by its name: hud_gauge_positions_3p[player].y
            pointer = table[0]
        elif kept:
            # through a pointer the C keeps (current_object->handler, object->state)
            pointer = held[0]
            behind = self.walk_record(base.index) if walking else 0
            if behind:
                # (a record behind the one the C pointer, which follows the V70's, is at: digit_record[-1].width)
                if index is not None:
                    raise SystemExit(f"STATE_WALK_RECORDS: {self.function.name}: a record by its number behind {pointer}")
                pointer, behind_record = f"{pointer}[{-behind}]", True
                self.emitter.walk_records_used.add(self.function.name)
        elif block is not None:
            # a block of the game's state (game->screen_1.unpack_state), a record of one by its number
            # (game->race_copies[player].model)
            pointer = block[0]
        elif index is not None and pointers.REVERSED and struct not in pointers.ELEMENTS:
            # records one after another run the other way in the host's memory (pointers.REVERSED): the one
            # 'index' records on is reached by moving the pointer, ANIMATION_FRAME(frame - 0xAu)->attack_box
            size = pointers.STRUCTS[struct]
            start = self.printer.any(base).text
            if isinstance(index, ir.Const):
                moved = pointers.signed((index.value & 0xFFFFFFFF) * size - base_offset)
                pointer = f"{struct.upper()}({start})" if not moved else \
                    f"{struct.upper()}({start} {'+' if moved > 0 else '-'} 0x{abs(moved):X}u)"
            else:
                number = self.record_number(index)
                if not re.fullmatch(r"[\w()]+", number):
                    number = f"({number})"
                moved = f" - 0x{base_offset:X}u" if base_offset else ""
                pointer = f"{struct.upper()}({start} + {number} * 0x{size:X}u{moved})"
            index = None
        else:
            distance = -base_offset
            if struct in pointers.BOARD_STRUCTS and isinstance(index, ir.Const):
                # a memory of the board's: the record the whole address the code puts on the bus reaches, as the
                # bus decodes it (SPRITE_WORDS(sprite_entry + 0x3000u)[0], not SPRITE_WORDS(sprite_entry)[6144],
                # which would step past the memory's end where the bus goes round)
                count = index.value & 0xFFFFFFFF
                distance += (count - (1 << 32) if count & 0x80000000 else count) * pointers.STRUCTS[struct]
                index = None
            elif pointers.RECORDS_BY_ADDRESS and struct in pointers.ROM_STRUCTS and index is not None:
                # a record of the cartridge by its number, through a number the C does not keep: the record at
                # the address the code works out (ROMBYTE(entry - 0x1u)->Value, not ROMBYTE(entry)[-1].Value),
                # as each record is found by its own address in the game's assets, which keep no neighbours
                size = pointers.STRUCTS[struct]
                if isinstance(index, ir.Const):
                    count = index.value & 0xFFFFFFFF
                    distance += (count - (1 << 32) if count & 0x80000000 else count) * size
                else:
                    scaled = index if size == 1 else ir.op("mul", (index, ir.Const(size, index.bits)), index.bits)
                    if scaled.bits < base.bits:
                        scaled = ir.op("zext", (scaled,), base.bits)
                    base = ir.op("add", (base, scaled), base.bits)
                index = None
            moved_base, moved_by = base, 0
            if memory.STATE_BELOW and isinstance(base, ir.Op) and base.name in ("add", "sub") \
                    and isinstance(base.args[1], ir.Const) and isinstance(base.args[0], ir.Reg):
                moved_base = base.args[0]
                moved_by = base.args[1].value & 0xFFFFFFFF
                moved_by -= (1 << 32) if moved_by & 0x80000000 else 0
                moved_by = -moved_by if base.name == "sub" else moved_by
            above = self.kept_node(moved_base) if memory.STATE_BELOW and distance + moved_by < 0 else None
            below = self.below_record(above[0], above[1], distance + moved_by, struct) if above is not None else None
            if below is not None and below.startswith("&") and index is None:
                # (a record inside the structure below: object_area_of(screen)->object_lists[1].count)
                pointer, below_member = below[1:], True
            elif below is not None and not below.startswith("&"):
                # (the structure below the one a pointer the C keeps points at: object_area_of(screen))
                pointer = below
            elif self.page_pointer(base, struct, distance) is not None:
                # (a field of a paged record through the page of a pointer the C keeps: sequence_player->bank)
                pointer = self.page_pointer(base, struct, distance)
            elif index is None and struct not in pointers.ELEMENTS \
                    and made_places.pointer(self, base, struct, base_offset) is not None:
                # (through the pointer the number was made from, screen->accepted_players[player], or in the record
                # it was the address of, game->race_copies[racer].state.stage)
                pointer, below_member = made_places.pointer(self, base, struct, base_offset)
            elif memory.SLOT_ELEMENT_POINTERS and slot_elements.number(self, base, distance, struct) is not None:
                # (through a stack slot that keeps a pointer into the array: scroll_bottom[-1], SLOT_ELEMENT_POINTERS)
                number = slot_elements.number(self, base, distance, struct)
                pointer, index = self.slot_name(base), ir.Const(number & 0xFFFFFFFF, 32)
            elif distance:
                start = self.printer.wrap(self.printer.any(base), cprint.ADD)
                pointer = f"{struct.upper()}({start} {'+' if distance > 0 else '-'} 0x{abs(distance):X}u)"
            elif self.mixed_board_access(base) is not None \
                    and self.mixed_board_access(base)[1] == struct:
                # (through a variable's number that holds a pointer into an array of the board's areas, read
                # whole: the host's pointer, world->test_mode_blink_address[0])
                pointer = self.mixed_board_access(base)[0]
            elif memory.BOARD_POINTERS and self.array_link(base, struct) is not None:
                # (a link into an array of the board's areas put to its page: the value it names,
                # ARRAY_LINK(video->text_layer, x)[0], video->text_layer[TEXT_CELL(0, 51)])
                linked = self.array_link(base, struct)
                pointer = f"({linked})" if linked.startswith("&") else linked
            elif memory.STATE_RING_SHIFTS and self.ring_shift_text(base) is not None:
                pointer = self.ring_shift_text(base)    # (a ring's record moved: memory.STATE_RING_SHIFTS)
            elif self.ring_record(base, struct) is not None:
                # (a record of a ring of the state's by its index: screen->road_segments[i].half_width)
                pointer, below_member = self.ring_record(base, struct), True
            elif state_arrays.indexed_place(self, base, struct) is not None:
                # (an array of values of the state's by a number of its values: sound->screen_1_channel_controls[i])
                pointer = f"({state_arrays.indexed_place(self, base, struct)})"
            else:
                pointer = f"{struct.upper()}({self.printer.any(base).text})"
        if element_number is None and offset not in layouts.fields.get(struct, {}):
            for (array_struct, start), (element_bits, count) in pointers.FIELD_ARRAYS.items():
                width = element_bits // 8
                if array_struct == struct and count and start < offset < start + count * width:
                    # a constant place inside a field that is an array: its element (lcd_text[4], and
                    # AS32(lcd_text[4]) for the four characters written at once)
                    element_number = ir.Const((offset - start) // width, 32)
                    offset = start + (offset - start) % width
                    break
        if struct in self.emitter.link_records:
            # (a record the loader makes native, memory.ROM_LINK_RECORDS: reached through a pointer the C keeps or
            # a table of them, each member at its own width; the chips' bytes are not its)
            if not kept and table is None and getattr(self, "printing", False):
                # (while the C is written: the typing of the locals before it asks for the text of any load)
                raise SystemExit(f"ROM_LINK_RECORDS: {self.function.name}: a struct {struct} reached from a number, "
                                 f"{pointer}->{layouts.names.get(struct, {}).get(offset, offset)}")
            # (a structure of plain values inside it is as the chips have it: read at any width, if inside it)
            inside = any(what == "inside" and start <= offset
                         and offset + bits // 8 <= start + pointers.STRUCTS[detail[0]]
                         for _name, start, what, detail, _count in self.emitter.link_records[struct])
            if not inside and layouts.fields.get(struct, {}).get(offset) != bits \
                    and not native_halves.takes(struct, offset, bits, layouts.names.get(struct, {})) \
                    and not cell_records.takes(struct, offset, bits):    # (v9k; t9e)
                raise SystemExit(f"ROM_LINK_RECORDS: {self.function.name}: struct {struct}'s member at {offset:X} read "
                                 f"as {bits} bits")
            if text_cells.SPLIT and getattr(self, "printing", False):
                text_cells.member_read(self, struct, offset)    # (an attribute byte split, TEXT_CELL_CALLS, t9b)
            if cell_records.MEMBERS and getattr(self, "printing", False):
                cell_records.member_read(self, struct)    # (two cells split, CELL_RECORDS, step 9 t9e)
        element = struct in pointers.ELEMENTS
        if below_member or behind_record:
            member = "."
        elif kept:
            if index is not None:
                distance = memory.record_distance(struct, index.value & 0xFFFFFFFF) \
                    if memory.BOARD_RECORD_DISTANCES and isinstance(index, ir.Const) else None
                pointer = f"{pointer}[{distance or self.record_number(index)}]"
                member = "."
            elif element:
                pointer = f"{pointer}[0]"    # (a pointer to an array of values: the value it points at)
            else:
                member = "->"
        elif block is not None:
            if block[1] is not None:
                number = self.record_number(index)
                first = block[1]
                pointer += f"[{number}]" if not first else f"[{first}]" if number == "0" else f"[{first} + {number}]"
            member = "."
        elif index is not None or element or table is not None:
            # a record (or an element) by its number: STRUCT(p)[i].field, NAME(p)[i]
            pointer = f"{pointer}[{self.record_number(index)}]"
            if element and pointer.startswith("(&") and pointer.endswith(")[0]") and pointer.count("(&") == 1:
                pointer = pointer[2:-4]    # (the value a constant place of an array names: video->text_layer[...])
            member = "" if element else "."
        else:
            member = "->"
        if element_number is not None:
            member_array = self.member_array_path(struct, offset)
            if member_array is not None and member_array[3] == bits:
                path, array_name, signed, _ = member_array
                return f"{pointer}{member}{path}.{array_name}[{self.record_number(element_number)}]", signed
        found = layouts.lookup(struct, offset)
        if found is None and not element:
            path, inner, inner_offset = layouts.member_target(struct, offset)
            if inner != struct:
                # a place inside a structure that is a member of this one: by the member's own field
                # (screen->mixer_values.colour_offset_select, a byte of it a part)
                member, struct, offset, family = f"{member}{path}.", inner, inner_offset, None
                held = pointers.array_holding(struct, offset) if element_number is None else None
                if held is not None and held[0] != offset:
                    width = held[1] // 8
                    element_number = ir.Const((offset - held[0]) // width, 32)
                    offset = held[0] + (offset - held[0]) % width
                found = layouts.lookup(struct, offset)
        if found is None:
            # a place only the family's own fields name: a wider access the C writes as the fields it holds
            # (song_title_show's slide and y, one 32-bit write)
            scoped = layouts.scoped_field(struct, family, offset) if family is not None else None
            if scoped is None:
                raise EmitError(f"{self.function.name}: no field of {struct} at {offset:X}")
            view, scoped_name, scoped_offset, scoped_bits, scoped_signed = scoped
            text = f"{pointer}{member}{view}.{scoped_name}" + self.scoped_element(struct, family, scoped_offset, element_number)
            if scoped_offset == offset and scoped_bits == bits:
                return text, scoped_signed
            return cprint.part(bits, text, offset - scoped_offset, scoped_bits, scoped_signed), False
        field_offset, field_bits = found
        name = pointer if element else f"{pointer}{member}{layouts.names[struct][field_offset]}"
        if element_number is not None:
            name = f"{name}[{self.record_number(element_number)}]"
        elif not element and layouts.array_count(struct, field_offset) is not None:
            name = f"{name}[0]"    # (the first element of a field that is an array, through its record)
        overlay = layouts.overlay(struct, offset, bits) if field_offset == offset else None
        if field_offset == offset and field_bits == bits:
            generic = name, layouts.signed[struct][offset], True
        elif overlay is not None and field_bits != bits:
            generic = f"{pointer}{member}{overlay[0]}", overlay[1], True
        else:
            generic = (cprint.part(bits, name, offset - field_offset, field_bits, layouts.signed[struct][field_offset]),
                       False, False)
        if family is not None:
            scoped = layouts.scoped_field(struct, family, offset)
            if scoped is not None:
                view, scoped_name, scoped_offset, scoped_bits, scoped_signed = scoped
                text = f"{pointer}{member}{view}.{scoped_name}" + \
                    self.scoped_element(struct, family, scoped_offset, element_number)
                if scoped_offset == offset and scoped_bits == bits:
                    if field_offset == offset and field_bits == bits and layouts.names[struct][offset] == scoped_name \
                            and layouts.signed[struct][offset] == scoped_signed:
                        return generic[:2]    # the structure's own field, which the family only says more about
                    return text, scoped_signed
                overlay = layouts.scoped_overlay(struct, family, offset, bits) if scoped_offset == offset else None
                if overlay is not None:
                    return f"{pointer}{member}{view}.{overlay[0]}", overlay[1]
                # bytes of the family's field: a part of it, whatever the structure calls them; an access
                # that reaches past it is the structure's if the structure has a name for all of it (one of
                # its own, not one made of the offset: then the family's field names its start); one by its
                # number from the family's array runs on over that array's elements, which the structure's
                # field is none of (road_surface_update's page word: four of page_table's bytes)
                numbered = element_number is not None \
                    and pointers.SCOPED_ARRAYS.get((struct, family, scoped_offset)) is not None
                if generic[2] and (offset - scoped_offset) * 8 + bits > scoped_bits and not numbered \
                        and not re.split(r"->|\.", generic[0])[-1].startswith("unk_"):
                    return generic[:2]
                return cprint.part(bits, text, offset - scoped_offset, scoped_bits, scoped_signed), False
        self.note_missing(struct, offset, bits, base, base_offset, generic)
        return generic[:2]

    def element_read(self, struct, offset, base, base_offset, index, bits):
        """(C, signed) for a read of a value a pointer walks (ELEMENTS) where the structures run backwards
        (pointers.ELEMENT_READS): the value at its address, NAME(p + n), or one of another width there, NAME_16(p)"""
        element_bits, signed = memory.SIGNED[pointers.ELEMENTS[struct]]
        width = element_bits // 8
        start = self.printer.any(base).text
        moved = offset - base_offset
        if isinstance(index, ir.Const):
            moved += pointers.signed(index.value & 0xFFFFFFFF) * width
            index = None
        address = start
        if index is not None:
            number = self.record_number(index)
            if not re.fullmatch(r"[\w()]+", number):
                number = f"({number})"
            address += f" + {number}" if width == 1 else f" + {number} * 0x{width:X}u"
        if moved:
            address += f" {'+' if moved > 0 else '-'} 0x{abs(moved):X}u"
        if bits == element_bits:
            return f"{struct.upper()}({address})", signed
        return f"{struct.upper()}_{bits}({address})", False

    def rerolled_statements(self, statements, texts):
        """The C of a block's statements ('texts': each one's lines), with every run of one group of
        statements the code has REPEAT_MINIMUM times or more in a row (the same IR: a copy or a clear
        unrolled) as a counted loop. The groups' C may differ only in the names of the variables each one sets
        before it reads them (an instruction's own values, which the C names group by group); the loop's
        body is the last group's, so that what the run leaves for the code after it is in the names that
        code reads."""
        plain = (ir.SetReg, ir.SetTemp, ir.SetFlag, ir.Store)
        lines = []
        position = 0
        while position < len(statements):
            best = None
            for size in range(1, 17):
                group = statements[position:position + size]
                if len(group) < size or not all(isinstance(statement, plain) for statement in group):
                    break
                key = group_key(group)
                count = 1
                while position + (count + 1) * size <= len(statements) \
                        and group_key(statements[position + count * size:position + (count + 1) * size]) == key:
                    count += 1
                if count >= REPEAT_MINIMUM and (best is None or count * size > best[0] * best[1]) \
                        and same_group_text(texts, position, size, count):
                    best = (count, size)
            if best is None:
                lines += texts[position]
                position += 1
                continue
            count, size = best
            last = position + (count - 1) * size
            counter = "repeat"
            while counter in self.vars.declarations() or counter in self.temps:
                counter += "_"
            lines += [f"for (uint32_t {counter} = 0; {counter} < {count}u; {counter}++)", "{"]
            lines += ["\t" + line for index in range(last, last + size) for line in texts[index]]
            lines.append("}")
            position += count * size
        return lines

    def scoped_element(self, struct, family, offset, element_number):
        """'[i]' for an element of a family's field that is an array (at 'offset': the element's own place,
        or the array's start with the element's number), '' for any other field."""
        for (array_struct, array_family, start), (bits, count) in pointers.SCOPED_ARRAYS.items():
            width = bits // 8
            if array_struct == struct and array_family == family and start <= offset < start + width * count:
                if element_number is not None and offset == start:
                    return f"[{self.record_number(element_number)}]"
                return f"[{(offset - start) // width}]"
        return ""

    def array_width(self, struct, family, start):
        """The bytes of an element of the field that is an array at 'start' (the structure's or the family's),
        or None."""
        found = pointers.FIELD_ARRAYS.get((struct, start)) or pointers.SCOPED_ARRAYS.get((struct, family, start))
        return found[0] // 8 if found is not None else None

    def record_number(self, index):
        """C for the number of a record from a pointer (pointers.indexed_access): 0, 1, -1 for the one the
        pointer is in, the next, the one before; an expression, signed when a record before is added to it
        (so that a sum below 0 is a record before, as the pointer's arithmetic makes it)."""
        if index is None:
            return "0"
        if isinstance(index, ir.Const):
            value = index.value & 0xFFFFFFFF
            return str(value) if value < 0x80000000 else f"-{0x100000000 - value}"
        if pointers.SIGNED_RECORD_INDEXES:
            # (the CPU's signed byte index of a table of records, (int8_t)(x << 1) / 2, and a record after or before
            # it: the signed byte is an int already)
            def signed(node):
                if isinstance(node, ir.Op) and node.name == "sdiv" and isinstance(node.args[0], ir.Op) \
                        and node.args[0].name == "sext":
                    inner = self.printer.any(node.args[0])
                    return f"{cprint.Printer.wrap(inner, cprint.MULTIPLY)} / {node.args[1].value}"
                return None
            found = signed(index)
            if found is not None:
                return found
            if isinstance(index, ir.Op) and index.name == "add" and isinstance(index.args[1], ir.Const):
                found = signed(index.args[0])
                if found is not None:
                    step = index.args[1].value & 0xFFFFFFFF
                    return f"{found} + {step}" if step < 0x80000000 else f"{found} - {0x100000000 - step}"
        if isinstance(index, ir.Op) and index.name == "add" and isinstance(index.args[1], ir.Const) \
                and index.args[1].value & 0xFFFFFFFF >= 0x80000000:
            before = 0x100000000 - (index.args[1].value & 0xFFFFFFFF)
            return f"(int32_t)({self.printer.any(index.args[0]).text} - {before}u)"
        value = self.printer.any(index)
        small = pointers.offset_sized(index) and not any(isinstance(node, ir.Op) and node.name in ("sub", "neg")
                                                         for node in ir.walk(index))
        if value.ctype == "u32" and not value.signed and not small:
            # (a 32-bit number the code may have wrapped below 0: the processor's addresses wrap at 32 bits, a
            # C index past 0x7FFFFFFF does not, so it goes in as the signed number it stands for)
            return f"(int32_t){cprint.Printer.wrap(value, cprint.UNARY)}"
        return value.text

    def note_missing(self, struct, offset, bits, base, base_offset, generic):
        """Notes an access to the object types' own variables (from where the families' views start) that
        no family names: through the function's own object, under its family (or the function's name
        when it has none) (decompile.py --fields)."""
        region = self.emitter.layouts.region(struct)
        if struct != family_struct() or base_offset or region is None or offset < region or not isinstance(base, ir.Reg):
            return
        if not re.split(r"->|\.", generic[0])[-1].startswith(("var_", "unk_")) and generic[2]:
            return    # a generic field with a name and the access's width
        where = self.statement_reading(base)
        if base.index not in self.own.get(where, frozenset()):
            return
        key = (self.family or f"function {self.function.name}", offset, bits)
        self.emitter.missing_fields.setdefault(key, set()).add(self.function.name)

    def fresh(self, stem):
        """A variable of the function's own for a value the C works out once: 'stem', or stem_2... when the
        function has a variable by that name already."""
        taken = set(self.temps.values()) | set(self.vars.declarations())
        name, number = stem, 1
        while name in taken:
            number += 1
            name = f"{stem}_{number}"
        self.temps[name] = name
        self.temp_bits[name] = 32
        return name

    def goto(self, label):
        self.referenced.add(label)
        return f"goto {self.emitter.label_text(label)};"

    def control_name(self, label):
        """The name of the control variable for the jumps to 'label' (gotos.py): the label's name without the
        words it starts with that the function's name has ("flood_fill_scan_row_found" in flood_fill_scan_row
        is found, "flood_fill_skip_parent_left_pairs" in flood_fill_scan_row_skip_parent left_pairs)."""
        words = self.emitter.label_text(label).split("_")
        own = set(self.function.name.split("_"))
        while len(words) > 1 and words[0] in own and words[1][:1].isalpha():
            words.pop(0)
        return "_".join(words)

    def control(self, name):
        """A control variable in the body being written: a mark that name_controls() replaces once the body
        shows every other name the function uses."""
        self.controls.setdefault(name, None)
        return CONTROL_MARK + name + CONTROL_MARK

    def forward_results(self, body):
        """'body' with the results the function only hands on: a register it takes and hands back by pointer
        whose variable the function itself never reads or sets, only passes to calls by pointer and copies back
        as they left it ("update(&count); ... *p_count = count; return;"), goes straight through: the caller's
        pointer is passed on (update(p_count)), with no copy of its own and nothing to copy back at each
        return. A result the ways out copy back from the variables of the register's values (and that comes in
        in its own), joined into one, that the function uses no more than twice for each copy back, is that
        variable: the function works on it through its pointer ("*p_count += 2u;"), with no copy in or back.
        A way out the register reaches unchanged copies nothing back either way. Neither is
        done for a result some call hands the same variable as another one (results nobody reads all go to
        the caller's 'ignored'): writing one through its pointer would change the other. The names of those
        variables go into self.forwarded (declarations leaves them out)."""
        self.forwarded = set()
        shared = self.emitter.shared_results.get(self.emitter.names.get(self.entry, self.function.name), set())
        for value in self.results:
            if value[0] != "r":
                continue
            param = self.emitter.result_name(self.entry, value)
            if f"p_{param}" in shared:
                continue
            # (a register taken as one value and handed back as another, handback lines: what comes in is a
            # parameter of its own, nothing of it goes through the pointer)
            handed = value[1] in self.emitter.handbacks.get(self.entry, {})
            entry = self.vars.entry_name(value[1]) if self.vars.entry_live(value[1]) and not handed else None
            if entry is not None:
                # copying back the value as it came in, where nothing else reads or sets it, does nothing
                same = rf"\t+\*p_{param} = {entry};"
                rest = [line for line in body if not re.fullmatch(same, line)]
                if len(rest) < len(body) and not any(re.search(rf"(?<![\w.>]){entry}\b", line) for line in rest):
                    body = rest
                    self.forwarded.add(entry)
                    continue
            copies = [line for line in body if re.fullmatch(rf"\t+\*p_{param} = [^;]*;", line)]
            sources = [re.fullmatch(rf"\t+\*p_{param} = (\w+);", line) for line in copies]
            if not copies or None in sources:
                continue    # (none, or a part of the register)
            sources = [found.group(1) for found in sources]
            # the variables of the values of the register the ways out hand back, and the one it comes in in,
            # are one variable (they never hold a value at the same time)
            names = sorted(set(sources) | ({entry} if entry is not None else set()), key=sources.count, reverse=True)
            name = entry if entry is not None else names[0]
            # (a parameter taken by value keeps its own variable: text[0], text++, *p_text = text, not (*p_text)[0])
            parameters = {self.emitter.param_name(self.entry, value) for value in self.params}
            wide = register_bits(value[1]) if NARROW_RESULTS else 32    # (the pointer's: what the variable has to be)
            if any(self.widths.get(each, 32) != wide or each in parameters for each in names):
                continue
            rest = [line for line in body if line not in copies]
            for other in names:
                if other != name:
                    rest = [re.sub(rf"(?<![\w.>]){other}\b", name, line) for line in rest]
            uses = sum(len(re.findall(rf"(?<![\w.>]){name}\b", line)) for line in rest)
            if uses == 0:
                continue
            pointed = sum(len(re.findall(rf"&{name}\b", line)) for line in rest)
            if uses == pointed:
                body = [re.sub(rf"&{name}\b", f"p_{param}", line) for line in rest]
            elif value not in self.not_copied and uses - pointed <= 2 * len(copies):
                # (a variable the function works on much more than it copies back keeps its own copy)
                body = [through_pointer(line, name, param) for line in rest]
            else:
                continue
            self.forwarded.update(names)
        # (then what is still copied back from a call's result as the function ends: handed_on)
        for value in self.results:
            param = self.emitter.result_name(self.entry, value) if value[0] == "r" else None
            if param is not None and f"p_{param}" not in shared:
                body = self.handed_on(body, param)
        return body

    @staticmethod
    def handed_on(body, param):
        """'body' with a call whose result is the function's own as the function ends ("callee(&x); *p_x = x;
        return;", the original's jump on into the callee): the caller's pointer goes to the call, with the
        value the callee may take written there first ("*p_x = x; callee(p_x); return;"). The same either
        way: the callee leaves in it what it would have left in the variable, or the variable's value."""
        found = list(body)
        for index in range(1, len(found)):
            back = re.fullmatch(rf"(\t+)\*p_{param} = (\w+);", found[index])
            if back is None:
                continue
            indent, name = back.groups()
            # (the call, then the results copied back, then the end)
            first = index
            while first > 0 and re.fullmatch(rf"{indent}\*p_\w+ = \w+;", found[first - 1]):
                first -= 1
            last = index
            while last + 1 < len(found) and re.fullmatch(rf"{indent}\*p_\w+ = \w+;", found[last + 1]):
                last += 1
            call = found[first - 1] if first > 0 else ""
            ends = last + 1 == len(found) or found[last + 1] == f"{indent}return;"
            if RETURN_FLAG and not ends:
                # ("flag = callee(&x); *p_x = x; return flag;": the flag is no variable the pointers are of)
                flag = re.fullmatch(rf"{indent}(\w+) = \w+\(.*\);", call)
                ends = flag is not None and found[last + 1] == f"{indent}return {flag.group(1)};" \
                    and flag.group(1) in {value_name(("f", name)) for name in cpu.current.flags}
            if not ends or not call.startswith(indent) or call[len(indent)] == "\t" or not call.endswith(");") \
                    or len(re.findall(rf"&{name}\b", call)) != 1 or f"p_{param}" in call:
                continue
            found[first - 1:index + 1] = [found[index], re.sub(rf"&{name}\b", f"p_{param}", call)] + found[first:index]
        return found

    def name_controls(self, body):
        """'body' with the control variables named: each its own name, apart from every other name the
        function and the program use."""
        if not self.controls:
            return body
        text = "\n".join([self.prototype()] + body)
        taken = set(re.findall(r"[A-Za-z_]\w*", re.sub(CONTROL_PATTERN, " ", text)))
        for name in sorted(self.controls):
            found, number = name, 2
            while found in taken or self.emitter.local_name(found) is None:
                found, number = f"{name}_{number}", number + 1
            self.controls[name] = found
            taken.add(found)
        return [re.sub(CONTROL_PATTERN, lambda match: self.controls[match.group(1)], line) for line in body]

    # ---- statements ----

    def expr(self, node):
        """C for a value that only needs to be right in its low bits (an assignment narrows it)."""
        return self.printer.any(node).text

    def exact(self, node):
        """C for a value that has to be exactly the IR value (an argument, a condition)."""
        return self.printer.exact(node).text

    def live_flags(self, statement):
        live = self.after.get(id(statement), set())
        return [flag for flag in cpu.current.flags if ("f", flag) in live]

    def flags_from(self, value, flags):
        shifts = {"z": 0, "s": 1, "ov": 2, "cy": 3}
        lines = []
        for flag in flags:
            shift = shifts[flag]
            source = value if shift == 0 else f"({value} >> {shift})"
            lines.append(f"{self.use(('f', flag))} = {source} & 1u;")
        return lines

    def code_field(self, key, address):
        """True when what is at 'address' (key: the id of the IR node that reaches it) is a code field of
        memory.CODE_FIELDS: a member of a record (struct object's handler), or a HOST variable."""
        if not memory.CODE_FIELDS:
            return False
        candidates = [address]
        for candidate in (key, id(address)):
            field = self.fields.get(candidate)
            if field is None:
                continue
            if field[0] == "global" and len(field) > 1 and getattr(field[1], "bits", None) is not None:
                candidates.append(field[1])
            elif isinstance(field[0], str) and field[0] in self.emitter.layouts.names:
                found = self.emitter.layouts.lookup(field[0], field[1])
                if found is not None:
                    member = self.emitter.layouts.names[field[0]].get(found[0])
                    if member is not None and f"{field[0]}.{member}" in memory.CODE_FIELDS:
                        return True
        for candidate in candidates:
            value = memory.constant_address(candidate)
            if value is None:
                continue
            item = self.emitter.memory.variables.get(value)
            if item is not None and item.host and item.name in memory.CODE_FIELDS:
                return True
        return False

    def statement(self, statement):
        self.current = statement
        if isinstance(statement, ir.SetTemp):
            drawn = draw_calls.set_temp(self, statement) if memory.DRAW_CALLS else None
            if drawn is not None:
                return drawn    # (a temporary only a sprite's call took: memory.DRAW_CALLS)
            celled = text_cells.assignment(self, statement) if memory.TEXT_CELL_CALLS else None
            if celled is not None:
                return celled    # (a text cell's character only: memory.TEXT_CELL_CALLS)
            # a temporary narrower than what it takes says the cut, as a store does (stored)
            kind = self.temp_kind(statement.temp) if memory.ROM_TEMPS else None
            if kind is not None:
                return [f"{self.temp_name(statement.temp)} = {self.pointer_value(statement.value, kind)};"]
            place = self.device_places.text(statement.value) if self.device_places.holds(statement) else None
            if place is not None:
                return [f"{self.temp_name(statement.temp)} = {place};"]    # (a place of a device)
            value = self.exact(statement.value) if statement.temp.bits == 1 else \
                self.stored(statement.value, statement.temp.bits)
            if memory.STATE_UNREAD_TEMPS and statement.temp.bits == pointers.POINTER_BITS \
                    and self.reads_fields_only(statement.value):
                # (written, and taken out in write if no other line names it: memory.STATE_UNREAD_TEMPS)
                self.unread_temp_lines.setdefault(self.temp_name(statement.temp), set()).add(
                    f"{self.temp_name(statement.temp)} = {value};")
            return [f"{self.temp_name(statement.temp)} = {value};"]
        if isinstance(statement, ir.SetReg):
            if statement.index not in cpu.current.registers:
                raise EmitError(f"{self.function.name}: writes register {statement.index}")
            drawn = draw_calls.set_reg(self, statement) if memory.DRAW_CALLS else None
            if drawn is not None:
                return drawn    # (what a sprite's call takes: memory.DRAW_CALLS)
            celled = text_cells.assignment(self, statement) if memory.TEXT_CELL_CALLS else None
            if celled is not None:
                return celled    # (a text cell's character only: memory.TEXT_CELL_CALLS)
            name = self.register_set(statement.index)
            low = self.vars.low_parts.get(id(statement))
            if low is not None:
                # (a low part: what it writes, into a local; the global variable keeps the rest as it was)
                return [f"{name} = {self.narrowed(low[1], self.widths.get(name, 32))};"]
            if self.device_places.holds(statement):
                # (a place of a device: moved by a number in place, or worked out)
                changed = self.changed_in_place(statement, name)
                value = device_places.unwrap(statement.value)
                if changed is not None and isinstance(value, ir.Op) and value.name in ("add", "sub") \
                        and any(isinstance(arg, ir.Const) for arg in value.args[value.name == "sub":]):
                    return [changed]
                place = self.device_places.text(statement.value)
                if place is not None:
                    return [f"{name} = {place};"]
            number = block_numbers.definition(self, statement)
            if number is not None:
                # (the number of a record of an array of the board's, which the variable holds without the shift)
                return [f"{name} = {self.narrowed(number, self.widths.get(name, 32))};"]
            struct = self.kept_pointer(statement.index) or self.local_pointers.get(name)
            walk = self.walks.get(name, {}).get(id(statement)) if struct is not None else None
            if walk is not None:
                return self.walk_text(name, struct, statement, walk)
            if struct is not None:
                text = self.pointer_value(statement.value, struct)
                viewed = self.context_view(statement, text)
                if viewed is not None:
                    return [viewed]
                return [self.pointer_moved(name, struct, text)]
            crossing = self.link_crossing(statement.value)
            if crossing is not None:
                # (the records after the record a link leads to, into a variable that is a number: a callee takes it
                # through a number pointer, race_car_put_frame's piece for race_car_put_sprite)
                return [f"{name} = address_of({crossing});"]
            changed = self.changed_in_place(statement, name)
            if changed is not None:
                return [changed]
            return [f"{name} = {self.narrowed(statement.value, self.widths.get(name, 32))};"]
        if isinstance(statement, ir.SetFlag):
            return [f"{self.use(('f', statement.name))} = {self.exact(statement.value)};"]
        if isinstance(statement, ir.SetStack):
            if statement.offset >= 0 and not (stack.STACK_ARGUMENTS and statement.offset >= cpu.current.return_address_bytes):
                raise EmitError(f"{self.function.name}: writes its caller's stack at {statement.offset:+d}")
            name = self.slot_name(ir.Stack(statement.offset, statement.bits))
            kind = self.slot_kind(statement.offset)
            if kind is not None:    # (a slot that holds a pointer)
                inside = self.slot_record(statement.offset)[1] if pointers.SLOTS else 0
                return [f"{name} = {self.pointer_value(statement.value, kind, -inside)};"]
            if statement.offset in self.float_slots():
                return [f"{name} = {self.expr(ir.op('f.round32', (statement.value.args[0],), 64))};"]
            return [f"{name} = {self.stored(statement.value, statement.bits)};"]
        if isinstance(statement, ir.Store) and isinstance(statement.value, ir.Op)                 and statement.value.name in ("f.bits32", "f.bits64"):
            # a float or a double written to memory (floats.py): rounded to a float for a float's bytes
            stored = statement.value.args[0]
            if statement.value.name == "f.bits32":
                stored = ir.op("f.round32", (stored,), 64)
            macro = "MEMF" if statement.value.name == "f.bits32" else "MEMD"
            return [f"{macro}({self.expr(statement.address)}) = {self.expr(stored)};"]
        if isinstance(statement, ir.Store):
            drawn = draw_calls.store(self, statement) if memory.DRAW_CALLS else None
            if drawn is not None:
                return drawn    # (a sprite's stores as one call of the layer's: memory.DRAW_CALLS)
            celled = text_cells.store(self, statement) if memory.TEXT_CELL_CALLS else None
            if celled is not None:
                return celled    # (a text cell's value as the layer's call: memory.TEXT_CELL_CALLS)
            worded = cell_words.store(self, statement) if memory.TEXT_CELL_WORDS else None
            if worded is not None:
                return worded    # (a text cell's word handed to the layer: memory.TEXT_CELL_WORDS, step 9 t9h)
            entry = word_arrays.store(self, statement) if memory.WORD_RECORD_ARRAYS else None
            if entry is not None:
                return entry    # (an entry of an object's list of records: memory.WORD_RECORD_ARRAYS, step 9 v9j)
            value = statement.value
            field = self.fields.get(id(statement))
            if self.half_bus(id(statement)):
                # (a memory of a byte for each halfword through an address the C keeps no pointer for: the bus, at
                # a device's place where the address is one)
                place = self.device_places.text(statement.address) if memory.DEVICE_PLACES else None
                if place is not None:
                    called = device_calls.call(self, f"write{statement.bits}_at", place=statement.address)
                    return [f"{called or memory.DEVICE_WRITE_AT + str(statement.bits) + '_at'}({place}, "
                            f"{self.stored(value, statement.bits)});"]
                return [f"io_write{statement.bits}({self.printer.any(statement.address).text}, "
                        f"{self.stored(value, statement.bits)});"]
            if field is not None and field[0] == "io":
                # (through a pointer into a device of the board: the bus, at the address the code works out, or
                # a register by its name where that address is one)
                device = self.named_device(field[2])
                if device is not None:
                    writer = memory.DEVICE_WRITE if memory.DEVICE_NUMBERS else "io_write"
                    called = device_calls.call(self, f"write{statement.bits}", address=field[2].value & 0xFFFFFF)
                    return [f"{called or writer + str(statement.bits)}({device}, {self.stored(value, statement.bits)});"]
                place = self.device_places.text(field[2]) if memory.DEVICE_PLACES else None
                if place is not None:
                    # (at a place of a device)
                    called = device_calls.call(self, f"write{statement.bits}_at", place=field[2])
                    return [f"{called or memory.DEVICE_WRITE_AT + str(statement.bits) + '_at'}({place}, "
                            f"{self.stored(value, statement.bits)});"]
                return [f"io_write{statement.bits}({self.printer.any(field[2]).text}, "
                        f"{self.stored(value, statement.bits)});"]
            if field is not None and field[0] in pointers.BOARD_PLACES:
                return [f"{self.board_function(field[0], 'write', statement.bits)}({self.board_place(field)}, "
                        f"{self.stored(value, statement.bits)});"]
            if pointers.RING_OFFSETS and field is not None and field[0] in pointers.STRUCTS \
                    and (field[0], field[1]) in pointers.RING_OFFSETS:
                self.ring_offset_store(statement, field)    # (memory.STATE_RING_OFFSETS: proved, its mask the ring's)
            flags = self.flags_store(statement) if memory.ROM_QUEUES else None
            if flags is not None:
                return flags    # (a queue's link and the bits beside it)
            called = block_calls.store(self, statement) if memory.BLOCK_CALLS else None
            if called is not None:
                return called    # (a write of the video's registers as the layer's call: memory.BLOCK_CALLS)
            parts = self.array_parts_store(statement)
            if parts is not None:
                return parts    # (a word written as the two halfwords of an array of the board's areas)
            target = self.memory(statement.address, statement.bits, id(statement))
            jumped = board_jumps.store(self, statement, record_links.first_field_place) \
                if memory.BOARD_JUMP_MEMBERS else None
            if jumped is not None:
                return jumped    # (a jump of the program's to a record of the board's: memory.BOARD_JUMP_MEMBERS)
            linked = record_links.store(self, statement, target) if memory.RECORD_LINKS else None
            if linked is not None:
                return linked    # (a jump of the sprite list, a link to a group: memory.RECORD_LINKS)
            address = memory.constant_address(statement.address)
            if target is not None and self.half_access(statement.address, statement.bits, id(statement)):
                # (a halfword written to a byte of a memory of HALF_AREAS: the byte keeps its low one)
                return [f"{target[0]} = {self.stored(statement.value, 8)};"]
            if target is not None and target[2] and (address is None or not memory.bus_only(address, statement.bits)):
                if self.code_field(id(statement), statement.address):
                    # a code field holds a function's number: a constant is its name, anything else its number
                    constant = statement.value
                    while isinstance(constant, ir.Op) and constant.name in ("zext", "fits", "trunc"):
                        constant = constant.args[0]
                    if isinstance(constant, ir.Const) and constant.value in self.emitter.code_addresses:
                        return [f"{target[0]} = {self.emitter.code_addresses[constant.value]};"]
                    text = self.stored(statement.value, statement.bits)
                    if isinstance(constant, ir.Load) and self.emitter.code_table_names:
                        bracket = text.find("[")
                        if bracket > 0 and text.endswith("]") and text[:bracket] in self.emitter.code_table_names:
                            return [f"{target[0]} = {text};"]    # (a table of code: it holds the functions' numbers)
                    if isinstance(constant, ir.Load) and memory.CODE_LIST_ELEMENTS is not None:
                        field = self.fields.get(id(constant))
                        if field is not None and field[0] == memory.CODE_LIST_ELEMENTS:
                            return [f"{target[0]} = {text};"]    # (a list of code: it holds the functions' numbers)
                    if isinstance(constant, ir.Load) and self.code_field(id(constant), constant.address):
                        return [f"{target[0]} = {text};"]    # (a code field read: the number it holds)
                    if isinstance(constant, ir.Load) and self.function_member(constant):
                        return [f"{target[0]} = {text};"]    # (a function member of a native record: the loader's number)
                    return [f"{target[0]} = function_number({text});"]
                if self.emitter.rom_fields or self.emitter.record_fields or self.emitter.global_fields:
                    field = self.rom_field(target[0])
                    if field is not None:
                        base_text, family, member, fstruct, fbias = field
                        host = self.rom_host(base_text, family, member)
                        constant = statement.value
                        while isinstance(constant, ir.Op) and constant.name in ("zext", "fits", "trunc"):
                            constant = constant.args[0]
                        taken = self.object_link(constant)
                        if taken is not None and taken[1] is None:
                            # (the link the object takes, of the kind its handler's family keeps)
                            return [self.object_link_store(statement, base_text, taken)]
                        other = self.emitter.rom_aliases.get((family, member))
                        if other is not None:
                            # (a slot of two kinds: the pointer of the value's)
                            kind = self.value_kind(constant)
                            if kind not in (fstruct, other[1]):
                                raise SystemExit(f"ROM_ALIASES: {self.function.name}: {target[0]} = "
                                                 f"{self.printer.any(constant).text if kind is None else kind}: a link to "
                                                 f"no {fstruct} nor {other[1]}")
                            if kind == other[1]:
                                host, fstruct = self.rom_host(base_text, family, other[0]), kind
                        linked = self.mixed_board_link(target[0])
                        if linked is not None:
                            # (the link's own value: its pointer; a pointer into an array of the board's areas: the
                            # link none, the board's pointer set)
                            if isinstance(constant, ir.Const) and constant.value == 0:
                                raise SystemExit(f"ROM_MIXED: {self.function.name}: {target[0]} = 0, neither pointer")
                            # (a native kind's pointer only where the value is one, memory.ROM_LINK_RECORDS: the
                            # rest the board's)
                            text = self.pointer_value(constant, fstruct, -fbias) \
                                if fstruct not in self.emitter.link_records or self.value_kind(constant) == fstruct \
                                else "pointer_to("
                            if not text.startswith(("pointer_to(", "rom_pointer(")):
                                return [f"{host} = {text};"]
                            text = self.pointer_value(constant, linked[1])
                            if text.startswith(("pointer_to(", "rom_pointer(")):
                                raise SystemExit(f"ROM_MIXED: {self.function.name}: no pointer to {linked[1]} for "
                                                 f"{linked[0]} = {text}")
                            return [f"{host} = NULL;", f"{linked[0]} = {text};"]
                        number = self.mixed_number(target[0])
                        if number is not None:
                            # (a field that holds a link or a number: a link is the pointer's; anything else, the
                            # place itself among it, is the number, and no link)
                            def reads_place(node):
                                return isinstance(node, ir.Load) and node.address == statement.address or \
                                    isinstance(node, ir.Op) and any(reads_place(arg) for arg in node.args)
                            text = None if reads_place(constant) or isinstance(constant, ir.Const) and \
                                constant.value == 0 else self.pointer_value(constant, fstruct, -fbias) \
                                if fstruct not in self.emitter.link_records or self.value_kind(constant) == fstruct \
                                else None    # (a native kind's pointer only where the value is one: the rest numbers)
                            if text is None or text.startswith(("pointer_to(", "rom_pointer(")):
                                return [f"{host} = NULL;", self.assignment(number, statement)]
                            return [f"{host} = {text};"]
                        # (a field whose place the code writes over later, memory.ROM_OVERWRITTEN: the pointer and
                        # its address in the bytes, at once)
                        overwritten = isinstance(family, str) and (family, member) in self.emitter.rom_overwritten
                        queue = (self.fields.get(id(statement)) or (None,))[0] if family is None else None
                        if queue in memory.ROM_QUEUES:
                            # (a queue's record: the pointer, and its address in the bytes at once)
                            text = self.pointer_value(constant, fstruct, -fbias)
                            if text.startswith("pointer_to("):
                                raise SystemExit(f"ROM_FIELDS: {self.function.name}: no typed pointer for {host} = {text}")
                            return [f"host_set_{queue}({base_text}, {text});"]
                        if isinstance(constant, ir.Const) and constant.value == 0:
                            if memory.ROM_SPARES and isinstance(family, str) and base_text != "current_object":
                                raise SystemExit(f"ROM_SPARES: {self.function.name}: {host} = NULL: in a spare object it "
                                                 "would be no store")
                            return [f"host_set_{family}_{member}({base_text}, NULL);" if overwritten else f"{host} = NULL;"]
                        text = self.pointer_value(constant, fstruct, -fbias)
                        if text.startswith("pointer_to(") and not (
                                self.emitter.state_link(family, member)):
                            # (a state link may take the place an address the code works out stands for)
                            raise SystemExit(f"ROM_FIELDS: {self.function.name}: no typed pointer for {host} = {text}")
                        if overwritten:
                            return [f"host_set_{family}_{member}({base_text}, {text});"]
                        if text == f"{host} + 1":
                            return [f"{host}++;"]
                        if text == f"{host} - 1":
                            return [f"{host}--;"]
                        if text.startswith(f"{host} + "):
                            return [f"{host} += {text[len(host) + 3:]};"]
                        if text.startswith(f"{host} - "):
                            return [f"{host} -= {text[len(host) + 3:]};"]
                        return [f"{host} = {text};"]
                if memory.ROM_OBJECT_PLACES:
                    alone = self.object_link_alone(statement, target[0])
                    if alone is not None:
                        return [alone]
                if self.emitter.link_records:
                    link = self.stored_link(statement)
                    if link is not None:
                        # (a link a native record holds, stored into a slot of an object the code picks the family of
                        # with it: the object list pairs' data into list_data. The generated host_set_MEMBER puts the
                        # address into the bytes and the pointer into the live family's slot)
                        store_field = self.fields.get(id(statement))
                        base_text, _arrow, member = target[0].rpartition("->")
                        if store_field is None or store_field[0] != pointers.OBJECT or not base_text \
                                or self.emitter.layouts.names[pointers.OBJECT].get(store_field[1]) != member:
                            raise SystemExit(f"ROM_LINK_RECORDS: {self.function.name}: a link stored as a number into "
                                             f"{target[0]}")
                        self.emitter.host_setters.add(member)
                        return [f"host_set_{member}({base_text}, {link});"]
                if target[0].startswith(("AS", "AT")) or self.family_splits(statement):
                    split = self.split_store(statement)
                    if split is not None:
                        return split
                assigned = self.assignment(target[0], statement, target[1])
                if assigned.startswith(("AS", "AT")):
                    # (no name covers what it writes: the fields it writes bytes of, each by its name)
                    composed = self.composed_store(statement)
                    if composed is not None:
                        return composed
                if self.emitter.rom_fields:
                    store_field = self.fields.get(id(statement))
                    parts = target[0].rpartition("->")
                    taken = self.object_link(statement.value)
                    if taken is not None and taken[1] is not None and parts[0] \
                            and store_field is not None and store_field[0] == pointers.OBJECT \
                            and parts[2] == self.emitter.layouts.names[pointers.OBJECT].get(store_field[1]):
                        # (the number and the link an object takes: its bytes, and the slot of its host part)
                        return [assigned, self.object_link_store(statement, parts[0], taken)]
                    if store_field is not None and store_field[0] == pointers.OBJECT and parts[0]:
                        # (a store memory.ROM_FIELD_SYNCS names: the end of a clear of the object's bytes)
                        if parts[2] in self.emitter.layouts.names[pointers.OBJECT].values() \
                                and (self.function.name, parts[2]) in memory.ROM_FIELD_SYNCS:
                            return [assigned, f"object_sync({parts[0]});"]
                        synced = self.object_store_sync(statement, store_field, parts[0], target[0])
                        if synced is None and memory.STATE_OBJECT_SLOTS:
                            # (a store into the bytes of a slot every family has: memory.STATE_OBJECT_SLOTS)
                            synced = object_host_slots.store_sync(self.emitter, statement, store_field, parts[0],
                                                                  target[0])
                        if synced is not None:
                            setter = self.state_setter(assigned, parts) if memory.STATE_OBJECT_SETTERS else None
                            if setter is not None:
                                return [setter]
                            return [assigned, synced]
                return [assigned]
            text = self.stored(value, statement.bits)
            device = self.emitter.memory.device(address) if address is not None else None
            if device is not None:
                writer = memory.DEVICE_WRITE if memory.DEVICE_NUMBERS else "io_write"
                called = device_calls.call(self, f"write{statement.bits}", address=address)
                return [f"{called or writer + str(statement.bits)}({device}, {text});"]    # (a register, by name)
            where = self.emitter.memory.register(address) if address is not None else None
            return [f"mem_write{statement.bits}({where or self.expr(statement.address)}, {text});"]
        if isinstance(statement, ir.Effect):
            return self.effect(statement)
        if isinstance(statement, ir.Call):
            return self.call(statement)
        raise EmitError(f"{self.function.name}: cannot write {statement!r}")

    def named_device(self, node):
        """Name of the register of a device that the pointer 'node' is a constant address of (DEVICE_NUMBERS:
        read and written by its number), or None."""
        if not memory.DEVICE_NUMBERS or not isinstance(node, ir.Const):
            return None
        return self.emitter.memory.device(node.value & 0xFFFFFF)

    def object_link(self, load):
        """(C of the pointer, the number's member or None, its kind and offset) of the link an object takes
        (memory.ROM_OBJECT_LINKS) that the 32-bit 'load' reads whole, or the number beside it: (entry->record,
        "parameter", ...); None for any other value."""
        while isinstance(load, ir.Op) and load.name in ("zext", "fits") and load.bits >= 32:
            load = load.args[0]
        field = self.fields.get(id(load)) if self.emitter.link_records and isinstance(load, ir.Load) else None
        if field is None or field[0] not in self.emitter.link_records or load.bits != 32:
            return None
        found = next(((name, detail) for name, offset, what, detail, _count in self.emitter.link_records[field[0]]
                      if what == pointers.OBJECT and offset == field[1]), None)
        place = self.memory(load.address, load.bits, id(load)) if found is not None else None
        if place is None:
            return None
        if found[1] is None:
            return place[0], None, field[:2]
        for joint in ("->", "."):
            if place[0].endswith(joint + found[1]):
                return place[0][:-len(found[1])] + found[0], found[1], field[:2]
        raise SystemExit(f"ROM_OBJECT_LINKS: {self.function.name}: {place[0]} names no member {found[1]}")

    def object_link_alone(self, statement, target):
        """The store of a link an object takes with no number beside it into an object of any family, by struct
        object's own name of its place 'target' (memory.ROM_OBJECT_PLACES); None for any other store."""
        taken = self.object_link(statement.value)
        if taken is None or taken[1] is not None:
            return None
        field = self.fields.get(id(statement))
        base_text, _arrow, member = target.rpartition("->")
        if field is None or field[0] != pointers.OBJECT or not base_text \
                or member != self.emitter.layouts.names[pointers.OBJECT].get(field[1]):
            raise SystemExit(f"ROM_OBJECT_PLACES: {self.function.name}: {taken[0]} stored into {target}, no place of "
                             "struct object's own")
        return self.object_link_store(statement, base_text, taken)

    def object_link_store(self, statement, base_text, taken):
        """The store of 'taken' (object_link's), the link an object takes, into its place (memory.ROM_OBJECT_LINKS)."""
        text = taken[0]
        field = self.fields.get(id(statement))
        if field is None or field[0] != pointers.OBJECT or statement.bits != 32:
            raise SystemExit(f"ROM_OBJECT_LINKS: {self.function.name}: {text} stored into no object")
        self.emitter.object_link_places.add(field[1])
        self.emitter.object_link_members.setdefault(tuple(taken[2]), set()).add(field[1])
        return f"host_of({base_text})->{self.emitter.layouts.names[pointers.OBJECT].get(field[1])} = {text};"

    def value_kind(self, value):
        """The kind of the program's data the pointer the C has for 'value' leads to: a link's, a kept pointer's
        moved by whole records, or the records after its record; None where it has none."""
        linked = self.link_value_kind(value)
        if linked is not None:
            return linked
        if isinstance(value, ir.Const):
            found = pointers.record_table_name(value.value & 0xFFFFFF)
            return found[1] if found is not None and found[2] == 0 else None
        base, offset = constant_parts(value)
        kept = self.kept_node(base)
        if kept is None:
            return None
        name, kind = kept
        if name in self.walks:
            offset += self.walk_offset(base.index)
        if offset and (kind, offset) in pointers.RECORD_ARRAYS:
            return pointers.RECORD_ARRAYS[(kind, offset)][1]
        return kind if offset % pointers.STRUCTS[kind] == 0 else None

    def moved_back(self, node, struct):
        """C for a pointer that walks values of 'struct', an elements kind whose negative values are how many bytes
        the walk goes back (memory.ROM_BACK_LISTS), where 'node' is the pointer plus such a value, read through it and
        known to be negative by the one test on the way there: palettes - (0u - element) / 2u. None for any other
        sum."""
        if not (isinstance(node, ir.Op) and node.name == "add" and node.bits == pointers.POINTER_BITS):
            return None
        for pointer, value in (node.args, node.args[::-1]):
            if struct in self.emitter.link_records:
                back = self.moved_back_link(pointer, value, struct)
                if back is not None:
                    return back
                continue
            kept = self.kept_node(pointer)
            if kept is None or kept[1] != struct or not isinstance(value, ir.Reg) or not self.own_web(value):
                continue
            definitions = [self.vars.statement_of(definition[1]) if definition[0] == "def" else None
                           for definition in self.vars.uses.get(id(value), ())]
            if len(definitions) != 1 or not isinstance(definitions[0], ir.SetReg):
                return None
            read = definitions[0].value
            if isinstance(read, ir.Op) and read.name == "sext":
                read = read.args[0]
            else:
                return None
            if not (isinstance(read, ir.Load) and (self.fields.get(id(read)) or (None,))[0] == struct):
                return None
            if not self.negative_here(value.index, pointers.STRUCTS[struct] * 8):
                return None
            return f"{kept[0]} - (0u - {self.expr(value)}) / {pointers.STRUCTS[struct]}u"
        return None

    def negative_here(self, index, bits):
        """True when the only way to the block of the statement being written is a test that register 'index', cut to
        'bits', is negative, and the block has not set the register before."""
        found = next(((label, block) for label, block in self.function.blocks.items()
                      if any(statement is self.current for statement in block.statements)), None)
        if found is None:
            return False
        label, block = found
        for statement in block.statements:
            if statement is self.current:
                break
            if index in self.vars.statement_defs(statement):
                return False
        before = [other for other in self.function.blocks.values() if label in other.successors()]
        if len(before) != 1 or not isinstance(before[0].end, ir.Branch) \
                or before[0].end.target == before[0].end.otherwise:
            return False
        condition, holds = before[0].end.condition, before[0].end.target == label
        if not isinstance(condition, ir.Op) or condition.name not in ("lt", "le"):
            return False
        left, right = condition.args
        return self.sign_test(condition.name, left, right, holds, index, bits)

    @staticmethod
    def sign_test(name, left, right, holds, index, bits):
        """True when 'left' NAME 'right' ('lt' or 'le', signed), or its opposite when it does not hold, says that
        register 'index' cut to 'bits' is below 0."""
        def is_value(node):
            while isinstance(node, ir.Op) and node.name in ("trunc", "fits", "sext") and node.bits >= bits:
                node = node.args[0]
            return isinstance(node, ir.Reg) and node.index == index

        def is_zero(node):
            return isinstance(node, ir.Const) and node.value == 0
        if name == "lt" and holds:
            return is_value(left) and is_zero(right)
        return name == "le" and not holds and is_zero(left) and is_value(right)

    def stored_link(self, statement):
        """The C of the link the 32-bit store 'statement' writes, where its value is a whole link out of the
        program's data (link_element: an element of a table of links or a native record's link member, the pointer
        the C keeps); None for any other value."""
        if statement.bits != 32:
            return None
        found = self.link_element(statement.value)
        return found[0] if found is not None else None

    def stored(self, value, bits):
        """C for a value written to memory of 'bits' bits: a variable or a halfword that is wider than the
        destination (but narrower than an int, which converts silently) says the cut with a cast."""
        value = cprint.lane_cut(value, bits)
        inner = value
        while isinstance(inner, ir.Op) and inner.name in ("zext", "fits", "trunc"):
            inner = inner.args[0]
        if isinstance(inner, ir.Reg) and (inner.index not in self.context
                                          or inner.index in self.scratch_context):
            width = self.widths.get(self.register_read(inner)[0], 32)
        elif isinstance(inner, ir.Load):
            # (the halfword of a byte of a memory of HALF_AREAS cut to its low byte: the byte itself)
            width = 8 if self.half_access(inner.address, inner.bits, id(inner)) and value is not inner \
                else inner.bits
        else:
            width = 32
        if bits < width < 32:
            return f"({cprint.UNSIGNED[bits]})" + self.printer.wrap(self.printer.any(value), cprint.UNARY)
        return self.expr(value)

    def narrowed(self, value, bits):
        """C for a value assigned to a variable of 'bits' bits: the bits above are dead, so a constant
        drops them and a wider value says the cut with a cast."""
        if bits >= 32:
            return self.expr(value)
        top = self.word_top(value) if bits == 8 and self.emitter.link_records else None
        if top is not None:
            return top    # (the byte on top of a 24-bit link: a member of its record)
        if isinstance(value, ir.Const):
            if bits == cpu.current.address_bits and value.bits == bits:
                return self.expr(value)    # a variable as wide as an address may hold one: named if it is
            return cprint.literal(value.value & ir.MASKS[bits], bits)
        value = cprint.lane_cut(value, bits)    # (the same as for a write to memory: stored)
        inner = value
        while isinstance(inner, ir.Op) and inner.name in ("zext", "fits", "trunc"):
            if inner.name == "trunc" and inner.bits <= bits:
                return self.exact(inner)    # already cut to the variable's width or less
            inner = inner.args[0]
        if inner.bits <= bits:
            return self.expr(value)
        return f"({cprint.UNSIGNED[bits]})" + self.printer.wrap(self.printer.any(value), cprint.UNARY)

    def assignment(self, lvalue, statement, signed=False):
        """'lvalue = value;', or 'lvalue op= x;' when the value is the lvalue itself and something."""
        placed = device_scopes.stored_place(self, statement) if memory.DEVICE_SCOPES else None
        if placed is not None:
            return f"{lvalue} = {placed};"    # (a place worked out into a field: memory.DEVICE_SCOPES)
        value = statement.value
        while isinstance(value, ir.Op) and value.name in ("trunc", "fits") and value.bits == statement.bits:
            value = value.args[0]
        if isinstance(value, ir.Op) and value.name in ("add", "sub", "and", "or", "xor") and value.bits == statement.bits:
            left, right = value.args

            def reads_target(node):
                return isinstance(node, ir.Load) and node.address == statement.address and node.bits == statement.bits
            if not reads_target(left) and value.name != "sub" and reads_target(right):
                left, right = right, left
            if reads_target(left):
                if lvalue.startswith(("AS", "AT")) and value.name in ("and", "or", "xor") and isinstance(right, ir.Const):
                    better = self.whole_bits(statement.address, statement.bits, id(statement), right.value,
                                             0xFF if value.name == "and" else 0)
                    if better is not None:
                        text, constant, bits = better
                        if self.emitter.ram_fields:
                            linked = self.state_link_bits(better[0], value.name, better[1])
                            if linked is not None:
                                return linked
                        symbol = {"and": "&=", "or": "|=", "xor": "^="}[value.name]
                        return f"{text} {symbol} {cprint.literal(constant, bits)};"
                return self.compound(lvalue, value.name, right)
        constant = statement.value
        while isinstance(constant, ir.Op) and constant.name in ("trunc", "fits") and constant.bits == statement.bits:
            constant = constant.args[0]
        if signed and isinstance(constant, ir.Const) and statement.bits == 32 and self.rom_address_name(constant):
            return f"{lvalue} = {self.rom_address_name(constant)};"
        if signed and isinstance(constant, ir.Const):
            # a signed field or variable gets the number it holds: -4, not 0xFCu
            return f"{lvalue} = {cprint.signed_literal(constant.value & ((1 << statement.bits) - 1), statement.bits)};"
        return f"{lvalue} = {self.stored(statement.value, statement.bits)};"

    def all_zero(self, node):
        """'a | b' for a test that several named fields or variables read at once are all 0
        (AS16(floor_slope) == 0u is (floor_slope | floor_type) == 0u); None when it is not that."""
        while isinstance(node, ir.Op) and node.name in ("zext", "fits"):
            node = node.args[0]
        if not isinstance(node, ir.Load):
            return None
        found = self.memory(node.address, node.bits, id(node))
        if found is None or not found[0].startswith(("AS", "AT")):
            return None
        pieces = self.tiling(node.address, node.bits, id(node))
        if pieces is None or len(pieces) < 2:
            # (whole fields of a record of the program ROM's inside the record the access is in, composed_read's
            # pieces: each as it is. Only with ROM fields, so that the C of a game with none is as it was)
            field = self.fields.get(id(node))
            if not (self.emitter.rom_fields and field is not None and field[0] in pointers.ROM_STRUCTS):
                return None
            pieces = self.covering(node.address, node.bits, id(node))
            if pieces is None or len(pieces) < 2 or any(
                    within or count * 8 != width for _, count, _, width, _, within in pieces):
                return None
            return " | ".join(text for _, _, text, _, _, _ in pieces)
        return " | ".join(text for _, _, text in pieces)

    def bit_test(self, node):
        """'x & mask' for a test of bits of a part of a named field or variable (AS8(flags) & 4u), on the
        whole field or variable that holds them (flags & 4u); None when it is not that."""
        if not isinstance(node, ir.Op) or node.name != "and":
            return None
        load, mask = node.args
        if isinstance(load, ir.Const):
            load, mask = mask, load
        while isinstance(load, ir.Op) and load.name in ("zext", "fits", "trunc"):
            load = load.args[0]
        if not isinstance(load, ir.Load) or not isinstance(mask, ir.Const):
            return None
        found = self.memory(load.address, load.bits, id(load))
        if found is None or not found[0].startswith(("AS", "AT")):
            return None
        better = self.whole_bits(load.address, load.bits, id(load), mask.value & ((1 << load.bits) - 1), 0)
        if better is None:
            return None
        text, constant, bits = better
        return f"{text} & {cprint.literal(constant, bits)}"

    def state_link_bits(self, text, operation, constant):
        """C for a link into the state (memory.RAM_FIELDS) that 'text' names, changed by 'operation' with
        'constant' on its bits: the pointer moved to the record of the array of its records in the structure
        that holds the link that the bits give, worked out at every record of it in every block of the state
        (&area->object_lists[(host_of(area)->frame_list - area->object_lists) ^ 1]); None for a place that is no
        such link. The decompile stops where the bits give no record of the array."""
        field = self.rom_field(text)
        if field is None or field[1] is not None or not self.emitter.state_link(None, field[2]):
            return None
        base, _family, member, kind, bias = field
        owner = next(each[0] for each in self.emitter.record_fields if each[1] == member)
        host = self.rom_host(base, None, member)
        size = pointers.STRUCTS.get(kind, 0)
        arrays = [(start, name, count) for start, (name, inner, count)
                  in self.emitter.layouts.nested.get(owner, {}).items() if inner == kind and count > 1]
        stop = SystemExit(f"RAM_FIELDS: {self.function.name}: {text} {operation} 0x{constant:X}: the bits of a link "
                          f"into the state give no record of an array of {kind} in {owner}")
        if operation != "xor" or bias or not size or len(arrays) != 1 or constant % size:
            raise stop
        start, name, count = arrays[0]
        step = constant // size
        blocks = [address + record * pointers.STRUCTS[owner]
                  for address, _member, struct, records in memory.STATE_BLOCKS if struct == owner
                  for record in range(records or 0)]
        if not blocks:
            raise stop
        for block in blocks:
            for number in range(count):
                place = ((block + start + number * size) ^ constant) - block - start
                if place % size or place // size != number ^ step or not 0 <= place // size < count:
                    raise stop
        array = f"{base}->{name}"
        return f"{host} = &{array}[({host} - {array}) ^ {step}];"

    def whole_bits(self, address, bits, key, constant, fill):
        """For an operation with 'constant' on the access of 'bits' at 'address': the named field or
        variable that holds every byte it changes or tests (a byte of the constant other than 'fill'),
        and the constant for it (its other bytes 'fill'): (C, constant, bits), or None."""
        size = bits // 8
        touched = [index for index in range(size) if (constant >> cpu.byte_shift(index, size)) & 0xFF != fill]
        if not touched:
            return None
        found = self.exact_holder(address, bits, key, touched[0], touched[-1] + 1)
        if found is None:
            return None
        text, before, width = found
        value = 0
        for index in range(width // 8):
            byte = index - before
            part = (constant >> cpu.byte_shift(byte, size)) & 0xFF if 0 <= byte < size else fill
            value |= part << cpu.byte_shift(index, width // 8)
        return text, value, width

    def exact_holder(self, address, bits, key, low, high):
        """The narrowest field or variable with a name of its own (no AS/AT) that holds bytes [low, high)
        of the access of 'bits' at 'address': (C, how many bytes it starts before the access, its bits),
        or None."""
        field = self.fields.get(key)
        if field is not None and field[0] in pointers.STRUCTS:
            struct, offset, base, base_offset, kind_family = field[:5]
            layouts = self.emitter.layouts
            family = self.field_family(field)
            candidates = set()
            for start in range(offset + low, offset + low - 4, -1):
                width = layouts.fields.get(struct, {}).get(start)
                if width is None:
                    _, inner, inner_start = layouts.member_target(struct, start)    # (a member structure's field)
                    if inner != struct:
                        width = layouts.fields.get(inner, {}).get(inner_start)
                if width is not None:
                    candidates.add((start, width))
                for (overlay_start, overlay_bits) in layouts.overlays.get(struct, {}):
                    if overlay_start == start:
                        candidates.add((start, overlay_bits))
                if family is not None:
                    scoped = layouts.scoped_field(struct, family, start)
                    if scoped is not None:
                        candidates.add((scoped[2], scoped[3]))
                    for (overlay_start, overlay_bits) in layouts.scoped_overlays.get(struct, {}).get(family, {}):
                        if overlay_start == start:
                            candidates.add((start, overlay_bits))
            for start, width in sorted(candidates, key=lambda candidate: candidate[1]):
                if start <= offset + low and offset + high <= start + width // 8:
                    text = self.field_lvalue((struct, start, base, base_offset, kind_family) + field[5:], width)
                    if not text.startswith(("AS", "AT")):
                        return text, offset - start, width
            return None
        value = memory.constant_address(address)
        if field is not None or value is None:
            return None
        named = self.emitter.memory
        candidates = []
        scoped = named.family_items(self.global_family) if self.global_family else {}
        for start in range(value + low, value + low - 4, -1):
            if start in scoped:
                candidates.append((scoped[start].bits, start, scoped[start].c))
                continue
            item = named.variables.get(memory.own_copy(start))
            if item is not None and not item.indexed:
                candidates.append((item.bits, start, item.c))
            for width in (8, 16, 32):
                overlay = named.overlays.get((start, width))
                if overlay is not None:
                    candidates.append((width, start, overlay.c))
        for width, start, name in sorted(candidates):
            if start <= value + low and value + high <= start + width // 8 and not memory.bus_only(start, width):
                return name, value - start, width
        return None

    def marked_name(self, node):
        """mark_text's C for a constant with a mark (MARK_NAMES), kept in the emitter's printed_marks with its function
        and its width: what tools/check_marks.py checks; None otherwise."""
        text = mark_text(node)
        if text is not None:
            if (self.function.name, id(node)) not in self.emitter.printed_marks:
                self.new_marks.append((self.function.name, id(node)))
            self.emitter.printed_marks[self.function.name, id(node)] = (node.mark, node.bits, node.value)
        return text

    def rom_address_name(self, node):
        """NAME_ADDRESS for a constant that is the address of a table, data or code of the program ROM with
        a name, where it can only be that: not a whole 16.16 number (0x80000 is 8.0) nor one below 0x10000,
        nor what the code masks, shifts or multiplies. A field that holds a number (z, speed_x) can hold
        such an address too ("z = ending_dust_cloud_frames_ADDRESS"), as can a base an offset is added to
        ("palette_list += sign_palette_lists_ADDRESS"). None otherwise."""
        found = self.rom_address_name_of(node)
        # (with a mark, its name in place of the one found, and only where one was found: what the callers do with
        # it does not change)
        marked = self.marked_name(node) if found is not None else None
        return marked if marked is not None else found

    def rom_address_name_of(self, node):
        """rom_address_name's name, by the value."""
        if not isinstance(node, ir.Const) or node.bits != cpu.current.address_bits or id(node) in self.numbers()                 or node.number:
            return None
        value = node.value
        if value < 0x10000 or not value & 0xFFFF or not memory.program_rom(value):
            return None
        named = self.emitter.address_text(value)
        if named is not None:
            return named[0]
        code_name = self.emitter.code_addresses.get(value)
        if code_name is not None and memory.CODE_FIELDS:
            raise SystemExit(f"{self.function.name}: the code address {value:06X} used other than stored into a "
                             f"code field (memory.CODE_FIELDS)")
        return code_name

    def compound(self, lvalue, operation, right):
        """'lvalue op= right;', or ++ and --; adding 0xFFFFFFFA takes 6 away, as the expressions say it."""
        named = self.rom_address_name(right) if operation in ("add", "sub") else None
        if (named is None and operation in ("add", "sub") and isinstance(right, ir.Const) and right.value != 1
                and not (right.value >> (right.bits - 1) and (1 << right.bits) - right.value < 0x10000)):
            # (a marked constant by its label's name, with MARK_NAMES, where the number below would be written as it
            # is: not turned into its negative, nor into ++ or --)
            named = self.marked_name(right)
        if named is not None:
            return f"{lvalue} {'+=' if operation == 'add' else '-='} {named};"
        if operation in ("add", "sub") and isinstance(right, ir.Const):
            bits = right.bits
            value = right.value & ((1 << bits) - 1)
            if value >> (bits - 1) and (1 << bits) - value < 0x10000:
                operation = "sub" if operation == "add" else "add"
                value = (1 << bits) - value
            if value == 1:
                return f"{lvalue}{'++' if operation == 'add' else '--'};"
            return f"{lvalue} {'+=' if operation == 'add' else '-='} {cprint.literal(value, bits)};"
        symbol = {"add": "+=", "sub": "-=", "and": "&=", "or": "|=", "xor": "^="}[operation]
        if operation == "and" and isinstance(right, ir.Const):
            cleared = cprint.inverted_mask(right.value, right.bits)
            if cleared is not None:
                return f"{lvalue} &= {cleared};"
        return f"{lvalue} {symbol} {self.expr(right)};"

    def numbers(self):
        """ids of the constants that are numbers whatever their value: what the code masks, shifts,
        multiplies, divides or adds with, and whole 16.16 values (0x80000 is 8.0 and the address of
        spawn_objects_by_handler) outside an object's handler, and but for a board memory's start the
        function puts in a variable it reads or writes memory through (ram_cursor = VIDEO_RAM)."""
        if hasattr(self, "_numbers"):
            return self._numbers
        found = set()
        summed = set()
        pointing = self.address_variables()
        numeric = {"and", "or", "xor", "mul", "mulu", "shl", "shr", "sar", "div", "divu", "rem",
                   "remu", "udiv", "urem", "sdiv", "srem"}
        for block in self.function.blocks.values():
            for statement in block.statements + [block.end]:
                for expression in ir.statement_expressions(statement):
                    for node in ir.walk(expression):
                        if isinstance(node, ir.Op) and (node.name in numeric or node.name.startswith("helper:")):
                            found |= {id(arg) for arg in node.args if isinstance(arg, ir.Const)}
                        elif isinstance(node, ir.Op) and node.name in ("add", "sub"):
                            summed |= {id(arg) for arg in node.args if isinstance(arg, ir.Const)}
                        elif isinstance(node, ir.Const) and not node.value & 0xFFFF:
                            hit = self.fields.get(id(statement))
                            if isinstance(statement, ir.Store) and statement.value is node \
                                    and hit is not None and hit[:2] == (pointers.OBJECT, dataflow.handler_slot()):
                                continue
                            if isinstance(statement, ir.SetReg) and statement.value is node \
                                    and node.value in BOARD_MEMORIES \
                                    and self.vars.def_name(statement, statement.index) in pointing:
                                continue
                            found.add(id(node))
        if NUMBERS_BY_FIELD:
            found |= self.field_numbers()
        self._numbers = found
        self._summed = summed
        return found

    def field_numbers(self):
        """ids of the constants the function stores into a field symbols.txt types as a number, or compares with
        what one holds (NUMBERS_BY_FIELD): an object's or a layer's x and y are positions, whatever the program
        has at that address"""
        def bare(node):
            while isinstance(node, ir.Op) and node.name in ("zext", "sext", "trunc", "fits"):
                node = node.args[0]
            return node
        found = set()
        for block in self.function.blocks.values():
            for statement in block.statements + [block.end]:
                if isinstance(statement, ir.Store):
                    value = bare(statement.value)
                    if isinstance(value, ir.Const) and self.holds_number(statement, statement.bits, statement):
                        found.add(id(value))
                for expression in ir.statement_expressions(statement):
                    for node in ir.walk(expression):
                        if not (isinstance(node, ir.Op) and node.name in COMPARISONS and len(node.args) == 2):
                            continue
                        for constant, other in (node.args, node.args[::-1]):
                            other = bare(other)
                            if isinstance(constant, ir.Const) and isinstance(other, ir.Load) \
                                    and self.holds_number(other, other.bits, statement):
                                found.add(id(constant))
        return found

    def holds_number(self, node, bits, statement=None):
        """True for an access (a load, or a store's statement) of the whole of a field symbols.txt names and types
        as a number: no structure, region or code after its type, in its family's view or the structure's"""
        hit = self.fields.get(id(node))
        if hit is None or hit[0] not in pointers.STRUCTS:
            return False
        struct, offset = hit[0], hit[1]
        layouts = self.emitter.layouts
        family = self.field_family(hit, statement)
        scoped = layouts.scoped_field(struct, family, offset) if family is not None else None
        if scoped is not None:
            # (a pointer in the family's view, or in the view of a family it is a kind of, is no number)
            pointed = any(key[0] == struct and key[2] == offset and (family == key[1] or family.startswith(key[1] + "_"))
                          for key in pointers.SCOPED_TARGETS)
            return scoped[2] == offset and scoped[3] == bits and not scoped[1].startswith("unk_") and not pointed
        if layouts.lookup(struct, offset) != (offset, bits):
            return False
        name = layouts.names.get(struct, {}).get(offset, "unk_")
        return not name.startswith("unk_") and (struct, offset) not in pointers.TARGETS

    def address_variables(self):
        """The variables the function reads or writes memory through (in the address of a load or a store)."""
        found = set()
        for block in self.function.blocks.values():
            for statement in block.statements + [block.end]:
                addresses = [statement.address] if isinstance(statement, ir.Store) else []
                for expression in ir.statement_expressions(statement):
                    addresses += [node.address for node in ir.walk(expression) if isinstance(node, ir.Load)]
                for address in addresses:
                    for node in ir.walk(address):
                        if isinstance(node, ir.Reg) and (node.index not in self.context
                                                         or node.index in self.scratch_context):
                            found.add(self.vars.use_name(node))
        found.discard(None)
        return found

    def sum_operands(self):
        """ids of the constants added or taken away: a table's address plus an offset can be one, but code
        is not reached that way."""
        self.numbers()
        return self._summed

    def changed_in_place(self, statement, name):
        """'name op= x;' for an assignment of the variable's own value and something, or None."""
        value = statement.value
        while isinstance(value, ir.Op) and value.name in ("trunc", "fits", "zext"):
            value = value.args[0]
        shifted = cprint.PLAIN_C and isinstance(value, ir.Op) and value.name in ("shl", "shr") \
            and isinstance(value.args[1], ir.Const)
        if not isinstance(value, ir.Op) or value.name not in ("add", "sub", "and", "or", "xor") and not shifted:
            return None
        width = self.widths.get(name, 32)
        if value.bits < width:
            return None    # the operation wraps at fewer bits than the variable holds

        def own(node):
            while isinstance(node, ir.Op) and node.name in ("zext", "fits", "trunc") and node.bits >= width:
                node = node.args[0]
            return isinstance(node, ir.Reg) and node.index == statement.index and node.bits >= width \
                and self.vars.use_name(node) == name
        left, right = value.args
        if shifted:
            left, count = cprint.one_shift(value.name, left, right.value)
            return f"{name} {'<<=' if value.name == 'shl' else '>>='} {count};" if own(left) and count < width else None
        if not own(left) and value.name != "sub" and own(right):
            left, right = right, left
        if not own(left):
            return None
        return self.compound(name, value.name, right)

    def effect(self, statement):
        name = statement.name
        args = statement.args
        if name in text_sprites.CALLS:
            return text_sprites.emit(self, statement)    # (memory.TEXT_SPRITE_CALLS, step 9 v9f)
        if name == "frame_wait":
            if memory.FRAME_WAIT_PLACES:
                return [f"frame_wait({task_starts.frame_ready_place(self, args[0])});"]
            return [f"frame_wait({self.expr(args[0])});"]
        if name == "take_interrupts":
            return ["take_interrupts();"]
        if name == "frame_end":
            return ["frame_end();"]
        if name == "swap_tasks":
            return ["swap_tasks();"]
        if name == "halt":
            return ["halt();"]
        if name == "invalid_operand":
            return [f"invalid_operand(0x{args[0].value:06X}u);"]
        if name == "load_privileged":
            handlers = rom_copies.load_privileged(self, *args)
            if handlers is not None:
                return handlers
            return [f"load_privileged({self.expr(args[0])}, {self.expr(args[1])});"]
        if name == "write_psw":
            value = self.fresh("psw")
            return [f"{value} = {self.expr(args[0])};", f"psw_write({value});"] \
                + self.flags_from(value, self.live_flags(statement))
        if name == "update_psw":
            mask = args[1]
            if isinstance(mask, ir.Const) and not mask.value & 0xF:
                # only control bits change: the flags stay as they are
                if mask.value == PSW_INTERRUPTS and isinstance(args[0], ir.Const):
                    return ["interrupts_on();" if args[0].value & PSW_INTERRUPTS else "interrupts_off();"]
                return [f"psw_update(psw, {self.expr(args[0])}, {self.expr(mask)});"]
            value = self.fresh("psw")
            flags = ", ".join(self.use(("f", flag)) for flag in cpu.current.flags)
            return [f"{value} = psw_update(psw_read({flags}), {self.expr(args[0])}, {self.expr(args[1])});"] \
                + self.flags_from(value, self.live_flags(statement))
        if name == "move_string":
            copied = rom_copies.copy(self, statement) if memory.ROM_COPIES else None
            if copied is not None:
                return copied
            ended = string_ends.emit(self, statement) if memory.STRING_END_POINTERS else None
            if ended is not None:
                return ended
            members = self.member_device_copies(statement) if memory.MEMBER_DEVICE_COPIES else None
            if members is not None:
                return members    # (members of a structure into a device's places: memory.MEMBER_DEVICE_COPIES)
            moved = device_moves.emit(self, statement) if memory.DEVICE_MOVES else None
            if moved is not None:
                return moved    # (between two places of devices: memory.DEVICE_MOVES)
            copied = draw_copies.emit(self, statement) if memory.DRAW_RECORD_COPIES else None
            if copied is not None:
                return copied    # (a record of the state's into one of the board's: memory.DRAW_RECORD_COPIES)
            shorter = self.string_move(statement)
            if shorter is not None:
                helper = re.match(r"(\w+)\(", shorter)
                return [shorter] + (self.call_syncs(helper.group(1), shorter) if helper else [])
            if self.device_places.places and self.device_places.text(args[2]) is not None:
                raise EmitError(f"{self.function.name}: a move into a device's place that no helper makes")
            source, length1, dest, length2, size, fill, downward = (self.exact(arg) for arg in args)
            # (R26, the fill, only where the move fills)
            fill_value = "0u" if isinstance(args[5], ir.Const) and not args[5].value else self.fill_register()
            return [f"move_string({source}, {length1}, {dest}, {length2}, {size}, {fill}, {downward}, "
                    f"{fill_value}, &{self.register_set(27)}, &{self.register_set(28)});"]
        if name in ("move_bits_down", "move_bits_up"):
            values = ", ".join(self.exact(arg) for arg in args)
            return [f"{name}({values}, &{self.register_set(27)}, &{self.register_set(28)});"]
        if name == "search_bytes":
            searched = string_ends.search(self, statement) if memory.STRING_END_POINTERS else None
            if searched is not None:
                return searched
            values = ", ".join(self.exact(arg) for arg in args)
            return [f"search_bytes({values}, &{self.register_set(27)}, &{self.register_set(28)});"]
        if name == "search_bits_up":
            values = ", ".join(self.exact(arg) for arg in args[:4])
            return [f"{self.register_set(args[4].value)} = {name}({values}, &{self.register_set(28)});"]
        if name in ("divx", "divux"):
            divisor, register, _ = args
            if not isinstance(register, ir.Const) or register.value >= 29:
                raise EmitError(f"{self.function.name}: {name} into memory")
            low = self.register_set(register.value)
            high = self.register_set(register.value + 1)
            lines = [f"{name}_pair({self.exact(divisor)}, &{low}, &{high});"]
            live = self.after.get(id(statement), set())
            if ("f", "s") in live:
                lines.append(f"{self.use(('f', 's'))} = {low} >> 31;")
            if ("f", "z") in live:
                lines.append(f"{self.use(('f', 'z'))} = (uint32_t)({low} == 0u);")
            return lines
        raise EmitError(f"{self.function.name}: effect {name}")

    def string_move(self, statement):
        """A MOVCU/MOVCD that copies or fills whole elements, when nothing reads the end addresses it leaves
        in R27 and R28, as one of support.h's move_* and set_* (or None)."""
        source, length1, dest, length2, size, fill, downward = statement.args
        if not all(isinstance(arg, ir.Const) for arg in (size, fill, downward)) or size.value not in (1, 2):
            return None
        if any(variable[0] == "r" and variable[1] in (27, 28) for variable in self.after.get(id(statement), set())):
            return None
        unit = "bytes" if size.value == 1 else "halfwords"
        if length1 == length2:
            if memory.TYPED_MOVES and not downward.value and isinstance(length1, ir.Const):
                typed = self.typed_move(source, dest, length1.value * size.value)
                if typed is not None:
                    return typed
            if memory.TYPED_SLICE_MOVES and not downward.value and isinstance(length1, ir.Const):
                sliced = self.slice_move(source, dest, length1.value, size.value)
                if sliced is not None:
                    return sliced    # (two structures' slices: memory.TYPED_SLICE_MOVES)
            if memory.BOARD_SLICE_MOVES and not downward.value and isinstance(length1, ir.Const):
                sliced = self.board_slice_move(source, dest, length1.value, size.value)
                if sliced is not None:
                    return sliced    # (the board's values and the state's: memory.BOARD_SLICE_MOVES)
            # the same count both ways: a copy (MOVCD from the last element down, for overlapping moves)
            backward = "_backward" if downward.value else ""
            place = self.device_places.move_place(dest)
            if place is not None and memory.COPIES_INTO_DEVICES and not downward.value \
                    and isinstance(length1, ir.Const):
                # (the values of an array the C names, as it has them: memory.COPIES_INTO_DEVICES)
                values_at = self.typed_slice(source, length1.value, size.value)
                if values_at is not None:
                    self.emitter.device_copies_used.add(self.entry)
                    called = device_calls.call(self, "copy_values_at", place=dest)
                    return f"{called or 'copy_values_at'}({place}, {values_at}, {self.exact(length1)});"
            if place is not None:    # (into a device's places, device_places.py)
                helper = device_calls.call(self, f"move_{unit}{backward}_at", place=dest) or f"move_{unit}{backward}_at"
                return f"{helper}({place}, {self.address_argument(source)}, {self.exact(length1)});"
            return f"move_{unit}{backward}({self.address_argument(dest)}, {self.address_argument(source)}, " \
                   f"{self.exact(length1)});"
        if fill.value and not downward.value and length1 == ir.Const(0, length1.bits):
            if memory.TYPED_MOVES and size.value == 1 and isinstance(length2, ir.Const):
                typed = self.typed_fill(dest, length2.value)
                if typed is not None:
                    return typed
            typed = self.typed_array_fill(dest, size.value, length2, self.fill_register())
            if typed is not None:
                return typed
            place = self.device_places.move_place(dest)
            if place is not None:    # (into a device's places, device_places.py)
                helper = device_calls.call(self, f"set_{unit}_at", place=dest) or f"set_{unit}_at"
                return f"{helper}({place}, {self.exact(length2)}, {self.fill_register()});"
            return f"set_{unit}({self.address_argument(dest)}, {self.exact(length2)}, {self.fill_register()});"
        return None

    def typed_array_fill(self, dest, size, length, value):
        """For a halfword fill with 'value' (its C) whose destination is a pointer the C keeps into an array of the
        board's areas, or a constant place of one that the fill does not run past: fill_halfwords(pointer, count,
        value) for an array of halfwords, memset for one of bytes of a memory of HALF_AREAS (each halfword the fill
        writes is one of its bytes, on the low lane), or None."""
        if size != 2 or not memory.BOARD_ARRAY_HELPERS or not memory.array_kinds():
            return None

        def fill(place, kind):
            if memory.element_bytes(kind) != 2:
                return None
            if memory.half_kind(kind):
                return f"memset({place}, {value}, {self.exact(length)});"
            celled = cell_fills.fill(self, kind, place, self.exact(length), value) \
                if memory.CONSTANT_CELL_FILLS else None    # (a constant the C writes, step 9 t9h)
            if celled is None and memory.TEXT_CELL_CALLS:
                celled = text_cells.fill(self, kind, place, self.exact(length), value)
            if celled is not None:
                return celled    # (cells of the text layer: the layer's fill, TEXT_CELL_CALLS, step 9 t9b)
            if memory.TEXT_CELL_STORAGE:
                cell_storage.fill(self, kind)    # (no fill of cells as halfwords, step 9 t9h)
            return f"fill_halfwords({place}, {self.exact(length)}, {value});"
        kept = self.kept_node(dest)
        if kept is not None and kept[1] in memory.array_kinds():
            return fill(kept[0], kept[1])
        moved = self.moved_array_fill(dest) if memory.BOARD_MOVED_POINTERS else None
        if moved is not None:
            return fill(*moved)
        if isinstance(dest, ir.Const) and isinstance(length, ir.Const):
            address = dest.value & 0xFFFFFF
            found = memory.array_value(address, 16)
            if found is not None and found[2] in memory.array_kinds() and found[4] + length.value <= found[3]:
                return fill(f"&{memory.array_place(address, 16)}", found[2])
        return None

    def moved_array_fill(self, dest):
        """(C, kind) of the place a halfword fill starts at where 'dest' is a pointer the C keeps into an array of
        halfwords of the board's areas moved by a constant number of bytes, a whole number of its values
        (memory.BOARD_MOVED_POINTERS: line_select_table - 224, the road's line select tables of the other pages);
        None for any other."""
        base, offset = constant_parts(dest)
        kept = self.kept_node(base) if offset else None
        if kept is None or kept[1] not in memory.array_kinds() or memory.element_bytes(kept[1]) != 2 or offset % 2:
            return None
        self.emitter.moved_fills_used.add(self.entry)
        count = offset // 2
        return (f"{kept[0]} + {count}" if count > 0 else f"{kept[0]} - {-count}"), kept[1]

    def fill_register(self):
        """The variable a string move's fill (R26) is read from."""
        name = self.vars.implicit_name(self.current, 26) if 26 not in self.context else None
        return name if name is not None else self.use(("r", 26))

    def address_argument(self, node):
        """C for what a helper takes as an address: a constant one by its name, or as a place in the work
        RAM or one of the board's memories (WORK_RAM + 0x8000u), even with low bits all zero. A variable that holds
        a device's place is none (device_places.py: the helpers that take one are the _at ones)."""
        if not isinstance(node, ir.Const) and self.device_places.places and self.device_places.text(node) is not None:
            raise EmitError(f"{self.function.name}: a device's place where a helper takes an address")
        if isinstance(node, ir.Const):
            marked = self.marked_name(node)
            if marked is not None:
                return marked
            named = self.emitter.address_text(node.value)
            if named is not None:
                return named[0]
            if memory.work_ram(node.value & 0xFFFFFF) and node.value == node.value & 0xFFFFFF:
                offset = node.value - 0x200000
                return "WORK_RAM" if not offset else f"WORK_RAM + 0x{offset:X}u"
        return self.exact(node)

    def typed_move(self, source, dest, length):
        """A C statement for a forward copy of 'length' bytes when the ends are one exact typed thing,
        or None: memset for a source in the ROM's zero block, or an assignment / memcpy for the same type."""
        if length <= 0:
            return None
        destination = self.typed_lvalue(dest, length)
        if destination is None:
            return None
        if self.zero_source(source, length):
            text, _, is_array = destination
            return f"memset({text}, 0, sizeof {text});" if is_array else f"memset(&{text}, 0, sizeof {text});"
        source_typed = self.typed_lvalue(source, length)
        if source_typed is None or source_typed[1] != destination[1]:
            return None
        if not self.copy_proven_disjoint(source, dest, length):
            return None
        dest_text, _, dest_array = destination
        source_text = source_typed[0]
        if dest_array:
            return f"memcpy({dest_text}, {source_text}, sizeof {dest_text});"
        return f"{dest_text} = {source_text};"

    def typed_fill(self, dest, length):
        """memset for a fill of 'length' bytes with the fill register's byte (R26) when the destination is one exact
        typed thing (typed_lvalue), or None."""
        destination = self.typed_lvalue(dest, length)
        if destination is None:
            return None
        text, _, is_array = destination
        value = self.fill_register()
        return f"memset({text}, {value}, sizeof {text});" if is_array else f"memset(&{text}, {value}, sizeof {text});"

    def zero_source(self, source, length):
        """True when 'source' is a constant address whose whole range lies inside ZERO_BLOCK."""
        if memory.ZERO_BLOCK is None:
            return False
        if not isinstance(source, ir.Const):
            return False
        start = source.value & 0xFFFFFF
        end = start + length
        block_start, block_end = memory.ZERO_BLOCK
        return block_start <= start and end <= block_end

    def copy_proven_disjoint(self, source, dest, length):
        """True when the source and destination ranges are proven not to overlap: both at constant addresses,
        or both so many bytes on from the same base (two members of one structure). Two other pointers may
        point at the same place (a function handed the same record twice), where a memcpy or a structure's
        assignment would be undefined, so nothing else proves it."""
        s_base, s_off = constant_parts(source)
        d_base, d_off = constant_parts(dest)
        if isinstance(s_base, ir.Const) and isinstance(d_base, ir.Const):
            s_start = (s_base.value + s_off) & 0xFFFFFF
            d_start = (d_base.value + d_off) & 0xFFFFFF
        elif s_base == d_base:
            s_start, d_start = s_off, d_off
        else:
            return False
        return not (s_start < d_start + length and d_start < s_start + length)

    def typed_slice(self, node, count, width):
        """memory.TYPED_TABLE_COPIES: C for a pointer to the first of 'count' values 'width' bytes wide at 'node', where
        they are values of one array the C names, one after the other: of the game's state, or a member of a
        structure a register points at (typed_lvalue: its first and its last value, NAME[i] and NAME[i + count - 1]),
        or of an array of the board's areas at a constant address (memory.array_value). None for any other."""
        if count <= 0:
            return None
        base, offset = constant_parts(node)
        if isinstance(base, ir.Const):
            address = (base.value + offset) & 0xFFFFFF
            found = memory.array_value(address, width * 8)
            if found is not None and memory.element_bytes(found[2]) == width and found[4] + count <= found[3]:
                return f"&{memory.array_place(address, width * 8)}"
            record = memory.record_array_place(address, count * width) if memory.BOARD_RECORD_ARRAYS else None
            if record is not None:
                return record
            sliced = state_slices.element(self, address, count, width) if memory.STATE_ARRAY_SLICES else None
            if sliced is not None:
                return sliced
        first = self.typed_lvalue(node, width)
        if first is None or first[1][:2] != ("scalar", width * 8) or first[2]:
            return None
        start = re.fullmatch(r"(.+)\[(\d+)\]", first[0])
        if start is None:
            return None
        if count > 1:
            last = self.typed_lvalue(ir.op("add", (node, ir.Const((count - 1) * width, 32)), 32), width)
            end = re.fullmatch(r"(.+)\[(\d+)\]", last[0]) if last is not None and last[1] == first[1] else None
            if end is None or end.group(1) != start.group(1) or int(end.group(2)) != int(start.group(2)) + count - 1:
                return None
        return f"&{first[0]}"

    def typed_lvalue(self, node, length):
        """(C lvalue, a key of its C type, whether it is an array) for exactly 'length' bytes at 'node',
        or None: a state item or member of the game's state, or a member of a structure a register points at."""
        if length <= 0:
            return None
        base, offset = constant_parts(node)
        if isinstance(base, ir.Const):
            return self.typed_state_lvalue(base, offset, length)
        if isinstance(base, ir.Reg):
            return self.typed_pointer_lvalue(base, offset, length)
        if isinstance(base, ir.Load):
            return self.typed_loaded_lvalue(base, offset, length)
        return None

    def typed_state_lvalue(self, base, offset, length):
        """typed_lvalue() for a constant work RAM address."""
        address = (base.value + offset) & 0xFFFFFF
        if not memory.work_ram(address) or not memory.work_ram(address + length - 1):
            return None
        for item in self.emitter.memory.state_items():
            if item.host:
                count = item.count if item.indexed else 1
                if count is None:
                    continue
                size = item.bits // 8 * count
                if item.address < address + length and address < item.address + size:
                    return None
        for item in self.emitter.memory.state_items():
            if item.address == address and not item.host:
                count = item.count if item.indexed else 1
                if count is None:
                    continue
                if item.bits // 8 * count == length:
                    key = ("array", ("scalar", item.bits, item.signed), count) if item.indexed else \
                        ("scalar", item.bits, item.signed)
                    return item.c, key, bool(item.indexed)
        if memory.all_blocks() and memory.STATE is not None:
            for block_addr, member, structure, count in memory.all_blocks():
                if structure is None:
                    continue
                block_size = pointers.STRUCTS.get(structure, 0)
                if block_size == 0:
                    continue
                total_size = block_size * count
                if address < block_addr or address + length > block_addr + total_size:
                    continue
                element_index = (address - block_addr) // block_size
                element_offset = (address - block_addr) % block_size
                if element_index >= count:
                    continue
                if element_index == 0 and element_offset == 0 and length == total_size:
                    if count == 1:
                        return f"{memory.block_owner(block_addr)}->{member}", ("struct", structure), False
                    return f"{memory.block_owner(block_addr)}->{member}", ("array", ("struct", structure), count), True
                if element_offset == 0 and length == block_size:
                    if count == 1:
                        return f"{memory.block_owner(block_addr)}->{member}", ("struct", structure), False
                    return f"{memory.block_owner(block_addr)}->{member}[{memory.record_index(member, element_index, structure)}]", \
                        ("struct", structure), False
                if count == 1:
                    prefix = f"{memory.block_owner(block_addr)}->{member}."
                else:
                    prefix = f"{memory.block_owner(block_addr)}->{member}[{element_index}]."
                return self.layout_lvalue(structure, element_offset, length, prefix)
        if memory.STATE is not None and memory.VARIABLES is not None and address >= memory.VARIABLES:
            return self.layout_lvalue("global", address - memory.VARIABLES, length, f"{memory.STATE}->")
        return None

    def linked_family(self, node):
        """memory.LINKED_FAMILY_PLACES: the family of the objects register read 'node' (one of the function's own
        pointers) points at the start of, where pointers.py's notes of the statement being written say it holds a
        link of a family (symbols.txt's object.FAMILY: name_entry_lcd's name_entry); None for any other."""
        moves = getattr(self.fields, "moves", None)
        kind = moves.get(id(self.current), ({}, None))[0].get(node.index) if moves else None
        if kind is None or kind[0] != pointers.OBJECT or kind[1] != 0:
            return None
        return pointers.family_of(kind)

    def family_layout_lvalue(self, family, offset, length, prefix):
        """memory.TYPED_SLICE_MOVES: layout_lvalue's (C lvalue, key, whether it is an array) for exactly 'length'
        bytes at 'offset' of an object of 'family', inside a structure of the family's view
        (prefix + name_entry.time.characters[0]); None for any other."""
        layouts = self.emitter.layouts
        view = layouts.views.get(pointers.OBJECT, {}).get(family)
        if view is None:
            return None
        for start, (member, kind, number) in layouts.scoped_nested.get(pointers.OBJECT, {}).get(family, {}).items():
            size = pointers.STRUCTS.get(kind, 0)
            if not size or not start <= offset < start + size * number:
                continue
            first, inside = divmod(offset - start, size)
            if inside + length > size:
                return None
            path = f"{prefix}{view}.{member}" + (f"[{first}]" if number > 1 else "")
            if not inside and length == size:
                return path, ("struct", kind), False
            return self.layout_lvalue(kind, inside, length, path + ".")
        return None

    def slice_owner(self, node):
        """memory.TYPED_SLICE_MOVES: the structure the place 'node' is in, by the pointer the C reaches it through (a
        pointer it keeps, a link field's), or None."""
        base, _offset = constant_parts(node)
        if isinstance(base, ir.Reg):
            held = self.kept_node(base)
            return held[1] if held is not None else None
        hit = self.fields.get(id(base)) if isinstance(base, ir.Load) else None
        if hit is None:
            return None
        target = pointers.TARGETS.get((hit[0], hit[1]))
        if hit[0] == pointers.OBJECT:
            family = self.field_family(hit)
            scoped = pointers.SCOPED_TARGETS.get((hit[0], family, hit[1])) if family is not None else None
            target = scoped if scoped is not None else target
        return target[0].partition(".")[0] if target is not None else None

    def holds_struct(self, outer, inner):
        """True where a structure 'outer' holds a structure 'inner' (layouts' nested structures, any deep)."""
        pending, seen = [outer], set()
        while pending:
            struct = pending.pop()
            if struct == inner:
                return True
            if struct in seen:
                continue
            seen.add(struct)
            pending.extend(kind for _name, kind, _count in self.emitter.layouts.nested.get(struct, {}).values())
        return False

    def slice_move(self, source, dest, count, width):
        """memory.TYPED_SLICE_MOVES: memcpy for a forward copy of 'count' values 'width' bytes wide from 'source' to
        'dest', where each end is values of one array (typed_slice) and the two are in two different structures
        neither of which holds the other; None for any other copy."""
        if count < 2:
            return None
        first, second = self.slice_owner(dest), self.slice_owner(source)
        if first is None or second is None or first == second or first not in pointers.STRUCTS \
                or second not in pointers.STRUCTS or self.holds_struct(first, second) \
                or self.holds_struct(second, first):
            return None
        values_to, values_from = self.typed_slice(dest, count, width), self.typed_slice(source, count, width)
        if values_to is None or values_from is None:
            return None
        made_places.SLICE_MOVES.add(self.function.name)
        return f"memcpy({values_to}, {values_from}, 0x{count * width:X}u);"

    def board_slice_move(self, source, dest, count, width):
        """memory.BOARD_SLICE_MOVES: memcpy for a forward copy of 'count' values 'width' bytes wide between values of
        an array of BOARD_BLOCKS at a constant address and values of one array that is no memory of the board's (the
        state's, the program's data: typed_slice), either way; None for any other copy."""
        if count < 2:
            return None
        ends = []
        for node in (dest, source):
            base, offset = constant_parts(node)
            address = (base.value + offset) & 0xFFFFFF if isinstance(base, ir.Const) else None
            ends.append(address is not None and memory.array_value(address, width * 8) is not None)
        if ends[0] == ends[1]:
            return None
        other = source if ends[0] else dest
        base, offset = constant_parts(other)
        if not isinstance(base, ir.Const) or memory.plain_hardware((base.value + offset) & 0xFFFFFF)                 or memory.hardware_area((base.value + offset) & 0xFFFFFF):
            return None
        values_to, values_from = self.typed_slice(dest, count, width), self.typed_slice(source, count, width)
        if values_to is None or values_from is None:
            return None
        self.emitter.board_slices_used.add(self.entry)
        called = block_calls.copy(self, dest, values_from, count, width) if memory.BLOCK_CALLS else None
        if called is not None:
            return called    # (values copied into the video's registers as the layer's call: memory.BLOCK_CALLS)
        return f"memcpy({values_to}, {values_from}, 0x{count * width:X}u);"

    def member_device_copies(self, statement):
        """memory.MEMBER_DEVICE_COPIES: the lines of a copy into a device's places from members of a structure one
        after the other (each a value, or values of an array, of the copy's width), one copy_values_at for each
        member in order, where the source is no one array's values (string_move's); None for any other move."""
        source, length1, dest, length2, size, _fill, downward = statement.args
        if not all(isinstance(arg, ir.Const) for arg in (length1, size, downward)) or length1 != length2 \
                or downward.value or size.value not in (1, 2) or not memory.COPIES_INTO_DEVICES:
            return None
        if any(variable[0] == "r" and variable[1] in (27, 28) for variable in self.after.get(id(statement), set())):
            return None
        count, width = length1.value, size.value
        if self.device_places.move_place(dest) is None or self.typed_slice(source, count, width) is not None:
            return None
        base, offset = constant_parts(dest)
        lines, at = [], 0
        while at < count:
            node = source if not at else ir.op("add", (source, ir.Const(at * width, 32)), 32)
            found = next(((values, number) for number in range(count - at, 1, -1)
                          for values in (self.typed_slice(node, number, width),) if values is not None), None)
            if found is None:
                single = self.typed_lvalue(node, width)
                if single is None or single[2] or single[1][:2] != ("scalar", width * 8):
                    return None
                found = f"&{single[0]}", 1
            moved = offset + at * width
            moved_to = base if not moved else ir.op("add", (base, ir.Const(moved & 0xFFFFFFFF, 32)), 32)
            place = self.device_places.move_place(moved_to)
            if place is None:
                return None
            called = device_calls.call(self, "copy_values_at", place=moved_to) or "copy_values_at"
            lines.append(f"{called}({place}, {found[0]}, {self.exact(ir.Const(found[1], 32))});")
            at += found[1]
        if len(lines) < 2:
            return None
        made_places.MEMBER_COPIES.add(self.function.name)
        self.emitter.device_copies_used.add(self.entry)
        return lines

    def typed_pointer_lvalue(self, base, offset, length):
        """typed_lvalue() for a register holding a pointer to a game structure plus a constant offset."""
        held = self.kept_node(base)
        if held is None:
            return None
        name, struct = held
        size = pointers.STRUCTS.get(struct, 0)
        if size == 0:
            return None
        if offset < 0 or offset + length > size:
            return None
        if offset == 0 and size == length:
            return f"*{name}", ("struct", struct), False
        return self.layout_lvalue(struct, offset, length, f"{name}->")

    def typed_loaded_lvalue(self, base, offset, length):
        """typed_lvalue() for a pointer read from a field that symbols.txt says points at a structure (field screen 24
        race u32 race: RACE(screen->race)) plus a constant offset."""
        hit = self.fields.get(id(base))
        if hit is None:
            return None
        target = pointers.TARGETS.get((hit[0], hit[1]))
        if memory.TYPED_SLICE_MOVES and hit[0] == pointers.OBJECT:
            # (a family's link, over the field all objects have there: name_entry_lcd's name_entry over parent)
            family = self.field_family(hit)
            scoped = pointers.SCOPED_TARGETS.get((hit[0], family, hit[1])) if family is not None else None
            target = scoped if scoped is not None and "." in scoped[0] else target
        if target is None or target[1] != base.bits:
            return None
        struct = target[0]
        if "." in struct and memory.TYPED_SLICE_MOVES:
            # (an object of a family a link leads to: the place in the family's view, memory.TYPED_SLICE_MOVES)
            struct, _dot, family = struct.partition(".")
            kept = made_places.loaded_pointer(self, base, struct) if struct == pointers.OBJECT else None
            if kept is None or offset < 0 or offset + length > pointers.STRUCTS.get(struct, 0):
                return None
            return self.family_layout_lvalue(family, offset, length, f"{kept}->")
        size = pointers.STRUCTS.get(struct, 0)
        if size == 0 or offset < 0 or offset + length > size:
            return None
        pointer = f"{struct.upper()}({self.printer.any(base).text})"
        kept = made_places.loaded_pointer(self, base, struct)
        if kept is not None:
            pointer = kept    # (the link the C keeps as a pointer: memory.STATE_LINKED_COPIES)
        if offset == 0 and size == length:
            return f"*{pointer}", ("struct", struct), False
        return self.layout_lvalue(struct, offset, length, f"{pointer}->")

    def layout_lvalue(self, struct, offset, length, prefix):
        """(C lvalue, key, whether it is an array) for exactly 'length' bytes at 'offset' of 'struct',
        or None."""
        nested = self.emitter.layouts.nested.get(struct, {})
        for nest_offset, (name, nest_struct, count) in nested.items():
            nest_size = pointers.STRUCTS.get(nest_struct, 0)
            if nest_size == 0:
                continue
            if offset < nest_offset or offset + length > nest_offset + nest_size * count:
                continue
            elem_index = (offset - nest_offset) // nest_size
            elem_offset = (offset - nest_offset) % nest_size
            if elem_index >= count:
                continue
            if elem_index == 0 and elem_offset == 0 and length == nest_size * count:
                if count == 1:
                    return f"{prefix}{name}", ("struct", nest_struct), False
                return f"{prefix}{name}", ("array", ("struct", nest_struct), count), True
            if elem_offset == 0 and length == nest_size:
                if count == 1:
                    return f"{prefix}{name}", ("struct", nest_struct), False
                return f"{prefix}{name}[{elem_index}]", ("struct", nest_struct), False
            if count == 1:
                return self.layout_lvalue(nest_struct, elem_offset, length, f"{prefix}{name}.")
            return self.layout_lvalue(nest_struct, elem_offset, length, f"{prefix}{name}[{elem_index}].")
        found = self.emitter.layouts.lookup(struct, offset) or pointers.array_holding(struct, offset)
        if found is None:
            return None
        field_offset, field_bits = found
        field_size = field_bits // 8
        names = self.emitter.layouts.names.get(struct, {})
        signed = self.emitter.layouts.signed.get(struct, {})
        if field_offset != offset:
            if field_size != length or (offset - field_offset) % field_size != 0:
                return None
            elem_index = (offset - field_offset) // field_size
            count = self.emitter.layouts.array_count(struct, field_offset)
            if count is None or elem_index >= count:
                return None
            name = names.get(field_offset)
            if name is None:
                return None
            return (f"{prefix}{name}[{elem_index}]",
                    ("scalar", field_bits, signed.get(field_offset, False)), False)
        if field_size == length:
            name = names.get(offset)
            if name is None:
                return None
            count = self.emitter.layouts.array_count(struct, offset)
            if count is not None and count > 1:
                return f"{prefix}{name}[0]", ("scalar", field_bits, signed.get(offset, False)), False
            return f"{prefix}{name}", ("scalar", field_bits, signed.get(offset, False)), False
        count = self.emitter.layouts.array_count(struct, offset)
        if count is not None and count > 0:
            if field_size * count == length:
                name = names.get(offset)
                if name is None:
                    return None
                return (f"{prefix}{name}",
                        ("array", ("scalar", field_bits, signed.get(offset, False)), count), True)
        return None

    def arguments(self, target, return_address, entry=None):
        values = []
        second = self.emitter.second_entries.get(target)
        if second:
            # which way into it: 0 its first instruction, then the others in order
            values.append("0u" if entry is None else f"{second.index(entry) + 1}u")
        if target in self.emitter.needs_return_address:
            if return_address is None:
                values.append("return_address")
            else:
                values.append(f"0x{return_address:06X}u")
        widths = self.emitter.widths_before(target, self.entry)
        for value in self.emitter.by_value(target):
            if value[0] != "r":
                values.append(self.use(value))
                continue
            if self.never_set(value[1]):
                # nothing in this function sets the register, and it is no parameter of its own: 0
                values.append("NULL" if self.emitter.param_structs.get(target, {}).get(value[1]) else "0u")
                continue
            split = memory.SPLIT_RECORD_PARAMS.get(self.emitter.names[target]) == value[1]    # (SPLIT_RECORD_PARAMS)
            held = self.inlined_value(self.current, value[1])
            if held is not None and split:
                raise SystemExit(f"SPLIT_RECORD_PARAMS: {self.function.name}: passes {self.emitter.names[target]} "
                                 f"a value put in place, {held}")
            if held is not None:
                values.append(held)     # (the value set for it, put here)
                continue
            name = self.implicit_value(value[1])
            if split:
                values.append(split_params.arguments(self, target, value[1], name))    # (the record's members)
                continue
            wanted = self.emitter.param_structs.get(target, {}).get(value[1])
            if (self.emitter.names[target], value[1]) in memory.ANY_PARAMETERS:
                if name not in self.local_pointers:
                    raise SystemExit(f"ANY_PARAMETERS: {self.function.name} gives {self.emitter.names[target]} {name}, "
                                     "which is no pointer of its own")
                # (any pointer, as it is; one that walks its record, the place it is at)
                values.append(self.walk_place(name, value[1])[len("address_of("):-1] if name in self.walks else name)
                continue
            if wanted is not None and name in self.walks and wanted in memory.STATE_ELEMENT_PARAMS \
                    and self.walk_offset(value[1]):
                # (a walk at a field of values of the state's RAM: walk_read_here, walk_values)
                values.append(f"&{name}->{self.walk_values(self.local_pointers[name], self.walk_offset(value[1]), wanted)}")
                continue
            if wanted is not None:
                # (the callee takes a pointer)
                entering = self.emitter.param_offsets.get(target, {}).get(value[1], 0)
                if entering:
                    # (one that comes in that far into a record of its kind: the record)
                    if name in self.walks and self.local_pointers.get(name) == wanted \
                            and self.walk_offset(value[1]) == entering:
                        values.append(name)
                    else:
                        place = self.walk_place(name, value[1]) if name in self.walks else \
                            f"address_of({name})" if name in self.local_pointers else name
                        values.append(f"{self.pointer_from(wanted)}({place} - 0x{entering:X}u)")
                    continue
                values.append(state_places.argument(self, self.pointer_argument(name, wanted), value[1], wanted))
                continue
            if name in self.walks:
                name = self.walk_place(name, value[1])    # (the place in its record it points at)
            elif name in self.local_pointers or self.kept_pointer(value[1]) is not None:
                name = f"address_of({name})"    # (the callee takes the address the original passes)
            width = widths.get(value[1], 32)
            reads = self.emitter.param_reads.get(target, {}).get(value[1])
            if reads is not None and self.widths.get(name, 32) > reads:
                self.emitter.wide_params_used.add((target, value[1]))    # (memory.CALLER_WIDE_PARAMETERS)
            # a parameter narrower than the variable takes its low bits, and says so
            values.append(name if self.widths.get(name, 32) <= width else f"({cprint.UNSIGNED[width]}){name}")
        for value in self.emitter.by_pointer(target):
            values.append("&" + (self.register_set(value[1]) if value[0] == "r" else self.use(value)))
        return ", ".join(values)

    def never_set(self, index):
        """True if the call being written reads a register this function never sets and does not take:
        its variable still holds the 0 it starts with."""
        if index in self.context:
            return False
        reaching = self.vars.implicit.get((id(self.current), index))
        return reaching == frozenset([("entry", index)]) and index not in self.vars.entry_registers

    def call_expression(self, target, return_address, entry=None):
        target, entry = self.emitter.resolve(target, entry)
        if target not in self.emitter.names:
            raise EmitError(f"{self.function.name}: calls {target:06X}, which is no function")
        arguments = self.arguments(target, return_address, entry)
        handed = draw_handed.argument(self, target) if memory.DRAW_HANDED else None    # (the image: DRAW_HANDED)
        if handed is not None:
            arguments = f"{handed}, {arguments}" if arguments else handed
        return f"{self.emitter.names[target]}({arguments})"

    def call_text(self, target, return_address, entry=None):
        """The call as a statement; the value it returns goes to its variable."""
        returned = self.emitter.returned(self.emitter.resolve(target, entry)[0])
        call = self.call_expression(target, return_address, entry)
        if returned is None or id(self.current) in self.unread_calls:
            return f"{call};"
        if returned[0] == "r" and isinstance(self.current, ir.Call):
            live = self.after.get(id(self.current))
            if live is not None and not any(variable[0] == "r" and variable[1] == returned[1] for variable in live):
                return f"{call};"    # nothing reads what it returns
        if returned[0] == "r" and isinstance(self.current, ir.TailCall) \
                and returned[1] not in self.end_registers(ir.Return()):
            if TAIL_CALL_GLOBALS and returned[1] in self.context:
                callee = self.emitter.resolve(target, entry)[0]
                if self.emitter.result_bits.get(callee, register_bits(returned[1])) < register_bits(returned[1]):
                    # (its other bits would be lost, where the original's callee leaves the register's)
                    raise EmitError(f"{self.function.name}: {self.emitter.names[callee]} returns part of "
                                    f"{self.emitter.context_name(returned[1])}, a global variable here")
                held = self.emitter.result_structs.get(callee)
                return (f"{self.emitter.context_name(returned[1])} = "
                        f"{self.converted(call, held, self.kept_pointer(returned[1]))};")
            return f"{call};"    # a tail call whose value this function does not hand back
        if DEAD_FLAG_RESULTS and returned[0] == "f":
            if isinstance(self.current, ir.Call):
                live = self.after.get(id(self.current))
                if live is not None and not any(variable[0] == "f" and variable[1] == returned[1] for variable in live):
                    return f"{call};"    # nothing reads the flag it hands back
            elif isinstance(self.current, ir.TailCall) and returned not in self.results \
                    and returned != self.returned:
                return f"{call};"    # a tail call whose flag this function does not hand back
        target_name = self.register_set(returned[1]) if returned[0] == "r" else self.use(returned)
        if returned[0] == "r":
            held = self.emitter.result_structs.get(self.emitter.resolve(target, entry)[0])
            wanted = self.local_pointers.get(target_name) or self.kept_pointer(returned[1])
            return f"{target_name} = {self.converted(call, held, wanted)};"
        return f"{target_name} = {call};"

    def call_syncs(self, callee, line):
        """After a call of 'callee' (a function or a support.h helper such as move_halfwords) that
        memory.ROM_FIELD_SYNCS names for this function, a clear of a record's bytes by address: the line that
        makes the host part of the record there again from its bytes, host_sync_at(the call's first argument);
        else []."""
        if (self.function.name, callee) not in memory.ROM_FIELD_SYNCS:
            return []
        first = line.find("(") + 1
        depth = 0
        for index in range(first, len(line)):
            if line[index] in "([":
                depth += 1
            elif line[index] in ")]":
                if not depth:
                    break
                depth -= 1
            elif line[index] == "," and not depth:
                break
        argument = line[first:index].strip()
        if not argument:
            raise SystemExit(f"ROM_FIELD_SYNCS: {self.function.name}: {line} takes no address to sync after")
        # (the address of a record the C keeps a pointer to, of a structure with a host part: its own sync)
        found = re.fullmatch(r"address_of\((\w+)\)", argument)
        if found is not None:
            name = found.group(1)
            struct = self.local_pointers.get(name) or next(
                (self.emitter.pointer_struct(index) for index in self.context
                 if self.emitter.context_name(index) == name), None)
            if struct in self.emitter.record_structs:
                return [f"{struct}_sync({name});"]
        return [f"host_sync_at({argument});"]

    def call(self, statement):
        if statement.target is not None:
            line = self.call_text(statement.target & 0xFFFFFF, statement.return_address)
            callee = self.emitter.names.get(self.emitter.resolve(statement.target & 0xFFFFFF)[0])
            return [line] + self.call_syncs(callee, line)
        if statement.slot is not None:
            if memory.CODE_FIELDS:
                # the slot holds a function's number: the runtime's call_function runs it from game_functions[],
                # and refuses a number that is no function's
                value = statement.address
                while isinstance(value, ir.Op) and value.name in ("zext", "fits", "trunc"):
                    value = value.args[0]
                if isinstance(value, ir.Load):
                    found = self.code_field(id(value), value.address) or self.code_field(id(statement), value.address)
                else:
                    found = self.code_field(id(statement), statement.address)
                if found:
                    return [f"call_function({self.expr(statement.address)});"]
                raise SystemExit(f"{self.function.name}: call_code of a value that is not a code field "
                                 f"(memory.CODE_FIELDS)")
            return [f"call_code({self.expr(statement.address)});"]
        if not statement.choices:
            raise EmitError(f"{self.function.name}: a computed call with no known targets")
        indexed = switch_index(statement.address, statement.choices, self.emitter.read32)
        if indexed is not None:
            # a call through a table: on the index the table is read with
            index, numbers = indexed
            lines = [f"switch ({self.exact(index)})", "{"]
            for choice in sorted(statement.choices, key=lambda choice: min(numbers[choice])):
                lines += [f"case {number}:" for number in sorted(numbers[choice])]
                lines += ["\t" + self.call_text(choice, statement.return_address), "\tbreak;"]
            lines += checked_default("", self.expr(statement.address)) + ["}"]
            return lines
        offsets = offset_switch(statement.address, statement.choices)
        if offsets is not None:
            # into a table of code: on the offset into it
            offset, positions = offsets
            lines = [f"switch ({self.exact(offset)})", "{"]
            for choice in sorted(statement.choices, key=lambda choice: positions[choice]):
                lines += [f"case 0x{positions[choice]:X}u:", "\t" + self.call_text(choice, statement.return_address),
                          "\tbreak;"]
            lines += checked_default("", self.expr(statement.address)) + ["}"]
            return lines
        across = self.index_switch_across(statement.address, statement.choices, statement)
        if across is not None:
            # (the table read in the block before, its index still what it was: on the index)
            index, numbers = across
            lines = [f"switch ({self.exact(index)})", "{"]
            for choice in sorted(statement.choices, key=lambda choice: min(numbers[choice])):
                lines += [f"case {number}:" for number in sorted(numbers[choice])]
                lines += ["\t" + self.call_text(choice, statement.return_address), "\tbreak;"]
            lines += checked_default("", self.expr(statement.address)) + ["}"]
            return lines
        labels = self.function_labels(statement.address, statement.choices)
        target = self.expr(statement.address)
        lines = [f"switch ({target})", "{"]
        if not re.fullmatch(r"\w+", target):
            # (the address once, for the cases and the default)
            value = target
            target = self.fresh("jump_target")
            lines = [f"{target} = {value};", f"switch ({target})", "{"]
        for choice in statement.choices:
            lines += [f"case {labels[choice]}:", "\t" + self.call_text(choice, statement.return_address), "\tbreak;"]
        lines += checked_default("", target, statement.choices) + ["}"]
        return lines

    def ending(self, end):
        """Lines for a block end that leaves the function."""
        self.current = end
        if isinstance(end, ir.Return):
            return self.copy_out() + [self.return_text()]
        if isinstance(end, ir.TailCall):
            # (a function with other results has them to copy back after the call: RETURN_FLAG's)
            if self.returned is not None and not self.results \
                    and self.emitter.returned(self.emitter.resolve(end.target, end.entry)[0]) == self.returned:
                self.not_copied.update(self.results)
                callee = self.emitter.resolve(end.target, end.entry)[0]
                call = self.call_expression(end.target, None, end.entry)
                if self.call_syncs(self.emitter.names.get(callee), call):
                    raise SystemExit(f"ROM_FIELDS: {self.function.name}: {call} returns its value, no line after it")
                return [f"return {self.converted(call, self.emitter.result_structs.get(callee), self.emitter.result_structs.get(self.entry))};"]
            line = self.call_text(end.target, None, end.entry)
            callee = self.emitter.names.get(self.emitter.resolve(end.target, end.entry)[0])
            return [line] + self.call_syncs(callee, line) + self.copy_out() + [self.return_text()]
        if isinstance(end, ir.InterruptReturn):
            if not (isinstance(end.frame, ir.Const) and end.frame.value == 0):
                raise EmitError(f"{self.function.name}: RETIS drops stack")
            if self.has_results:
                raise EmitError(f"{self.function.name}: an interrupt handler with results")
            return ["return;"]
        raise EmitError(f"{self.function.name}: block end {end!r}")

    def copy_out(self):
        """Back through the result pointers: of a register, only the parts the function may write; the
        caller's other bits stay as they were."""
        lines = []
        for value in self.results:
            name, text = self.emitter.result_name(self.entry, value), self.out_value(value)
            if value[0] == "r" and isinstance(self.current, ir.Return) and self.vars.unchanged(self.current, value[1]):
                # (nothing on the way here wrote the register: through its pointer nothing would be written either)
                continue    # as it came in: the caller's variable already holds it (after a tail call it may not)
            if value[0] == "r":
                mask = self.emitter.written_mask(self.entry, value[1])
                if not mask:
                    self.not_copied.add(value)
                    continue    # it never writes it (a result only for the others it shares a signature with)
                if mask != 0xFFFFFFFF and memory.STATE_PAGE_STEPS and self.entry in self.emitter.page_handbacks \
                        and self.emitter.handback_struct(self.entry, value[1]) is not None:
                    lines.append(f"*p_{name} = {text};")
                    continue
                if mask != 0xFFFFFFFF:
                    width = self.widths.get(text, 32)
                    part = text if width <= mask.bit_length() else f"({text} & 0x{mask:X}u)"
                    lines.append(f"*p_{name} = (*p_{name} & 0x{~mask & 0xFFFFFFFF:X}u) | {part};")
                    continue
            lines.append(f"*p_{name} = {text};")
        return lines

    def out_value(self, value):
        if value[0] != "r":
            return self.use(value)
        name = self.register_value(value[1])
        struct = self.emitter.handback_struct(self.entry, value[1])
        if struct is not None:
            # (a result a handback line types: the pointer the C keeps, as it is)
            held = self.local_pointers.get(name) or self.kept_pointer(value[1])
            if held is None or (name in self.walks and self.walk_offset(value[1])):
                raise SystemExit(f"handback {self.function.name} R{value[1]}: {name} is no pointer to {struct} where the "
                                 "function ends")
            return name if held == struct else f"({self.emitter.pointer_ctype(struct)}){name}"
        if name in self.walks and self.walk_offset(value[1]):
            return self.walk_place(name, value[1])    # (the place in its record it points at)
        if value == self.returned:
            return self.converted(name, self.local_pointers.get(name), self.emitter.result_structs.get(self.entry))
        return f"address_of({name})" if name in self.local_pointers else name

    def return_text(self):
        if self.returned is None:
            return "return;"
        held = self.inlined_value(self.current, self.returned[1]) if self.returned[0] == "r" else None
        return f"return {held};" if held is not None else f"return {self.out_value(self.returned)};"

    # ---- the tree of structure.py ----

    def nodes(self, nodes, depth):
        lines = []
        run = []    # consecutive blocks of straight code: one run for the reroll (a block a step of 256 LDIs)
        for position, node in enumerate(nodes):
            if self.emitter.reroll and isinstance(node, structure.Code) and not self.emitter.trace:
                run += self.code_lines(node)
                continue
            if run:
                lines += ["\t" * depth + line for line in rerolled(run)]
                run = []
            lines += self.node(node, depth, position == len(nodes) - 1)
        if run:
            lines += ["\t" * depth + line for line in rerolled(run)]
        return lines

    def code_lines(self, node):
        """A block's statements, as written (an assignment of a variable to itself, two registers that hold one
        variable, does nothing and is left out)"""
        lines = []
        for statement in self.written_statements(node):
            lines += self.printed(statement)
        return lines

    def written_statements(self, node):
        """The statements a block writes: all of them, but the call the if after it has as its test."""
        return node.statements[:-1] if id(node) in self.tested_blocks else node.statements

    # ---- a call written as the test of the if after it (tested_calls.py) ----

    def returned_flag(self, call):
        """The flag the C function 'call' calls returns, where the call can be written in an expression (one
        function known, no line to follow the call), else None."""
        if call.target is None or call.slot is not None:
            return None
        target = self.emitter.resolve(call.target & 0xFFFFFF)[0]
        if target not in self.emitter.signatures or memory.ROM_FIELD_SYNCS:
            return None
        returned = self.emitter.returned(target)
        return returned[1] if returned is not None and returned[0] == "f" else None

    def call_flag(self, target, flag):
        """(whether the C of a call of 'target' reads the variable of 'flag', whether it sets it)."""
        value = ("f", flag)
        if target not in self.emitter.signatures:
            return True, False
        return (value in self.emitter.by_value(target) or value in self.emitter.by_pointer(target),
                value == self.emitter.returned(target))

    def flag_life(self, statement, flag):
        """(whether the C of 'statement' reads the variable of 'flag', whether it always sets it after that)."""
        reads = any(tested_calls.reads_flag(value, flag) for value in ir.statement_expressions(statement))
        if isinstance(statement, ir.SetFlag):
            return reads, statement.name == flag
        if isinstance(statement, ir.Call):
            if statement.slot is not None:
                return reads, False    # (nothing but the context goes there and back)
            targets = [statement.target & 0xFFFFFF] if statement.target is not None else statement.choices
            found = [self.call_flag(self.emitter.resolve(target)[0], flag) for target in targets]
            return (reads or not found or any(read for read, _ in found),
                    len(found) == 1 and statement.target is not None and found[0][1])
        if isinstance(statement, ir.Effect):
            # (the C of an effect may name the flags where the effect reads or writes them)
            flow = getattr(self.emitter, "flow", None)
            if flow is None or any(("f", flag) in found for found in flow.effect(statement)):
                return True, False
        return reads, False

    def flag_end(self, end, flag):
        """Whether the C of a way out of the function reads the variable of 'flag'."""
        value = ("f", flag)
        reads = any(tested_calls.reads_flag(expression, flag) for expression in ir.statement_expressions(end))
        if isinstance(end, ir.TailCall):
            reads = reads or self.call_flag(self.emitter.resolve(end.target, end.entry)[0], flag)[0]
        return reads or value in self.results or value == self.returned \
            or not isinstance(end, (ir.Return, ir.InterruptReturn, ir.TailCall))

    def condition_text(self, node):
        """The C of an if's condition, with the call it tests in it where that is how it is written."""
        call = self.tested_calls.get(id(node))
        if call is None:
            return self.exact(node.condition)
        self.current = call
        self.tested_text = self.call_expression(call.target & 0xFFFFFF, call.return_address)
        return self.exact(tested_calls.with_value(node.condition, ir.Control(TESTED_CALL)))

    def negated_condition(self, text):
        """The C of the opposite of the do loop's condition printed as 'text' (ring_walks: the test that ends a turn
        and leaves the loop), said directly where structure.negate can; !(text) where no do printed it."""
        condition = self.do_conditions.get(text)
        return self.exact(structure.negate(condition)) if condition is not None else f"!({text})"

    def node(self, node, depth, last):
        pad = "\t" * depth
        if isinstance(node, structure.Label):
            if node.label not in self.labels:
                return []
            return ["\t" * (depth - 1) + f"{self.emitter.label_text(node.label)}:" + (";" if last else "")]
        if isinstance(node, structure.Code):
            lines = []
            if self.emitter.trace and isinstance(node.label, int):
                lines.append(f"game_trace_block(0x{node.label:06X}u);")
            texts = []
            for statement in self.written_statements(node):
                # an assignment of a variable to itself (two registers that hold one variable) does nothing
                texts.append(self.printed(statement))
            if self.emitter.reroll_statements:
                lines += self.rerolled_statements(self.written_statements(node), texts)
            else:
                lines += [line for text in texts for line in text]
            if self.emitter.reroll:
                lines = rerolled(lines)
            return [pad + line for line in lines]
        if isinstance(node, structure.End):
            return [pad + line for line in self.ending(node.end)]
        if isinstance(node, structure.Break):
            return [pad + "break;"]
        if isinstance(node, structure.Continue):
            return [pad + "continue;"]
        if isinstance(node, structure.Goto):
            return [pad + f"goto {self.emitter.label_text(node.label)};"]
        if isinstance(node, structure.Mark):
            value = node.value
            text = ("true" if value.value else "false") if isinstance(value, ir.Const) else self.exact(value)
            return [pad + f"{self.control(node.name)} = {text};"]
        if isinstance(node, structure.If):
            return self.if_lines(node, depth)
        if isinstance(node, structure.Loop):
            body = self.braced(node.body, depth)
            if node.kind == "while":
                return [pad + f"while ({self.exact(node.condition)})"] + body
            if node.kind == "do":
                condition = self.exact(node.condition)
                self.do_conditions[condition] = node.condition    # (its opposite said directly: negated_condition)
                body[-1] = pad + f"}} while ({condition});"
                return [pad + "do"] + body
            return [pad + "for (;;)"] + body
        if isinstance(node, structure.Switch) and isinstance(node.value, ir.EntryPoint):
            # the way the function was entered by (its callers pass it)
            lines = [pad + "switch (entry_point)", pad + "{"]
            for values, body in node.cases:
                lines += [pad + f"case {value}:" for value in values]
                lines += self.nodes(body, depth + 1)
            return lines + [pad + "}"]
        if isinstance(node, structure.Switch):
            indexed = switch_index(node.value, [value for values, _ in node.cases for value in values],
                                   self.emitter.read32, self.emitter.read16)
            if indexed is not None:
                if isinstance(node.value, ir.Load) and node.value.bits == 16:
                    self.emitter.word_switches += 1
                index, numbers = indexed
                lines = [pad + f"switch ({self.exact(index)})", pad + "{"]
                for values, body in node.cases:
                    for number in sorted(n for value in values for n in numbers[value]):
                        lines.append(pad + f"case {number}:")
                    lines += self.nodes(body, depth + 1)
                # an index whose own bits keep it inside the table (quadrant >> 14 of a halfword, 0-3, for
                # four entries) takes no way past it
                covered = {n for found in numbers.values() for n in found}
                largest = largest_value(index)
                if largest is None or largest >= len(covered) or not all(n in covered for n in range(largest + 1)):
                    lines += checked_default(pad, self.expr(node.value))
                return lines + [pad + "}"]
            offsets = offset_switch(node.value, [value for values, _ in node.cases for value in values])
            if offsets is not None:
                offset, positions = offsets
                lines = [pad + f"switch ({self.exact(offset)})", pad + "{"]
                for values, body in node.cases:
                    lines += [pad + f"case 0x{positions[value]:X}u:" for value in values]
                    lines += self.nodes(body, depth + 1)
                lines += checked_default(pad, self.expr(node.value)) + [pad + "}"]
                return lines
            across = self.index_switch_across(node.value, [value for values, _ in node.cases for value in values])
            if across is not None:
                index, numbers = across
                lines = [pad + f"switch ({self.exact(index)})", pad + "{"]
                for values, body in node.cases:
                    for number in sorted(n for value in values for n in numbers[value]):
                        lines.append(pad + f"case {number}:")
                    lines += self.nodes(body, depth + 1)
                lines += checked_default(pad, self.expr(node.value))
                return lines + [pad + "}"]
            entries = word_table_index(node.value, [value for values, _ in node.cases for value in values]) \
                if WORD_CODE_TABLES else None
            if entries is not None:
                index, numbers = entries
                lines = [pad + f"switch ({self.exact(index)})", pad + "{"]
                for values, body in node.cases:
                    lines += [pad + f"case {self.emitter.case_number(value, number)}:"
                              for value in values for number in numbers[value]]
                    lines += self.nodes(body, depth + 1)
                return lines + checked_default(pad, self.expr(node.value)) + [pad + "}"]
            labels = self.function_labels(node.value, [value for values, _ in node.cases for value in values])
            target = self.expr(node.value)
            lines = []
            if not re.fullmatch(r"\w+", target) and (CHECKED_JUMPS or not SWITCH_ON_VALUE):
                # (the address once, for the switch and the default)
                value = target
                target = self.fresh("jump_target")
                lines.append(pad + f"{target} = {value};")
            lines += [pad + f"switch ({target})", pad + "{"]
            for values, body in node.cases:
                lines += [pad + f"case {labels[value]}:" for value in values]
                lines += self.nodes(body, depth + 1)
            lines += checked_default(pad, target, [value for values, _ in node.cases for value in values]) + [pad + "}"]
            return lines
        raise EmitError(f"{self.function.name}: tree node {node!r}")

    def if_lines(self, node, depth):
        pad = "\t" * depth
        lines = [pad + f"if ({self.condition_text(node)})"]
        # an if inside an if with an else takes braces, or the else would belong to the inner one
        needs_braces = bool(node.otherwise) and any(isinstance(inner, structure.If) for inner in node.then)
        lines += self.braced(node.then, depth) if needs_braces else self.body(node.then, depth)
        if node.otherwise:
            if len(node.otherwise) == 1 and isinstance(node.otherwise[0], structure.If):
                chained = self.if_lines(node.otherwise[0], depth)
                lines.append(pad + "else " + chained[0].lstrip("\t"))
                lines += chained[1:]
            else:
                lines.append(pad + "else")
                lines += self.body(node.otherwise, depth)
        return lines

    def body(self, nodes, depth):
        """The body of an if: one simple statement as it is, anything else in braces."""
        inner = self.nodes(nodes, depth + 1)
        simple = len(inner) == 1 and not inner[0].lstrip("\t").startswith(("if ", "for ", "while ", "do", "switch"))
        return inner if simple else self.wrap_braces(inner, depth)

    def braced(self, nodes, depth):
        return self.wrap_braces(self.nodes(nodes, depth + 1), depth)

    @staticmethod
    def wrap_braces(inner, depth):
        pad = "\t" * depth
        return [pad + "{"] + inner + [pad + "}"]

    # ---- the whole function ----

    def prototype(self):
        return self.emitter.definition(self.entry)

    def write(self):
        """The function's C. Written again (once emitter.shared_results is known), only its last steps run."""
        if getattr(self.function, "argument_problem", None):
            raise EmitError(self.function.argument_problem)    # (its stack arguments, decompiler/stackargs.py)
        self.printing = True    # (the text asked for from here on is the C: field_access's refusals hold)
        if self.written is None:
            self.refuse_cut_links()
            if memory.ROM_BACK_LISTS and self.emitter.link_mixed:
                self.refuse_back_numbers()
            if self.tree is None:
                self.tree = structure.structured(self.function, self.control_name)
            tree, self.labels = self.tree
            if tested_calls.ENABLED or tested_calls.DROP_UNREAD:
                self.tested_calls, self.tested_blocks, self.unread_calls, self.tested_counts = tested_calls.find(
                    tree, self.returned_flag, self.flag_life, self.flag_end)
            self.written = self.name_controls(self.nodes(tree, 1))
        body = self.forward_results(list(self.written))
        if memory.STATE_UNREAD_TEMPS and self.unread_temp_lines:
            body = self.drop_unread_temps(body)
        if memory.RECORD_LINKS and getattr(self, "link_step_names", None):
            body = record_links.drop_steps(self, body)    # (a distance only the copies' jumps read: RECORD_LINKS)
        if memory.DRAW_CALLS:
            body = draw_calls.drop_unread(self, body)    # (the values only a sprite's call took: DRAW_CALLS)
        if memory.SPLIT_RECORD_PARAMS:
            body = split_params.body(self, body)    # (its record's members by name: SPLIT_RECORD_PARAMS)
        if self.ring_walk_starts:
            # (a walk from the record before an array starts at its first record, and a ring's from the one before
            # it round the ring: STATE_RING_RECORDS, STATE_RING_OFFSETS)
            body = ring_walks.rotated(body, self.ring_walk_starts, self.function.name, self.negated_condition)
        if memory.BOARD_JUMP_MEMBERS:
            board_jumps.check_function(self)    # (no jump of the program's read as a number: BOARD_JUMP_MEMBERS)
        if RETURN_BOOL and self.returned is not None and self.returned[0] == "f":
            body = returned_directly(body, value_name(self.returned))
        if body and body[-1] == "\treturn;":
            body.pop()    # running off the end returns as well
        if not self.emitter.definition(self.entry).startswith("void ") and ends_in_switch(body) \
                or UNREACHABLE_ENDS and self.returned is not None and body and body[-1] == "\t}":
            # (a function that returns a value and ends in a switch whose every case returns: only an index
            # past the table, which the original never gives, would go on, and the C says it does not; with
            # UNREACHABLE_ENDS, nothing follows the block that ends the body: every way out of it returns)
            body.append("\tunreachable();")
        said = self.emitter.comments.get(self.emitter.names.get(self.entry, self.function.name))
        text = (comment_lines(said) if said else []) + [self.emitter.definition(self.entry), "{"]
        # the names the code mentions, fields (after "->" or ".") aside: an unused variable z is not
        # declared because some OBJECT(...)->z is read
        declarations = self.declarations(set(re.findall(r"(?<![\w.>])[A-Za-z_]\w*", "\n".join(body))))
        text += ["\t" + line for line in declarations]
        body = list(body)
        # (a control variable keeps the name of the code it leads to, a label's, as name_controls gave it)
        self.renumbered = renumbered(text, body, self.emitter.local_name,
                                     set(self.emitter.names.values()) | set(self.emitter.local_names.values())
                                     | {found for name, found in self.controls.items() if found == name})
        if self.emitter.trace:
            text.append(f"\tgame_trace(0x{self.entry:06X}u);")
        if declarations:
            text.append("")
        text += body
        text.append("}")
        said_lines = len(comment_lines(said)) if said else 0
        return "\n".join(text[:said_lines] + self.named_flags(text[said_lines:])) + "\n"

    def named_flags(self, lines):
        """The function's code with its flags' variables by the names symbols.txt gives them ('flag' lines: the
        carry a routine hands back for "found", "done"), the pointer to one as p_NAME (the prototype's already)."""
        names = {flag: name for (entry, flag), name in self.emitter.flag_names.items() if entry == self.entry}
        if not names:
            return lines
        code = "\n".join(lines)
        body = "\n".join(lines[1:])    # (past the definition, which has the prototype's names: NAME, p_NAME)
        for flag, name in sorted(names.items()):
            if re.search(rf"(?<![\w.>]){re.escape(name)}\b", body):
                if (self.entry, flag) in self.emitter.flag_names_given:
                    raise EmitError(f"{self.emitter.names.get(self.entry)}: the flag name '{name}' is taken there")
                # (a name its callees give, taken here by another variable: the variable keeps the flag's name,
                # its pointer takes the prototype's)
                code = re.sub(rf"(?<![\w.>])p_{flag_name(flag)}\b", f"p_{name}", code)
                continue
            code = re.sub(rf"(?<![\w.>])(p_)?{flag_name(flag)}\b", lambda found: (found.group(1) or "") + name, code)
        return code.split("\n")

    @property
    def unread_temp_lines(self):
        """{temporary's C name: {its assignments' lines}} of the temporaries memory.STATE_UNREAD_TEMPS may leave out."""
        if not hasattr(self, "_unread_temp_lines"):
            self._unread_temp_lines = {}
        return self._unread_temp_lines

    def reads_fields_only(self, value):
        """True when 'value' reads no memory but fields of the state's structures that pointers.py places (no
        device, no board's memory, no stack): taking it out takes out no read the machine sees."""
        for node in ir.walk(value):
            if isinstance(node, ir.Load):
                field = self.fields.get(id(node))
                if field is None or field[0] not in pointers.STRUCTS or field[0] in pointers.BOARD_STRUCTS \
                        or field[0] in pointers.ROM_STRUCTS or self.named_device(node.address) is not None:
                    return False
            elif not isinstance(node, (ir.Op, ir.Const, ir.Reg, ir.Temp)):
                return False
        return True

    def drop_unread_temps(self, body):
        """'body' without the assignments of the temporaries no other line names (memory.STATE_UNREAD_TEMPS), where
        the line before ends a statement or opens a block that goes on after it."""
        body = list(body)
        for name, assignments in sorted(self.unread_temp_lines.items()):
            pattern = re.compile(rf"(?<![\w.>]){re.escape(name)}\b")
            naming = [at for at, line in enumerate(body) if pattern.search(line)]
            if not naming or any(body[at].strip() not in assignments for at in naming):
                continue
            if any(at == 0 or not body[at - 1].rstrip().endswith((";", "{"))
                   or (body[at - 1].rstrip().endswith("{") and at + 1 < len(body) and body[at + 1].strip() == "}")
                   for at in naming):
                continue    # (a statement of its own after an if, a label or an empty block: left)
            for at in reversed(naming):
                del body[at]
            self.emitter.unread_temps_used.add(self.function.name)
        return body

    def declarations(self, words):
        """The function's variables; of the ones that start at 0, only those its code ('words') mentions."""
        lines = []
        params = set(self.params)
        declared = {self.emitter.param_name(self.entry, value) for value in self.params}
        for value in ordered(params):
            given = memory.ANY_PARAMETERS.get((self.function.name, value[1]))
            if given is not None:
                struct = self.emitter.param_structs[self.entry][value[1]]
                lines.append(f"{self.emitter.pointer_ctype(struct)}{self.emitter.param_name(self.entry, value)} = {given};")
        for value in self.results:
            if value[0] != "r":
                if DROP_UNREAD_COPIES and value_name(value) not in words:
                    continue
                lines.append(f"uint32_t {value_name(value)} = *p_{value_name(value)};")
                declared.add(value_name(value))
                continue
            if not self.vars.entry_live(value[1]):
                continue    # always written before it is read: an ordinary variable
            shadow = self.emitter.shadow_struct(self.entry, value[1])
            if value[1] in self.emitter.handbacks.get(self.entry, {}) and shadow is None:
                continue    # (taken as one value and handed back as another: what comes in is a parameter)
            name = self.vars.entry_name(value[1])
            if name is None:
                continue    # (what the register held at the start, which nothing reads: no variable)
            if name in self.forwarded:
                continue    # (the caller's pointer goes straight on: forward_results)
            if shadow is not None:
                # (one variable in and out, a pointer inside the function: the number that comes in, as the pointer;
                # copy_out gives its address back)
                lines.append(f"{self.emitter.pointer_ctype(shadow)}{name} = {self.pointer_from(shadow)}"
                             f"(*p_{self.emitter.result_name(self.entry, value)});")
                declared.add(name)
                continue
            if DROP_UNREAD_COPIES and name not in words:
                continue    # (no variable holds it, or nothing uses the one that does)
            width = self.widths.get(name, 32)
            ctype = self.emitter.value_type(value, width)
            cast = "" if width == 32 or ctype == "double" else f"({ctype})"
            lines.append(f"{ctype} {name} = {cast}*p_{self.emitter.param_name(self.entry, value)};")
            declared.add(name)
        if self.controls:
            lines.append("bool " + ", ".join(f"{name} = false" for name in sorted(self.controls.values())) + ";")
        flags = ordered(value for value in self.used if value[0] == "f" and value not in params
                        and value not in self.results and value_name(value) in words)
        declared |= {self.emitter.context_name(index) for index in self.context}    # (globals)
        if flags:
            lines.append("uint32_t " + ", ".join(f"{value_name(value)} = 0" for value in flags) + ";")
        floating = self.float_kinds()
        for bits in (8, 16, 32):
            names = sorted((name for name, width in self.widths.items()
                            if width == bits and name not in declared and name in words and name not in floating
                            and name not in self.local_pointers),
                           key=variable_order)
            if names:
                lines.append(f"{cprint.UNSIGNED[bits]} " + ", ".join(f"{name} = 0" for name in names) + ";")
        kept = {}
        for name, struct in self.local_pointers.items():
            if name not in declared and name in words:
                kept.setdefault(struct, []).append(name)
        for struct, names in sorted(kept.items()):
            lines.append(pointer_declaration(self.emitter.pointer_ctype(struct), sorted(names, key=variable_order)))
        typed_slots = {}
        for offset, name in sorted(self.slots.items(), reverse=True):
            kind = self.slot_kind(offset)
            if kind is not None and name in words:
                typed_slots.setdefault(kind, []).append(name)    # (a slot that holds a pointer: of its kind)
        for struct, names in sorted(typed_slots.items()):
            lines.append(pointer_declaration(self.emitter.pointer_ctype(struct), names))
        floating_slots = self.float_slots()
        for bits in (8, 16, 32, 64):
            names = [name for offset, name in sorted(self.slots.items(), reverse=True)
                     if self.slot_widths[offset] == bits and name in words and offset not in floating_slots
                     and self.slot_kind(offset) is None]
            if names:
                lines.append(f"{cprint.UNSIGNED[bits]} " + ", ".join(f"{name} = 0" for name in names) + ";")
        names = [name for offset, name in sorted(self.slots.items(), reverse=True)
                 if offset in floating_slots and name in words]
        if names:
            lines.append("float " + ", ".join(f"{name} = 0" for name in names) + ";")
        typed_temps = {}
        for key, name in self.temps.items() if memory.ROM_TEMPS else ():
            kind = self.temp_kind(ir.Temp(key, 32))
            if kind is not None and name in words:
                typed_temps.setdefault(kind, []).append(name)    # (a temporary that is a pointer: of its kind)
        for struct, names in sorted(typed_temps.items()):
            lines.append(pointer_declaration(self.emitter.pointer_ctype(struct), names))
        typed_temps = {name for names in typed_temps.values() for name in names}
        for bits in (8, 16, 32, 64):
            names = [name for key, name in self.temps.items()
                     if max(self.temp_bits[key], 32 if self.temp_bits[key] == 1 else 0) == bits and name in words
                     and name not in typed_temps
                     and "temp " + key not in floating]
            if names:
                lines.append(f"{cprint.UNSIGNED[bits]} " + ", ".join(f"{name} = 0" for name in names) + ";")
        for ctype, kind in (("float", "f32"), ("double", "f64")):
            names = sorted(name for name, found in floating.items()
                           if found == kind and not name.startswith("temp ") and name in words and name not in declared)
            names += [name for key, name in self.temps.items() if floating.get("temp " + key) == kind and name in words]
            if names:
                lines.append(f"{ctype} " + ", ".join(f"{name} = 0" for name in names) + ";")
        return lines


class Emitter:
    def __init__(self, functions, signatures, names, context, needs_return_address, memory_, always, read32,
                 trace=False):
        self.memory = memory_
        # {(function, id of the constant): (its mark, bits, value)} of the marks printed by name (MARK_NAMES)
        self.printed_marks = {}
        self.read32 = read32    # reads the program ROM (switch tables)
        self.read16 = None    # ... its 16-bit words, the sound program's (its jump tables: memory.INDEX_SWITCHES)
        self.word_switches = 0    # the switches on the index of a 16-bit jump table
        # (function, key of the read) -> (the function's name, the table's, the read by its name, None where it is
        # known to end inside the table, else why not): what CHECKED_TABLES found, read by its name or not
        self.table_reads = {}
        # {name: address} of the labels and tables the C reads as TABLE{bits}(NAME, offset) (memory.TABLE_OFFSETS)
        self.table_labels = {}
        self.offset_reads = set()    # {(function, id of the address)} of those reads
        self.register_names = {}    # context register -> its name (symbols.txt)
        self.param_widths = {}      # entry -> {register: width of the parameter} (FunctionWriter)
        self.param_reads = {}       # entry -> {register: the bits it reads of a parameter of CALLER_WIDE_PARAMETERS}
        self.wide_params_used = set()    # (entry, register) of those a call passes a wider value
        self.order = None           # entry -> its place among the functions written, with them on threads (in_order)
        self.ready = {}             # entry -> the event that says its param_widths is there (in_order)
        self.param_pointers = {}    # entry -> the registers symbols.txt says it takes pointers to a structure in
        self.param_kinds = {}       # entry -> {register: the pointer kind symbols.txt gives it} (HINTS_OVER_FAMILY)
        self.result_bits = {}       # entry -> bits of the register it returns, where narrower (cleanup.RESULT_BITS)
        self.second_entries = {}    # entry -> its other ways in (decompile.py), taken by entry_point
        self.code_addresses = {}    # address of code calls through memory slots reach -> NAME_ADDRESS (with
                                    # memory.CODE_FIELDS: FUNCTION_name, its number in the state)
        self.rom_fields = []        # (family, member, offset, ctype, bias) of memory.ROM_FIELDS (decompile.py)
        self.record_fields = []     # (struct, member, offset, ctype, bias) of its struct.member entries
        self.board_fields = {}      # ram_fields' links into an array of the board's areas -> the array (C text)
        self.board_low = {}         # of those, the 16-bit ones (memory.BOARD_LINK_PAGES) -> the holder's member
        self.state_low = set()      # (family, member) of the objects' 16-bit links in their own page (STATE_LOW_LINKS)
        self.state_low_used = False
        self.step7_used = set()     # step 7's switches some C was written by (decompile.py stops on one on and unused)
        self.scaled_moves_used = set()    # functions a pointer into the board is moved back by a quotient in
        # (memory.BOARD_SCALED_MOVES)
        self.ram_fields = set()     # (struct, member) of the record fields that are links into the state, and
        #                             ("object.FAMILY", member) of the objects' (memory.RAM_FIELDS)
        self.record_structs = set()  # the structures of record_fields with a host part in the state (not views)
        self.global_fields = []     # (name, address, ctype, bias, struct) of its global.NAME entries
        self.rom_flags = {}         # (struct, link member) -> (the number's name, its bits): memory.ROM_FLAGS
        self.rom_mixed = {}         # (struct or "global", link member) -> the number's name (memory.ROM_MIXED)
        self.mixed_link_addresses = {}    # the variable's address -> the same as mixed_links'
        self.mixed_links = {}       # ("global", link name) -> (the number's name, its array kind): a host pointer
        self.link_tables = {}       # name -> structure: the tables of links the loader makes arrays of pointers of
        #                             (memory.ROM_LINK_TABLES)
        self.own_pointers_used = set()    # the pairs of memory.ROM_OWN_POINTERS, and of ROM_TEMPS, the C has
        self.temps_used = set()
        self.slots_used = set()           # the pairs of memory.ROM_SLOTS a stack slot is of
        self.rings_used = set()           # the rings of pointers.RINGS a pointer is masked in (ring_value)
        self.below_used = set()           # the structures below others reached through UNDER_of (memory.STATE_BELOW)
        self.walk_records_used = set()    # the functions that read a field behind a walking pointer (memory.STATE_WALK_RECORDS)
        self.walk_handbacks_used = set()    # (entry, name): a walking pointer a call sets (memory.STATE_WALK_HANDBACKS)
        self.walk_handed_used = set()    # (entry, name): ... a call sets by its structure (memory.STATE_WALK_HANDED)
        self.walk_held_used = set()    # (entry, name): ... a register that holds a constant moves (memory.STATE_WALK_HELD)
        self.paged_walks_used = set()    # (entry, walk or None) where memory.STATE_PAGED_WALKS made a paged record's pointer
        self.page_steps_used = set()    # (entry, walk) a pointer moves by pages worked out (memory.STATE_PAGE_STEPS)
        self.held_moves_used = set()    # entries a pointer moves by records a register holds (memory.STATE_HELD_MOVES)
        self.param_cycles_used = set()    # (entry, register) the cycles' pass types (memory.STATE_PARAM_CYCLES)
        self.page_slots_used = set()    # (function, slot) that keeps a pointer's page (memory.STATE_PAGE_SLOTS)
        self.low_parts_used = set()       # the functions with a low part made local (memory.SCRATCH_LOW_PARTS)
        self.scratch_handed_used = set()  # the functions with a local web memory.SCRATCH_HANDED made
        self.field_indexes_used = set()   # the functions with an element memory.STATE_FIELD_INDEXES names
        self.passed_elements_used = set()    # the (function, variable) memory.STATE_PASSED_ELEMENTS makes a pointer
        self.passed_records_used = set()    # the (function, variable) memory.ROM_PASSED_RECORDS makes a pointer
        self.record_walks_used = set()    # the functions of memory.STATE_RECORD_WALKS whose move is by a record
        self.state_array_counts_used = set()    # the functions with a value memory.STATE_ARRAY_COUNTS names
        self.array_counts_used = set()    # the functions with a value memory.BOARD_ARRAY_COUNTS names
        self.array_parts_used = set()     # the functions with an access memory.BOARD_ARRAY_PARTS splits
        self.held_counts_used = set()     # the functions with a number memory.BOARD_ARRAY_HELD_COUNTS divides
        self.context_views_used = set()   # the (register, view) of memory.CONTEXT_VIEWS a value was written through
        self.context_view_reads_used = set()    # the (register, view) a value was read through (CONTEXT_VIEW_READS)
        self.table_copies_used = set()    # the functions with a copy memory.TYPED_TABLE_COPIES writes as a memcpy
        self.device_copies_used = set()   # the functions with a copy memory.COPIES_INTO_DEVICES writes from an array
        self.board_link_tables = {}       # memory.BOARD_LINK_TABLES' tables -> their array's member (decompile.py)
        self.board_links_used = set()     # those of them whose pointers the C reads
        self.state_bytes_used = set()     # (function, instruction): a byte of STATE_BYTE_MEMBERS read as its place
        self.ring_records_used = set()    # the functions with a record of a ring memory.STATE_RING_RECORDS names
        self.ring_offset_places = set()   # the functions with a ring's record by a byte offset (STATE_RING_OFFSETS)
        self.ring_offset_stores = set()   # the fields of STATE_RING_OFFSETS with a store proved
        self.ring_offset_evidence = set()  # (field, function): a store taken on the profile's evidence
        self.ring_offset_handbacks = set()  # functions whose handback of a ring's record is left where not written
        self.ring_offset_definitions = set()  # functions with a variable a ring's start plus an offset of it types
        self.ring_walks_used = set()      # functions with a ring's record proved inside it by memory.STATE_RING_WALKS
        self.ring_walk_entries = set()    # (function, register): a parameter taken as a record inside its ring
        self.ring_shifts_used = set()     # functions with a ring's record moved as memory.STATE_RING_SHIFTS has it
        self.ring_evidence_places = set()  # functions with a ring's record by an offset the evidence takes
        self.record_numbers_used = set()  # functions with a record's number in its array (memory.STATE_RECORD_NUMBERS)
        self.record_number_masks = {}     # (function, register): a parameter masking one, below this alignment
        self.pointer_compares_used = set()  # functions comparing two records as pointers (STATE_POINTER_COMPARES)
        self.linked_indexes_used = set()  # functions with an element through a state link (STATE_LINKED_FIELD_INDEXES)
        self.unread_temps_used = set()    # functions a temporary's assignment is left out of (STATE_UNREAD_TEMPS)
        self.moved_fills_used = set()     # functions with a pointer into the board moved by values (BOARD_MOVED_POINTERS)
        self.board_slices_used = set()    # functions with a memcpy between the board's values and others' (BOARD_SLICE_MOVES)
        self.byte_stores_used = set()     # functions that store a byte into a halfword of the board's (BOARD_BYTE_STORES)
        self.low_mixed_used = set()       # the entries of ROM_MIXED that STATE_LOW_MIXED took
        self.nested_views_used = set()    # (family, member) of the views' arrays NESTED_ROM_VIEWS took
        self.view_links_used = set()      # the views' fields RAM_FIELDS makes links into the state (STATE_VIEW_LINKS)
        self.nested_elements_used = set()  # functions with a nested field's address by its path (STATE_NESTED_ELEMENTS)
        self.board_link_walks = {}        # memory.BOARD_LINK_WALKS' kinds -> the array's kind (decompile.py)
        self.board_link_walk_tables = {}  # those kinds -> their tables
        self.byte_counts_used = set()     # the pairs of memory.ROM_BYTE_COUNTS a pointer's move used
        self.link_numbers_used = set()    # the pairs of memory.ROM_LINK_NUMBERS a read used
        self.link_moves = None      # (writer, text, struct, terms, offset) -> the C of a link moved, or None: the
        #                             Z80's moves by 16-bit numbers of elements (z80/links.py)
        self.link_records = {}      # kind -> [(member, offset, what, detail, count)]: the record kinds the loader
        #                             makes native records of (memory.ROM_LINK_RECORDS; pointers.LINK_RECORDS)
        self.link_mixed = {}        # (kind, link member) -> the number's name (memory.ROM_LINK_MIXED)
        self.link_elements = {}     # an elements kind every table of which is one of link_tables -> what its links
        #                             lead to: a pointer that walks such a table walks the loader's pointers
        self.global_place_names = {}    # each name the C gives a global_fields place -> its entry's name
        self.unsynced_stores = {}   # entry -> [(place, offset, size, own)]: stores over a slot of another family's
        #                             ROM field with no sync (object_store_sync), for write_c's check
        self.code_table_names = frozenset()    # the program ROM's tables of code (memory.CODE_TABLES): the C
                                    # keeps them as arrays of the functions' numbers
        self.code_lists = {}        # the program ROM's lists of code (memory.CODE_LIST_ELEMENTS):
                                    # {address: (name, count, [FUNCTION_ names])}
        self.function_switches = set()    # the code addresses the C switches on as function numbers (FunctionWriter.
                                    # function_labels): they join the table of functions (decompile.py)
        self.rom_overwritten = set()    # (family, member): the objects' fields of memory.ROM_OVERWRITTEN
        self.rom_aliases = {}       # (family, member) -> (the other name, the kind it leads to, the C of when the object's
                                    # bytes say it holds that): the objects' fields of memory.ROM_ALIASES
        self.object_link_places = set()    # where the code stores the links objects take (memory.ROM_OBJECT_LINKS)
        self.object_link_members = {}      # and where each one's, by its kind and offset
        self.host_setters = set()   # the members of struct object a link of a native record is stored into through a
                                    # generated host_set_MEMBER (FunctionWriter.statement; decompile.py writes them)
        self.state_setters = set()  # and those a link into the state is (memory.STATE_OBJECT_SETTERS)
        self.struct_kin_used = set()    # the structures of memory.ROM_STRUCT_KIN a variable is typed by
        self.case_numbers = {}      # NAME of the code an entry of WORD_CODE_TABLES sends to -> the entry's number
        self.case_addresses = {}    # address of code a switch on a handler's address runs -> NAME_ADDRESS
        self.replaced = {}          # function name -> the macro its definition is written with (BOARD_ORIGINAL):
                                    # something else puts its own in its place (decompile.py, replaced_functions)
        self.trampolines = {}       # entry -> (function, way in) of a function that only jumps to another
        self.flag_names = {}        # (entry, flag) -> the name symbols.txt gives the function's variable for a flag
        self.flag_names_given = set()    # ... of those, the ones a line gives (the others its callees': inherited)
        self.param_names = {}       # (entry, register) -> the name symbols.txt gives a parameter or result
        self.result_names = {}      # (entry, register) -> the name a "result" line gives what a function
                                    # nothing calls hands back
        self.handbacks = {}         # entry -> {register: (name, structure or None)}: a register the function takes as
                                    # one value and hands back as another (symbols.txt handback lines): the entry
                                    # value a parameter by value, the exit value a result of its own, a pointer to
                                    # the structure where one is given
        self.local_names = {}       # (entry, "entry", "rN") -> the name symbols.txt gives what a register
                                    # holds when the function starts
        self.local_sites = {}       # (address, "rN" or "tN") -> the name symbols.txt gives what it writes
        self.split_webs = False     # every web a function reads its own variable (variables.py)
        self.missing_fields = {}    # (family or "function NAME", offset, bits) -> functions (note_missing)
        self.data_labels = {}       # program ROM address -> name of the data label symbols.txt puts there
        self.code_labels = {}       # address -> name of the code label symbols.txt puts there
        self.comments = {}          # function name -> what the C says above it (symbols.txt comment lines)
        self.shared_results = {}    # function name -> its result pointers some call gives the same variable as
                                    # another one (shared_results)
        self.replaced = {}          # function name -> the macro its definition is written with (BOARD_ORIGINAL):
                                    # something else puts its own in its place (decompile.py, replaced_functions)
        self.raw_addresses = {}     # ROM address printed as a number -> the functions that use it
        self.referenced = set()     # addresses below 0x10000 the program's instructions name (decompile.py)
        self.constants = {}         # (function name, value) -> its name (symbols.txt constant lines)
        self.constants_used = set()  # the (function name, value) of those the C printed
        self.windows = {}           # (function name, low, high) -> (macro, arguments) (symbols.txt window lines)
        self.windows_used = set()   # the (function name, low, high) of those the C printed
        self.writes = {}            # entry -> what a function may write (dataflow summaries)
        self.always = always    # entry -> what a function writes on every path (dataflow summaries)
        self.functions = functions
        self.signatures = signatures
        self.names = names
        self.context = context
        self.needs_return_address = needs_return_address
        self.trace = trace    # every function reports itself to game_trace() when it starts
        self.saved_locals = False    # a stack slot that saves a local variable is saved_NAME (slot_hint)
        self.reroll = False    # runs of one group of statements written as a loop (rerolled)
        # the same, for runs of one group of instructions (the same IR, each group's own temporaries named
        # its own way: rerolled_statements)
        self.reroll_statements = False

    def context_name(self, index):
        """The C name of a register the whole program shares."""
        return self.register_names.get(index, register_name(index))

    param_structs = {}     # entry -> {register: structure}: the parameters that are C pointers
    # (function, variable) of the ones symbols.txt gives a kind of a memory of a byte for each halfword
    # (memory.HALF_AREAS): the only pointers into one the C keeps
    half_pointers = set()
    param_offsets = {}     # entry -> {register: offset}: of those, the ones the V70 passes that far into the record
    result_structs = {}    # entry -> structure: the result that is a C pointer

    def pointer_struct(self, index):
        """The structure of the game's state a register the whole program shares points at, for the C to
        keep a pointer in it (struct object *current_object) where the original holds its address; None for
        a register the C keeps as a number (no state, a scratch register, one that points nowhere fixed)."""
        if memory.STATE is None or index in signatures.SCRATCH_CONTEXT:
            return None
        kind = pointers.CONTEXT_KINDS.get(index)
        if kind is None or kind[1] or kind[0] not in pointers.STRUCTS or kind[0] in pointers.ELEMENTS \
                or kind[0] in pointers.ROM_STRUCTS or kind[0] in pointers.BOARD_STRUCTS:
            return None
        return kind[0]

    def state_pointer(self, member):
        """True if 'member' names a link into the state the C keeps as a pointer: of memory.RAM_FIELDS, or of a
        record the loader makes native (pointers.LINK_STATE)."""
        return any(each == member for _owner, each in self.ram_fields) \
            or any(each == member for _kind, each in pointers.LINK_STATE)

    def state_link(self, family, member):
        """True if a ROM field's machinery keeps 'member' (of the objects' 'family', or of a record's for None) as a
        link into the state (memory.RAM_FIELDS): a record's member names no other structure's, ROM_FIELDS checks."""
        if family is None:
            return any(each == member for owner, each in self.ram_fields if not owner.startswith("object."))
        return (f"object.{family}", member) in self.ram_fields

    def pointer_ctype(self, struct):
        """The C type of a pointer the C keeps to a 'struct': const for the program ROM's records; to one of
        an array of plain values ("elements" lines), the values' type (pointers.element_ctype); to one of a
        table of links' (link_elements), the pointers the loader makes of them."""
        if struct == NEXT_RECORD or struct in pointers.ANY_KINDS:
            return "const void *"
        if struct in self.board_link_walks:
            return f"{self.pointer_ctype(self.board_link_walks[struct])}const *"    # (memory.BOARD_LINK_WALKS)
        if struct in self.link_elements:
            return f"{self.pointer_ctype(self.link_elements[struct])}const *"
        if struct in pointers.ELEMENTS:
            value = f"{pointers.element_ctype(struct, self.layouts.TYPES)} *"
            return f"const {value}" if struct in pointers.ROM_STRUCTS else value
        return f"const struct {struct} *" if struct in pointers.ROM_STRUCTS else f"struct {struct} *"

    def context_type(self, index):
        """The C type of a register the whole program shares."""
        struct = self.pointer_struct(index)
        return f"struct {struct} *" if struct is not None else "uint32_t "

    def after_call(self, target, written, current, cursor):
        """restores_current's (R20, R23) states after a call to 'target' (None: not known) that may write
        the registers 'written'."""
        if not written & {20, 23}:
            return current, cursor
        inner = self.restores_current(target) if target is not None else (None, None)
        if 23 in written:
            cursor = cursor if inner[1] == "kept" else frozenset(["other"])
        if 20 in written:
            if inner[0] == "cursor":
                current = frozenset(["cursor"]) if cursor == frozenset(["same"]) else frozenset(["other"])
            elif inner[0] == "mixed":
                current = current | {"cursor"}
            else:
                current = frozenset(["other"])
        return current, cursor

    def restores_current(self, entry):
        """How a function leaves R20 (the current object) and R23 (the object loop's cursor) to its caller,
        for the names of the fields the caller reads through them afterwards: (R20, R23). R23 is "kept"
        when some way out leaves it as it came in (delete_if_off_screen changes it only when it deletes
        the object, after which its callers give the object up); R20 is "cursor" when every such way out
        sets it from R23 (mov.w R23, R20, as spawn_objects ends), "mixed" when some leave it as it came
        in or restore it."""
        if not hasattr(self, "_restores"):
            self._restores = {}
        if entry in self._restores:
            return self._restores[entry]
        self._restores[entry] = (None, None)    # a call back into itself: nothing known
        function = self.functions.get(entry)
        if function is None:
            return (None, None)
        # forward over the blocks: what R20 may hold ("same" as it came in, "cursor" = R23, "other"), and
        # whether R23 may have changed; stack slots keep what was saved in them
        start = {function.entry: (frozenset(["same"]), frozenset(["same"]))}
        pending = [function.entry]
        exits = set()
        while pending:
            label = pending.pop()
            current, cursor = start[label]
            saved = {}
            block = function.blocks[label]
            for statement in block.statements:
                if isinstance(statement, ir.SetStack) and statement.value in (ir.Reg(20), ir.Reg(23)):
                    saved[statement.offset] = current if statement.value == ir.Reg(20) else cursor
                elif isinstance(statement, ir.SetReg) and statement.index in (20, 23):
                    value = statement.value
                    if isinstance(value, ir.Stack) and value.offset in saved:
                        state = saved[value.offset]
                    elif statement.index == 20 and value == ir.Reg(23):
                        state = frozenset(["cursor"]) if cursor == frozenset(["same"]) else frozenset(["other"])
                    else:
                        state = frozenset(["other"])
                    if statement.index == 20:
                        current = state
                    else:
                        cursor = state
                elif isinstance(statement, (ir.Call, ir.Effect)):
                    written = {variable[1] for variable in self.flow.statement_writes(statement) if variable[0] == "r"}
                    target = statement.target & 0xFFFFFF \
                        if isinstance(statement, ir.Call) and statement.target is not None else None
                    current, cursor = self.after_call(target, written, current, cursor)
            if isinstance(block.end, ir.Return):
                exits.add((current, cursor))
            elif isinstance(block.end, ir.TailCall):
                # the function it goes on in returns for it: as a call and a return
                summary = self.flow.summaries.get(block.end.target)
                written = {variable[1] for variable in summary.writes if variable[0] == "r"} \
                    if summary is not None else {20, 23}
                exits.add(self.after_call(block.end.target, written, current, cursor))
            elif isinstance(block.end, ir.InterruptReturn):
                exits.add((frozenset(["other"]), frozenset(["other"])))
            for successor in block.successors():
                old = start.get(successor, (frozenset(), frozenset()))
                new = (old[0] | current, old[1] | cursor)
                if new != old:
                    start[successor] = new
                    pending.append(successor)
        kept = [current for current, cursor in exits if "same" in cursor]
        if not kept:
            result = (None, None)
        else:
            found = set().union(*kept)
            if found == {"cursor"}:
                result = ("cursor", "kept")
            elif found - {"other"}:
                result = ("mixed", "kept")
            else:
                result = (None, "kept")
        self._restores[entry] = result
        return result

    def label_text(self, label):
        """The C label for a block: the name symbols.txt gives the code there ("code" lines), when nothing
        global has it, else L_ and its address."""
        if isinstance(label, int):
            name = self.code_labels.get(memory.own_copy(label & 0xFFFFFF))
            if name is not None and self.local_name(name) is not None:
                return name
        if isinstance(label, tuple) and len(label) == 2 and label[0] == "start" and label[1] in self.names:
            # the first instruction of a function with two ways in (the other one jumps back to it)
            name = f"{self.names[label[1]]}_start"
            if self.local_name(name) is not None:
                return name
        return label_name(label)

    def code_case(self, address):
        """A switch's case for the code at 'address': its function's NAME_ADDRESS (NAMED_CODE_CASES, which the
        header then defines), or the address"""
        # (a function's name, or a label's inside one: a jump into the code of a command's handler)
        name = (self.names.get(address) or getattr(self, "code_labels", {}).get(address)) if NAMED_CODE_CASES else None
        if name is None:
            return f"0x{address:06X}u"
        # (kept apart from code_addresses, which names constants: a constant names the code it is only where the
        # program holds that code as a value, whatever switches on it)
        self.case_addresses[address] = name + "_ADDRESS"
        return self.case_addresses[address]

    def case_number(self, address, number):
        """A switch's case for entry 'number' of a table of code addresses (WORD_CODE_TABLES), which sends to the code
        at 'address': that code's name in capitals, which the header then defines, or the number"""
        name = (self.names.get(address) or getattr(self, "code_labels", {}).get(address)) if NAMED_CODE_CASES else None
        if name is None or self.case_numbers.setdefault(name.upper(), number) != number:
            return f"0x{number:X}u"
        return name.upper()

    def address_text(self, value):
        """(C, precedence) for a constant that is an address with a name: a variable or table (its
        NAME_ADDRESS), a data label, a cell of the text layer, a board register, a place in one of the
        board's memories; or None."""
        address = value & 0xFFFFFF
        if address != value:
            return None
        if memory.work_ram(address):
            if address == memory.VARIABLES:
                return "GAME_VARIABLES", cprint.PRIMARY
            if address in memory.NAMED_BASES:
                return memory.NAMED_BASES[address], cprint.PRIMARY
            first, size, count = pointers.PLAYERS
            if first <= address < first + size * count and not (address - first) % size:
                return f"PLAYER_BLOCK({(address - first) // size + 1})", cprint.PRIMARY
            for struct, (start, number) in pointers.ARRAYS.items():
                size = pointers.STRUCTS[struct]
                if start <= address < start + size * number and not (address - start) % size:
                    return f"{struct.upper()}_ADDRESS({(address - start) // size})", cprint.PRIMARY
            anchor = self.memory.anchors.get(address)
            if anchor is not None:
                # the list's head, less the offset of the link it is reached through
                return f"{anchor[0]}_ADDRESS - 0x{anchor[1]:X}u", cprint.ADD
            item = self.memory.variables.get(address)
            if item is None and address == 0x200000:
                return "WORK_RAM", cprint.PRIMARY
            if item is None:
                found = self.memory.element(self.memory.variables, address)
                if found is not None:
                    # a place inside an array (symbols.txt: var NAME[COUNT]): its address plus how far in
                    return f"{found[0].name}_ADDRESS + 0x{address - found[0].address:X}u", cprint.ADD
            if item is not None and not item.unnamed:
                return f"{item.name}_ADDRESS", cprint.PRIMARY
            if memory.STATE is not None:
                for state_address, member, block_struct, count in memory.all_blocks():
                    size = pointers.STRUCTS.get(block_struct) if block_struct is not None else None
                    if not size or not state_address <= address < state_address + size * count:
                        continue
                    number, offset = divmod(address - state_address, size)
                    place = f"{memory.block_owner(state_address)}->{member}" + (f"[{number}]" if count > 1 else "")
                    if offset == 0:
                        return f"address_of(&{place})", cprint.PRIMARY
                    layouts = self.layouts
                    inside = layouts.member_at(block_struct, offset, None)
                    if inside is not None:
                        return f"address_of(&{place}.{inside})", cprint.PRIMARY
                    path = _nested_path(block_struct, offset, None, layouts)
                    if path is not None:
                        return f"address_of(&{place}.{path})", cprint.PRIMARY
            return None
        if memory.program_rom(address):
            if address < memory.ROM_NAMES_FROM and address not in self.referenced:
                return None    # (a number below it is no address, unless an instruction names it as one)
            canonical = memory.own_copy(address)
            if canonical != address and not memory.NAMED_COPIES:
                # another copy of the ROM: its own value, which may be no address at all (OutRunners' memory
                # test counts 0xFF000 bytes, the copy of vector_table's 0x03F000 in the code ROM's fourth mirror)
                return None
            if memory.CODE_LIST_ELEMENTS is not None and canonical in self.code_lists:
                raise SystemExit(f"CODE_LIST_ELEMENTS: the list of code {self.code_lists[canonical][0]} "
                                 f"used other than as a pointer")
            item = self.memory.tables.get(canonical)
            if item is not None:
                return f"{item.name}_ADDRESS", cprint.PRIMARY
            table = pointers.record_table_name(canonical)
            if table is not None:
                # a table of records, or a column of its first record
                return (f"{table[0]}_ADDRESS", cprint.PRIMARY) if not table[2] else \
                    (f"{table[0]}_ADDRESS + 0x{table[2]:X}u", cprint.ADD)
            label = self.data_labels.get(canonical)
            after = self.memory.table_after(canonical) if label is None else None
            if after is not None:
                # the base of a table the code indexes from past its start (memory.NAMES_BEFORE_TABLES)
                return f"{after[0].name}_ADDRESS - 0x{after[1]:X}u", cprint.ADD
            if label is None and memory.NAMES_BEFORE_TABLES and after is None                     and self.memory.inside(self.memory.tables, canonical) is None:
                # ... or of the data a label names (a table of records: pcm_drums_ADDRESS - 0x6u)
                for distance in range(1, memory.NAMES_BEFORE_TABLES + 1):
                    if canonical + distance in self.data_labels:
                        return f"{self.data_labels[canonical + distance]}_ADDRESS - 0x{distance:X}u", cprint.ADD
            return (f"{label}_ADDRESS", cprint.PRIMARY) if label is not None else None
        register = self.memory.register(address)
        if register is not None:
            return register, cprint.PRIMARY
        place = memory.array_place(address)
        if place is not None:
            return f"address_of(&{place})", cprint.PRIMARY    # (a value's of an array of the board's areas)
        if 0x31F000 <= address < 0x31FF00 and not address & 1:
            cell = (address - 0x31F000) // 2
            return f"TEXT_CELL({cell % 64}, {cell // 64})", cprint.PRIMARY
        for start, end, region in REGIONS:
            if start <= address < end:
                offset = address - start
                return (region, cprint.PRIMARY) if not offset else (f"{region} + 0x{offset:X}u", cprint.ADD)
        return None

    def label_before(self, value):
        """(data label, bytes into it) for an address up to 0xF bytes past the start of a piece of data
        symbols.txt labels (and before the next label), or None."""
        if not hasattr(self, "_labels"):
            self._labels = sorted(self.data_labels)
        position = bisect.bisect_right(self._labels, value) - 1
        if position < 0:
            return None
        start = self._labels[position]
        return (self.data_labels[start], value - start) if 0 < value - start <= 0xF else None

    def resolve(self, target, entry=None):
        """The function a call to 'target' runs, and the way into it: a function that is only a jump to
        another one (an entry of a table of "br" instructions) hands the call on."""
        seen = set()
        while entry is None and target in self.trampolines and target not in seen:
            seen.add(target)
            target, entry = self.trampolines[target]
        return target, entry

    def returned(self, entry):
        """The one value a function hands back, as its return value, or with RETURN_FLAG the one flag among
        several; None if it has none, or several and none of those."""
        results = self.signatures[entry].results
        if len(results) == 1:
            return next(iter(results))
        flags = [value for value in results if value[0] == "f"] if RETURN_FLAG else []
        return flags[0] if len(flags) == 1 else None

    def float_results(self, entry):
        """The values a function hands back in a floating-point register (floats.py): doubles in C."""
        floating = getattr(cpu.current, "float_registers", ())
        if not floating or entry not in self.signatures:
            return []
        returned = self.returned(entry)
        values = self.by_pointer(entry) + ([returned] if returned is not None else [])
        return [value for value in values if value[0] == "r" and value[1] in floating]

    def value_type(self, value, bits):
        """The C type of a parameter or result 'bits' wide: a double for a floating-point register's."""
        if value[0] == "r" and value[1] in getattr(cpu.current, "float_registers", ()):
            return "double"
        return cprint.UNSIGNED[bits]

    def result_name(self, entry, value):
        """C name of a result of a function, for its pointer parameter p_NAME: the one its handback line gives
        it (a register taken as one value and handed back as another), else param_name's."""
        if value[0] == "r":
            found = self.handbacks.get(entry, {}).get(value[1])
            if found is not None and self.local_name(found[0]) is not None:
                return found[0]
        return self.param_name(entry, value)

    def handback_struct(self, entry, register):
        """The structure the result a handback line types points at (its pointer parameter is STRUCT **p_NAME),
        or None (none too for a line named as its param line: the number pointer outside, shadow_struct)."""
        found = self.handbacks.get(entry, {}).get(register)
        return found[1] if found is not None and not found[2] else None

    def shadow_struct(self, entry, register):
        """The structure a handback line named as its param line gives the register's one variable inside the
        function (converted from the number that comes in through its pointer, and back where it goes out), or
        None."""
        found = self.handbacks.get(entry, {}).get(register)
        return found[1] if found is not None and found[2] else None

    def param_name(self, entry, value):
        """C name of a parameter or result of a function: the one symbols.txt gives the register, when no
        global takes it, else the register's."""
        if value[0] == "r":
            name = self.param_names.get((entry, value[1]))
            if name is None:
                # (no param line: what a local line calls the register where the function starts, or what a
                # result line calls what it hands back there)
                name = self.local_names.get((entry, "entry", f"r{value[1]}"),
                                            self.result_names.get((entry, value[1])))
            if name is not None and self.local_name(name) is not None:
                return name
        elif (entry, value[1]) in self.flag_names:
            return self.flag_names[(entry, value[1])]
        return value_name(value)

    def flag_answers(self):
        """{function's name: {the C name of a flag: what the answer it hands back in it says}}, for copies.py"""
        found = {}
        for (entry, flag), name in self.flag_names.items():
            found.setdefault(self.names.get(entry), {})[flag_name(flag)] = name
        return found

    def local_sites_free(self):
        """local_sites without the names something global has."""
        if not hasattr(self, "_local_sites_free"):
            self._local_sites_free = {key: name for key, name in self.local_sites.items()
                                      if self.local_name(name) is not None}
        return self._local_sites_free

    def local_name(self, name):
        """'name' for a local variable, unless something global has it already (a macro would take its
        place): then None."""
        if not hasattr(self, "_globals"):
            found = set(self.names.values()) | set(self.register_names.values()) | set(cprint.UNSIGNED.values())
            found |= set(cprint.SIGNED.values()) | GLOBAL_WORDS
            # (and the CPU's own register names, which the parameters and the variables still named after a register
            # take: a field named y would give a local the name a parameter in Y has, the Konami CPU's x, y, d)
            if REGISTER_NAMES_KEPT:
                found |= set(getattr(cpu.current, "variable_names", {}).values())
            for items in (self.memory.variables, self.memory.tables, self.memory.hardware, self.memory.overlays,
                          getattr(self.memory, "board", {})):
                for item in items.values():
                    found |= {item.name, item.name + "_ADDRESS"}
            for items in list(self.memory.scoped.values()) + list(self.memory.scoped_overlays.values()):
                for item in items.values():
                    found |= {item.name, item.name + "_ADDRESS"}
            self._globals = found
        return None if name in self._globals or not name.isidentifier() else name

    def global_family_of(self, entry):
        """The family whose own names for the work RAM ("scoped global") 'entry' uses, or None."""
        name = self.names[entry]
        found = None
        for family in self.memory.scoped:
            if (name == family or name.startswith(family + "_")) and (found is None or len(family) > len(found)):
                found = family
        return found

    def family_of(self, entry, struct):
        """The family of functions 'entry' belongs to for the scoped fields of 'struct': the longest one
        whose name starts its name (fire_front_chase is fire_front), or None."""
        name = self.names[entry]
        found = None
        for family in self.layouts.families(struct):
            if (name == family or name.startswith(family + "_")) and (found is None or len(family) > len(found)):
                found = family
        return found

    def written_mask(self, entry, register):
        """The bits of a register a function may write."""
        mask = 0
        for variable in self.writes.get(entry, set()):
            if variable[0] == "r" and variable[1] == register:
                mask |= dict(dataflow.PARTS)[variable[2]]
        return mask

    def always_written(self, entry, value):
        written = self.always.get(entry, set())
        if value[0] == "f":
            return value in written
        return all(("r", value[1], part) in written for part in range(3))

    def by_value(self, entry):
        """What a function takes by value: its parameters, and the value it returns when it may return
        it unchanged (a register it does not always write)."""
        signature = self.signatures[entry]
        params = set(signature.params - signature.results)
        # (a register taken as one value and handed back as another: the entry value by value, handback lines; not
        # one named as its param line, one variable in and out through its pointer)
        params |= {("r", register) for register, found in self.handbacks.get(entry, {}).items() if not found[2]
                   and ("r", register) in signature.params}    # (not a result only: memory.RESULT_HANDBACKS)
        returned = self.returned(entry)
        if returned is not None and (returned in signature.params or not self.always_written(entry, returned)):
            params.add(returned)
        return packed_places.order(entry, ordered(params))    # (memory.PACKED_PLACE_PARAMS' halves side by side)

    def by_pointer(self, entry):
        """The results a function hands back through pointers: all but the one it returns."""
        return ordered(self.signatures[entry].results - {self.returned(entry)})

    def check_wide_parameters(self):
        """Stops the decompile at an entry of memory.CALLER_WIDE_PARAMETERS that is no parameter by value (a number) the
        function reads."""
        entries = {name: entry for entry, name in self.names.items()}
        for function, registers in sorted(memory.CALLER_WIDE_PARAMETERS.items()):
            entry = entries.get(function)
            for register in registers:
                if entry is None or ("r", register) not in self.by_value(entry) \
                        or self.param_structs.get(entry, {}).get(register) is not None \
                        or register not in self.param_reads.get(entry, {}):
                    raise SystemExit(f"CALLER_WIDE_PARAMETERS: {function} takes no value in R{register}")

    def wide_parameters_taken(self):
        """Stops the decompile at an entry of memory.CALLER_WIDE_PARAMETERS no call passes a value wider than the
        function reads of it."""
        entries = {name: entry for entry, name in self.names.items()}
        for function, registers in sorted(memory.CALLER_WIDE_PARAMETERS.items()):
            for register in registers:
                if (entries[function], register) not in self.wide_params_used:
                    raise SystemExit(f"CALLER_WIDE_PARAMETERS: {function}: no call passes R{register} a value wider "
                                     "than the function reads of it")

    def check_any_parameters(self):
        """Stops the decompile at a pair of memory.ANY_PARAMETERS that is no parameter by value that points at bytes."""
        entries = {name: entry for entry, name in self.names.items()}
        for function, register in sorted(memory.ANY_PARAMETERS):
            entry = entries.get(function)
            struct = self.param_structs.get(entry, {}).get(register)
            if entry is None or ("r", register) not in self.by_value(entry) or struct not in pointers.ROM_STRUCTS \
                    or pointers.ELEMENTS.get(struct) != "u8":
                raise SystemExit(f"ANY_PARAMETERS: {function} takes no pointer to bytes in R{register}")

    def in_order(self, entries):
        """The functions 'entries', in this order, are written on threads at the same time (the first of each
        FunctionWriter is made, and its param_widths is there, before the rest of it is written): a call
        is written with the widths of the parameters of the callee as they are when the functions are
        written one after the other, those of the ones written before it (widths_before)."""
        self.order = {entry: number for number, entry in enumerate(entries)}
        self.ready = {entry: threading.Event() for entry in self.order}

    def published(self, entry):
        """'entry's param_widths is there (or its function will not be written): those that wait for it go on."""
        if entry in self.ready:
            self.ready[entry].set()

    def widths_before(self, target, caller):
        """param_widths of 'target' as the writer of 'caller' finds them: those of the functions written
        before it, its own, and none of the ones written after (they were not there yet). With the functions
        written on threads (in_order) it waits for the one written before it to have them."""
        if self.order is not None and target != caller:
            if target not in self.order or self.order[target] > self.order[caller]:
                return {}
            self.ready[target].wait()
        return self.param_widths.get(target, {})

    def prototype(self, entry):
        params = []
        if self.second_entries.get(entry):
            params.append("uint32_t entry_point")
        if entry in self.needs_return_address:
            params.append("uint32_t return_address")
        if memory.DRAW_HANDED:
            params += draw_handed.parameters(self, entry)    # (the image a maker hands back: DRAW_HANDED)
        widths = self.param_widths.get(entry, {})
        for value in self.by_value(entry):
            width = widths.get(value[1], register_bits(value[1])) if value[0] == "r" else 32
            struct = self.param_structs.get(entry, {}).get(value[1]) if value[0] == "r" else None
            if (self.names[entry], value[1]) in memory.ANY_PARAMETERS:
                params.append(f"const void *{memory.ANY_PARAMETERS[(self.names[entry], value[1])]}")
                continue
            if struct is not None and memory.SPLIT_RECORD_PARAMS.get(self.names[entry]) == value[1]:
                params += split_params.parameters(self, entry, value[1])    # (its members: SPLIT_RECORD_PARAMS)
                continue
            if struct is not None:
                params.append(f"{self.pointer_ctype(struct)}{self.param_name(entry, value)}")    # (a pointer the C keeps)
                continue
            params.append(f"{self.value_type(value, width)} {self.param_name(entry, value)}")
        for value in self.by_pointer(entry):
            struct = self.handback_struct(entry, value[1]) if value[0] == "r" else None
            if struct is not None:
                # (a result a handback line types: a pointer to the pointer the C keeps)
                params.append(f"{self.pointer_ctype(struct)}*p_{self.result_name(entry, value)}")
                continue
            width = register_bits(value[1]) if value[0] == "r" else 32
            params.append(f"{self.value_type(value, width)} *p_{self.result_name(entry, value)}")
        returned = self.returned(entry)
        kind = "void" if returned is None \
            else "bool" if RETURN_BOOL and returned[0] == "f" \
            else self.value_type(returned, self.result_bits.get(entry, register_bits(returned[1])) if returned[0] == "r" else 32)
        if self.result_structs.get(entry) is not None:
            kind = self.pointer_ctype(self.result_structs[entry])
            return f"{kind}{self.names[entry]}({', '.join(params) if params else 'void'})"
        return f"{kind} {self.names[entry]}({', '.join(params) if params else 'void'})"

    def definition(self, entry):
        """The prototype a function's definition opens with: one something else puts its own in place of
        is MACRO(name) (replaced: BOARD_ORIGINAL, game/support.h)."""
        prototype = self.prototype(entry)
        name = self.names[entry]
        if name not in self.replaced:
            return prototype
        return prototype.replace(f" {name}(", f" {self.replaced[name]}({name})(", 1)

    def wrapper(self, entry):
        """A function of no parameters that calls 'entry' with zeros, for call_code()."""
        if entry in self.needs_return_address:
            raise EmitError(f"{self.names[entry]}: called through a slot, but reads its return address")
        by_value, by_pointer = self.by_value(entry), self.by_pointer(entry)
        if not by_value and not by_pointer and self.returned(entry) is None and not self.second_entries.get(entry):
            return None
        lines = comment_lines(f"How {'call_function' if memory.ASSET_LINKS else 'call_code'}() runs {self.names[entry]} from a slot "
                              f"that holds its {'number' if memory.ASSET_LINKS else 'address'}: with 0 "
                              "for what it takes, and what it hands back dropped.")
        if memory.CODE_FIELDS:
            # (the number the state holds names it: game.h declares it, table.c's game_functions[] holds it)
            lines += [f"void call_{self.names[entry]}(void)", "{"]
        else:
            lines += [f"static void call_{entry:06X}(void)", "{"]
        # what it hands back goes into variables named as the function names its result pointers
        numbers = [value for value in by_pointer if value[0] != "r" or self.handback_struct(entry, value[1]) is None]
        if numbers:
            lines.append("\tuint32_t " + ", ".join(f"{self.result_name(entry, value)} = 0" for value in numbers) + ";")
        for value in by_pointer:
            if value not in numbers:    # (a result a handback line types: a pointer of its own)
                struct = self.handback_struct(entry, value[1])
                lines.append(f"\t{self.pointer_ctype(struct)}{self.result_name(entry, value)} = NULL;")
        values = ["0"] * len(by_value) + [f"&{self.result_name(entry, value)}" for value in by_pointer]
        if self.second_entries.get(entry):
            values.insert(0, "0u")
        lines.append(f"\t{self.names[entry]}({', '.join(values)});")
        lines.append("}")
        return "\n".join(lines) + "\n"
