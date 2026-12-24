# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        emit.py
Description: writes the 68000 program's functions as C, through the decompiler's writer
Version:     0.3.3
Created:     29-10-2026
Modified:    23-12-2026
Author:      Sebastian Toyos

The decompiler's FunctionWriter does the work (decompiler/emit.py); this gives it the 68000's memory, its effects
and its helpers. use_memory_map() makes the board's map the one decompiler/memory.py and decompiler/pointers.py
work on, from the profile: the work RAM (WORK_RAM_AREA) holds the variables, read and written as lvalues
(RAM8/16/32 of the game's support header, over the work RAM as the board keeps it); the program ROM
(PROGRAM_AREA) the tables, which the game loads by name from its assets; the board's devices (HARDWARE) are
reached through the bus by name (mem_read8/16/32, mem_write8/16/32). A computed address no name explains goes
over the bus too.

The 68000 is big endian and its C runs on little-endian machines: the board keeps its work RAM with the bytes
the other way round (the byte at the work RAM's last address first), so that a value of any width at any
address is a plain C lvalue of the host's (support header: RAM16(address)), and a part of a variable is the
host's part of it: cprint.part() says the place from the host's end for a big-endian CPU. An array in work RAM
then runs the other way in the host's memory: its elements are written NAME(index) (memory.RAM_ELEMENT), a macro
of the element's place. A table the C reads by name is a copy the game makes in the host's byte order, element by
element (its registry gives the width); a read of it at another width reads the data as the program has it
(TABLE16(name, offset)).

The game's structures (symbols.txt's struct and field lines: the objects in work RAM, the records of the program's
data its pointers lead to) run the other way round in the host's memory too, so ram.h declares their fields from
their ends (decompiler/pointers.py, REVERSED): OBJECT(address) is ram(address, sizeof(struct object)), a record
of the program's data data_record(address, sizeof(...)), the host's place of the record's bytes the other way
round (game/support.h). A record past the one a pointer is in is reached by moving the pointer.

Effects: frame_wait() where the main loop finds nothing to do, frame_wait_at(NAME) at each of the profile's
OTHER_FRAME_WAITS, take_interrupts() after them and after a write of the status register (write_sr),
return_from_exception() before RTE. With the profile's TRAP_STATUS (m68000/function.py) a TRAP's handler reads the
status register it found with read_status(), keeps it in caller_status and writes it back, and the status register's
parts are written by name: STATUS_SUPERVISOR, STATUS_MASK(level).
"""
import re

from decompiler import cprint
from decompiler import emit
from decompiler import memory
from decompiler import pointers
from v60 import ir

import game_profile

WORK_RAM_AREA = getattr(game_profile, "WORK_RAM_AREA", (0x060000, 0x064000))
PROGRAM_AREA = getattr(game_profile, "PROGRAM_AREA", (0x000000, 0x060000))
# the waits for a frame other than the main loop's, {address: name} (m68000/function.py)
OTHER_FRAME_WAITS = dict(getattr(game_profile, "OTHER_FRAME_WAITS", {}))
# the status register's parts by name (game/support.h), and what a TRAP's handler found there (m68000/function.py)
TRAP_STATUS = getattr(game_profile, "TRAP_STATUS", False)
STATUS_SUPERVISOR, STATUS_MASK = 0x2000, 0x0700
SHIFT_KINDS = ("asl", "asr", "lsl", "lsr", "rol", "ror", "roxl", "roxr")
# what the driver (m68000/decompile.py) gives the memory names: the bytes of the code, where the pieces of the
# program's data start (the assets' layout), and how far before a piece a base the code indexes from may be
CODE_BYTES = set()
PIECE_STARTS = []
BEFORE_TABLES = 0x20
# a table read with a signed index from a few bytes into a table or piece of data with a name ("(1,A1,D0.w)") reads as
# that many bytes into it by its name, TABLE8(fire_blocks, 0x1u + index) (the profile's NAMED_TABLE_OFFSETS; off, it
# stays a read through the bus)
LOADED_INSIDE = getattr(game_profile, "NAMED_TABLE_OFFSETS", False)
# ... and how many bytes into the piece that base may be: 0x40, or the profile's NAMED_TABLE_DISTANCE (0x100 and more: a base
# a signed type indexes from the middle of its table, 0x15128 + type in the 256 bytes from 0x150A8; a script list 0x200 into
# its piece), TABLE8(object_type_slot_counts, 0x80u + type). The piece is the same either way: no other starts between
INSIDE_DISTANCE = getattr(game_profile, "NAMED_TABLE_DISTANCE", 0x40)


def ram_element(name, index, bits):
    """An element of an array in work RAM: NAME(index), the macro of its place"""
    return f"{name}({index})"


def use_memory_map(names):
    """Makes the 68000's memory the one decompiler/memory.py and decompiler/pointers.py work on: 'names'
    (disassemble.Names) gives the structures"""
    memory.WORK_RAM = WORK_RAM_AREA
    memory.ROM_AREAS = (PROGRAM_AREA,)
    memory.ADDRESS_MASK = 0xFFFFFF
    # (the profile's WORK_RAM_SPELLING, 0 by default: the bits above the bus in the program's addresses of its work RAM)
    memory.WORK_RAM_SPELLING = getattr(game_profile, "WORK_RAM_SPELLING", 0)
    memory.ADDRESS_DIGITS = 6
    memory.RAM_MACRO, memory.ROM_MACRO = "RAM", "DATA"
    memory.RAM_FUNCTION, memory.ROM_FUNCTION = "ram", "data_at"
    memory.LOADED_TABLES = True
    memory.COUNTED_FROM_ONE = False
    memory.NAMES_BEFORE_TABLES = 0
    memory.PAGED = False
    memory.PLAYER_FIELDS = None
    memory.CANONICAL = lambda address: address
    memory.NAMED_COPIES = True
    memory.ROM_NAMES_FROM = getattr(game_profile, "CODE_START", 0x1000)
    memory.VARIABLES = None
    memory.HARDWARE = list(getattr(game_profile, "HARDWARE", []))
    # the board's memories the code uses as plain memory (the profile's PLAIN_HARDWARE, none by default): what is there
    # is variables and structures of the board, lvalues through board() that the board keeps the other way round, as
    # the work RAM (BOARD8(address), OBJECT(address) is board(address, sizeof(struct object)))
    memory.PLAIN_HARDWARE = tuple(getattr(game_profile, "PLAIN_HARDWARE", ()))
    memory.BUS_ONLY = []
    memory.BYTE_INDEXES = True
    memory.BOUNDED_INDEXES = True
    # work RAM addresses with a name of their own (the profile's NAMED_BASES, none by default): the structures at a
    # fixed address the code reaches by name (LAYER(WORKING_LAYER)->x rather than LAYER(LAYER_ADDRESS(0))->x)
    memory.NAMED_BASES = dict(getattr(game_profile, "NAMED_BASES", {}))
    memory.RAM_ELEMENT = ram_element
    memory.NOTES = dict(getattr(game_profile, "NOTES", memory.NOTES))
    emit.REGIONS = list(getattr(game_profile, "REGIONS", []))
    # the address register the game's handlers find their object in (the profile's OBJECT_REGISTER, TMNT's A0):
    # a function of a family reads that object's fields by the family's names (symbols.txt scoped lines)
    own = getattr(game_profile, "OBJECT_REGISTER", None)
    emit.OWN_OBJECT_REGISTERS = (8 + int(own[1]),) if own and own[0] in "Aa" else ()
    emit.BOARD_MEMORIES = {WORK_RAM_AREA[0]} | {start for start, _, _ in emit.REGIONS}
    # (the profile's NUMBERS_BY_FIELD, off by default: a constant stored into a field symbols.txt types as a number,
    # or compared with one, is a number, never an address of the program's: decompiler/emit.py)
    emit.NUMBERS_BY_FIELD = getattr(game_profile, "NUMBERS_BY_FIELD", False)
    # (the profile's PARAMS_BY_USE, off by default: a parameter or result symbols.txt does not name takes the name of
    # the structure read through it, or the one the functions it only passes it on to agree on: decompiler/emit.py)
    emit.PARAMS_BY_USE = getattr(game_profile, "PARAMS_BY_USE", False)
    # (the profile's NAMES_BY_STORES, off by default: a variable stored into one field only takes its name)
    emit.NAMES_BY_STORES = getattr(game_profile, "NAMES_BY_STORES", False)
    # (the profile's PARAMS_FROM_CALLERS, off by default: a parameter takes the name every caller's variable has)
    emit.PARAMS_FROM_CALLERS = getattr(game_profile, "PARAMS_FROM_CALLERS", False)
    # (the profile's NAMES_BY_COMPARISONS, off by default: a variable compared with one field only takes its name)
    emit.NAMES_BY_COMPARISONS = getattr(game_profile, "NAMES_BY_COMPARISONS", False)
    # (the profile's UNREACHABLE_ENDS, off by default: a function that hands back a value and ends in a block every way
    # out of which returns says its end is never reached)
    emit.UNREACHABLE_ENDS = getattr(game_profile, "UNREACHABLE_ENDS", False)
    # (the profile's NAMED_CODE_CASES, off by default: a switch on the handler a table holds names each case after its
    # function)
    emit.NAMED_CODE_CASES = getattr(game_profile, "NAMED_CODE_CASES", False)
    # (the profile's NAMED_TABLE_INTERIORS, off by default: an address inside a table the code keeps is a number)
    emit.NAMED_TABLE_INTERIORS = bool(getattr(game_profile, "NAMED_TABLE_INTERIORS", False))
    # (the flags the C keeps as variables, four settings of the profile, all off by default: decompiler/emit.py)
    #   FLAG_FORWARD      a flag a function only passes on to calls goes straight through, no variable
    #   FLAG_CONSTANTS    a flag a function returns that is a constant on every way out is that constant
    #   FLAG_DUMMIES      a flag nothing reads is "ignored", as the registers', and a call's flag result nothing reads
    #                     after it is not written to a variable
    #   FLAG_CALL_NAMES   a flag variable all of whose values are one callee's flag, by its name (symbols.txt flag lines)
    emit.FLAG_FORWARD = bool(getattr(game_profile, "FLAG_FORWARD", False))
    emit.FLAG_CONSTANTS = bool(getattr(game_profile, "FLAG_CONSTANTS", False))
    emit.FLAG_DUMMIES = bool(getattr(game_profile, "FLAG_DUMMIES", False))
    emit.FLAG_CALL_NAMES = bool(getattr(game_profile, "FLAG_CALL_NAMES", False))
    emit.DEAD_FLAG_RESULTS = emit.FLAG_DUMMIES
    # (the profile's COPY_BACK_DIRECT, off by default: a result handed back through a pointer is worked on through the
    # pointer where that is safe, with no copy to write back at every way out: decompiler/emit.py)
    emit.COPY_BACK_DIRECT = bool(getattr(game_profile, "COPY_BACK_DIRECT", False))
    # (and BIT_FIELDS: a value put together from parts of others says which bits go where)
    cprint.BIT_FIELDS = getattr(game_profile, "BIT_FIELDS", False)
    # (and UNSET_NOT_COPIED: nothing is written before a call through the pointer of a result only the call sets)
    emit.UNSET_NOT_COPIED = getattr(game_profile, "UNSET_NOT_COPIED", False)
    # (and PARAM_NAMES_STAY: a param line's name is the local's where the register is no parameter any more)
    emit.PARAM_NAMES_STAY = getattr(game_profile, "PARAM_NAMES_STAY", False)
    # (and MASK_FILLS: a part set to all ones with the rest kept reads x | M)
    cprint.MASK_FILLS = getattr(game_profile, "MASK_FILLS", False)
    # (the profile's CAST_BOUNDS and CAST_IMPLICIT, off by default: the casts that cut nothing, and the ones C makes by
    # itself, are not written; cprint.py)
    cprint.CAST_BOUNDS = getattr(game_profile, "CAST_BOUNDS", False)
    cprint.CAST_IMPLICIT = getattr(game_profile, "CAST_IMPLICIT", False)
    cprint.SHIFTED_OUT = getattr(game_profile, "SHIFTED_OUT", False)
    # (and MASKED_OUT: what a mask leaves nothing of)
    cprint.MASKED_OUT = getattr(game_profile, "MASKED_OUT", False)
    # (and SIGNED_ELEMENTS: what a signed array's element and a named number compared as a signed one are)
    memory.SIGNED_ELEMENTS = cprint.SIGNED_NUMBERS = getattr(game_profile, "SIGNED_ELEMENTS", False)
    # (and SIGNED_OFFSETS: a place plus a sign-extended word keeps its type, (d8,An,Dn.w) into the tile RAM)
    pointers.SIGNED_OFFSETS = getattr(game_profile, "SIGNED_OFFSETS", False)
    memory.SIGNED_INDEXES = pointers.SIGNED_OFFSETS    # (and an array of the work RAM by a signed word, by its element)    emit.INDEXES_NOT_POINTERS = pointers.SIGNED_OFFSETS    # (and the number such a record is reached by is no pointer)
    # (the profile's INSTANCE_FAMILIES_BY_FUNCTION, none by default: the family a structure at a fixed address is in
    # the functions whose names start so)
    emit.INSTANCE_FAMILIES_BY_FUNCTION = dict(getattr(game_profile, "INSTANCE_FAMILIES_BY_FUNCTION", {}))
    pointers.STRUCTS = dict(names.structs)
    pointers.PLAYERS = (0, 0, 0)
    pointers.VARIABLES = None
    pointers.CONTEXT_KINDS = {}
    pointers.OBJECT_REGISTERS = ()
    pointers.HANDLER_FIELD = None
    pointers.WORK_RAM = WORK_RAM_AREA
    # where the board's devices answer (the profile's DEVICE_AREAS, none by default): a pointer the code works out
    # from an address there (the tile RAM's place a text is drawn at) reaches the device, through the bus by name
    # (io_write8(p, value)), not memory of the program's
    pointers.DEVICE_AREAS = tuple(getattr(game_profile, "DEVICE_AREAS", ()))
    pointers.ADDRESS_MASK = 0xFFFFFF
    pointers.POINTER_BITS = 32
    # (a data register that holds an address takes a link of 16 bits into its low word: move.w (A1)+, D6)
    pointers.PAGE_LINKS = True
    pointers.ROM_DATA = (memory.ROM_NAMES_FROM, PROGRAM_AREA[1])
    # the game's structures that lie one after another at a fixed address (the profile's STRUCT_ARRAYS: name ->
    # (first, count)), and the ones whose fields the code also reaches by their own address (INSTANCES)
    pointers.ARRAYS = dict(getattr(game_profile, "STRUCT_ARRAYS", {}))
    pointers.INSTANCES = {first + number * names.structs[struct]: (struct, names.structs[struct])
                          for struct, (first, count) in pointers.ARRAYS.items() for number in range(count)}
    # (the profile's INSTANCE_FAMILIES, none by default: the family a structure at a fixed address always is)
    pointers.INSTANCE_FAMILIES = dict(getattr(game_profile, "INSTANCE_FAMILIES", {}))
    pointers.VARIABLE_BLOCKS = {}
    pointers.BASE_KINDS = {}
    pointers.PAGE_LINK_KINDS = {}
    pointers.NESTED = {}
    pointers.BELOW = {}
    # (the profile's OWN_OBJECT_POINTERS, off by default: the object register is the family's object in the pointer
    # analysis too, so a family's pointer fields type what is read through them, OBJECT(object)->enemy.definition)
    pointers.OWN_REGISTERS = emit.OWN_OBJECT_REGISTERS if getattr(game_profile, "OWN_OBJECT_POINTERS", False) else ()
    pointers.STRUCT_FUNCTION = "ram"
    pointers.ROM_STRUCTS = set(names.rom_structs)
    # (records of the program's data and the work RAM's structures alike: past one, the next)
    pointers.RUNS = set(names.structs)
    pointers.ELEMENTS = dict(names.arrays)
    # (the profile's SHORT_LINKS, off by default: a word that holds a structure's address, sign-extended, is a pointer to
    # it; and the arrays of such words are LISTS a pointer walks, each by the elements line of its type and structure)
    pointers.SHORT_LINKS = getattr(game_profile, "SHORT_LINKS", False)
    # (the profile's FITTING_POINTERS, off by default: a pointer to any structure known to fit 16 bits is that pointer)
    pointers.FITTING_POINTERS = getattr(game_profile, "FITTING_POINTERS", False)
    pointers.LISTS = {}
    if pointers.SHORT_LINKS:
        kinds = {(names.arrays[struct], names.targets.get((struct, 0), (None,))[0]): struct for struct in names.arrays}
        for address, count in names.counts.items():
            target = names.targets.get(("global", address))
            place = names.variables.get(address) or names.hardware.get(address)
            if target is not None and place is not None:
                kind = place[1]
                elements = kinds.get((kind, target[0]))
                if elements is not None:
                    pointers.LISTS[address] = address + count * (int(kind[1:]) // 8), elements
    # (the runs symbols.txt names itself, NAME[]: a variable's or a board's place's for its COUNT, and a field's)
    pointers.RUN_FIELDS = {}
    for (start, offset), elements in names.runs.items():
        if start == "global":
            width = int(names.arrays[elements][1:]) // 8
            pointers.LISTS[offset] = offset + names.counts.get(offset, 1) * width, elements
        else:
            pointers.RUN_FIELDS[start, offset] = elements
    pointers.RECORD_TABLES = dict(names.record_tables)
    pointers.RECORD_COUNTS = {address: names.counts[address] for address in names.record_tables
                              if address in getattr(names, "counts", {})}
    pointers.FIELD_ARRAYS = {key: (int(names.fields[key][1][1:]), count) for key, count in names.field_arrays.items()}
    pointers.SCOPED_ARRAYS = {(struct, family, offset): (int(names.scoped[(struct, family)][offset][1][1:]), count)
                              for (struct, family, offset), count in names.scoped_arrays.items()}
    pointers.BOARD_STRUCTS = set(names.board_structs)
    pointers.ROM_FUNCTION = "data_record"
    pointers.CONSTANTS = True
    pointers.PAGED = False
    # the work RAM and the program's data run the other way round in the host's memory: so do the structures
    pointers.REVERSED = True
    # (the profile's RECORD_TABLES, off by default: tables of records the loader turns a whole record at a time,
    # name[i].field: m68000/decompile.py's registry gives each one the record's size)
    pointers.RECORDS_LOADED_WHOLE = getattr(game_profile, "RECORD_TABLES", False)
    # (the profile's ELEMENT_READS, off by default: the values a pointer walks, symbols.txt elements lines, read one at a
    # time at their address, NAME(p), as the structures' copies run)
    pointers.ELEMENT_READS = getattr(game_profile, "ELEMENT_READS", False)
    if pointers.ELEMENT_READS:
        # (what a value of one is called where a local holds it: the elements' name, text, not "element")
        for struct, kind in names.arrays.items():
            if names.fields.get((struct, 0), ("",))[0] == "element":
                names.fields[(struct, 0)] = (struct, kind)
    # (the profile's NESTED_FAMILIES: enemy_walk's view takes the fields enemy names, decompiler/pointers.py)
    pointers.NESTED_FAMILIES = getattr(game_profile, "NESTED_FAMILIES", False)


# the addresses below the code whose data the program reads by its address ("move.w $0.l, ..."), off by default: any other
# number down there is a displacement
READ_BELOW_CODE = set(getattr(game_profile, "READ_BELOW_CODE", ()))


class Memory(memory.Memory):
    """The decompiler's memory names, with the tables the game loads in the host's byte order: a table read at
    another width than its elements' is read as the program has it (TABLE16(name, offset)). A variable the C
    reads by index only through a pointer to it (pointers.py's "global" fields) turns out an array while the C
    is written: 'late' keeps their names, whose plain uses become NAME(0) (indexed_uses)"""

    def __init__(self, names, accesses, data_names=None, own=None):
        self.late = set()
        self.shifted = {}    # {base in the code: (the table's start, how far before it the base is)}
        self.data_names = dict(data_names or {})
        super().__init__(names, accesses, data_names, own)

    def add_unnamed(self, items, widths, name_of):
        if items is self.tables:
            # (a number below the code, added to a pointer, is a displacement: "(A3,D6.w)" with D6 = 0x40)
            # (but the ones of the profile's READ_BELOW_CODE: data down there the program does read)
            for address in [address for address in widths
                            if address < memory.ROM_NAMES_FROM and address not in READ_BELOW_CODE]:
                del widths[address]
            # a base the code indexes from past its start ("lea table, A6" then "(-$10,A6,D2.w)" with D2 at least
            # 0x10): it falls in the code, and the table is the piece of data that starts after it
            for address in list(widths):
                if address not in CODE_BYTES or address in items:
                    continue
                following = next((start for start in PIECE_STARTS if address < start <= address + BEFORE_TABLES), None)
                if following is None:
                    continue
                counts = widths.pop(address)
                self.shifted[address] = (following, following - address)
                if following not in items and following not in widths:
                    widths[following] = counts
        super().add_unnamed(items, widths, name_of)

    def access(self, address, bits, index_text, indexed=False):
        parts = memory.based(address) if memory.constant_address(address) is None else None
        if parts is not None and memory.program_rom(parts[0]) and parts[0] < memory.ROM_NAMES_FROM:
            return None    # (a displacement from a pointer, not a table: the data where the pointer points)
        if parts is not None and memory.program_rom(parts[0]) and isinstance(parts[1], ir.Op)                 and parts[1].name == "sext" and parts[1].args[0].bits <= 16 and parts[0] not in self.shifted:
            # a table read with a signed word the code adds to its address ("(A0,D0.w)"), which may be any offset:
            # the data at that many bytes into it, by its name
            name = self.tables[parts[0]].name if parts[0] in self.tables else self.data_names.get(parts[0])
            if name is not None:
                return f"TABLE{bits}({name}, {index_text(parts[1])})", False, False
            # (a few bytes into a table or a piece of data with a name: the code adds a field's offset to its address,
            # "(1,A1,D0.w)", the bytes into it by its name)
            inner = self.named_before(parts[0])
            if inner is not None and LOADED_INSIDE:
                return f"TABLE{bits}({inner[0]}, 0x{inner[1]:X}u + {index_text(parts[1])})", False, False
        if parts is not None and parts[0] in self.shifted:
            start, distance = self.shifted[parts[0]]
            item = self.tables.get(start)
            index = memory.element_index(parts[1], bits)
            size = bits // 8
            if item is not None and item.bits == bits and index is not None and not distance % size:
                return f"{item.name}[{index_text(index)} - {distance // size}u]", item.signed, False
            if item is not None:
                return f"TABLE{bits}({item.name}, {index_text(parts[1])} - 0x{distance:X}u)", False, False
        found = super().access(address, bits, index_text, indexed)
        if found is None and parts is not None and LOADED_INSIDE and memory.program_rom(parts[0]) \
                and parts[0] >= memory.ROM_NAMES_FROM and parts[0] not in CODE_BYTES:
            # (a table with a name read at an index the analysis cannot bound: by its name and the bytes into it)
            name = self.tables[parts[0]].name if parts[0] in self.tables else self.data_names.get(parts[0])
            if name is not None:
                return f"TABLE{bits}({name}, {index_text(parts[1])})", False, False
        return found

    def named_before(self, address):
        """(name, bytes into it) of the table or piece of data with a name that 'address' is a few bytes into, in the
        same piece of the assets, or None"""
        if not memory.program_rom(address) or address < memory.ROM_NAMES_FROM:
            return None
        if not hasattr(self, "_named_starts"):
            names = dict(self.data_names)
            names.update({start: item.name for start, item in self.tables.items()})
            self._named = names
            self._named_starts = sorted(names)
        import bisect
        position = bisect.bisect_right(self._named_starts, address) - 1
        if position < 0:
            return None
        start = self._named_starts[position]
        if not 0 < address - start <= INSIDE_DISTANCE:
            return None
        if address - start > 0x40 and any(byte in CODE_BYTES for byte in range(start, address + 1)):
            return None    # (past the 0x40 the profile's NAMED_TABLE_DISTANCE adds, the piece must not end in code)
        piece = bisect.bisect_right(PIECE_STARTS, address) - 1
        if piece >= 0 and PIECE_STARTS[piece] > start:
            return None    # (another piece starts between them)
        return self._named[start], address - start

    def indexed_text(self, items, item, index):
        if memory.RAM_ELEMENT is not None and items is not self.tables and not item.indexed:
            item.indexed = True
            self.late.add(item.name)
        return super().indexed_text(items, item, index)

    def indexed_uses(self, text):
        """'text' with the plain uses of the variables that turned out arrays as their first element"""
        for name in sorted(self.late):
            text = re.sub(rf"\b{name}\b(?!\()", f"{name}(0)", text)
        return text

    def scalar(self, items, address, bits):
        if items is self.tables:
            item = items.get(address)
            if item is not None and item.bits != bits:
                return f"TABLE{bits}({item.name}, 0)"
            outer = self.inside(items, address)
            if outer is not None:
                return f"TABLE{bits}({outer.name}, 0x{address - outer.address:X}u)"
            found = self.element(items, address)
            if found is not None and (found[2] or found[0].bits != bits):
                return f"TABLE{bits}({found[0].name}, 0x{address - found[0].address:X}u)"
        return super().scalar(items, address, bits)


def status_parts(value, whole=False):
    """The C for a number of the status register's bits, [its parts by name]: the mode and the interrupt mask
    ('whole': a value of the register, whose mask is said at 0 too), or None where it has any other bit"""
    if value & ~(STATUS_SUPERVISOR | STATUS_MASK):
        return None
    parts = ["STATUS_SUPERVISOR"] if value & STATUS_SUPERVISOR else []
    if whole or value & STATUS_MASK:
        parts.append(f"STATUS_MASK({(value & STATUS_MASK) >> 8}u)")
    return parts or None


def status_change(value):
    """For a value of the status register with some of its parts set or cleared, (the value before, "|=" or "&=", the
    C of the other side, with '~' for the parts an "and" clears), else None"""
    if not isinstance(value, ir.Op) or value.name not in ("and", "or") or not isinstance(value.args[1], ir.Const):
        return None
    number = value.args[1].value
    parts = status_parts(number if value.name == "or" else ~number & 0xFFFF)
    if parts is None:
        return None
    if value.name == "or":
        return value.args[0], "|=", " | ".join(parts)
    return value.args[0], "&=", "~" + (parts[0] if len(parts) == 1 else f"({' | '.join(parts)})")


def reads_status(value):
    return any(isinstance(node, ir.Op) and node.name == "helper:read_status" for node in ir.walk(value))


class Printer(emit.Printer):
    def operator(self, node):
        if node.name in ("carry_add", "overflow_add", "carry_sub", "overflow_sub"):
            width = node.args[0].bits
            values = ", ".join(self.exact(arg).text for arg in node.args)
            return cprint.Value(f"m68k_{node.name}{width}({values})", cprint.PRIMARY, True, "u32")
        return super().operator(node)

    def helper(self, name, args, bits):
        values = [self.exact(arg).text for arg in args]
        if name == "read_status":
            return cprint.Value("read_status()", cprint.PRIMARY, True, "u32")
        base, _, part = name.partition("_")
        if base in SHIFT_KINDS:
            function = {"": "m68k_shift", "cy": "m68k_shift_carry", "ov": "m68k_shift_overflow"}[part]
            text = f"{function}(M68K_{base.upper()}, {values[0]}, {values[1]}, {values[2]}, {args[0].bits})"
            return cprint.Value(text, cprint.PRIMARY, True, "u32")
        if base in ("divu", "divs", "abcd", "sbcd", "chk"):
            return cprint.Value(f"m68k_{name}({', '.join(values)})", cprint.PRIMARY, True, "u32")
        return super().helper(name, args, bits)


class Writer(emit.FunctionWriter):
    def __init__(self, *args, **kwargs):
        super().__init__(*args, **kwargs)
        self.printer = Printer(self)

    def keeps_status(self, offset):
        return any(reads_status(statement.value) for statement in self.slot_stores(offset))

    def slot_hint(self, offset):
        if TRAP_STATUS and self.keeps_status(offset):
            return self.emitter.local_name(self.vars.unused("caller_status"))
        return super().slot_hint(offset)

    def status_text(self, value):
        """C for a value written to the status register, its parts by name with TRAP_STATUS"""
        if TRAP_STATUS and isinstance(value, ir.Const):
            parts = status_parts(value.value, whole=True)
            if parts is not None:
                return " | ".join(parts)
        change = status_change(value) if TRAP_STATUS else None
        if change is not None:
            before, operation, text = change
            return f"{self.exact(before)} {operation[0]} {text}"
        return self.exact(value)

    def statement(self, statement):
        if TRAP_STATUS and isinstance(statement, ir.SetStack) and self.keeps_status(statement.offset):
            # what a TRAP's handler changes of the status register it goes back with
            change = status_change(statement.value)
            if change is not None and change[0] == ir.Stack(statement.offset, statement.bits):
                self.current = statement
                return [f"{self.slot_name(change[0])} {change[1]} {change[2]};"]
        return super().statement(statement)

    def effect(self, statement):
        name = statement.name
        if name == "frame_wait":
            return [f"frame_wait_at({OTHER_FRAME_WAITS[statement.args[0].value]});" if statement.args
                    else "frame_wait();"]
        if name == "interrupt_returns_to":
            target = statement.args[0].value
            # (one that takes parameters: through a function of table.c that gives it 0 for each)
            taker = self.emitter.wrapper(target) is not None
            return [f"interrupt_returns_to({self.emitter.names[target]}{'_from_interrupt' if taker else ''});"]
        if name == "start_over":
            target = statement.args[0].value
            if self.emitter.wrapper(target) is not None:
                raise emit.EmitError(f"{self.function.name}: starts over in {self.emitter.prototype(target)}, which takes "
                                     "parameters or gives results")
            return [f"start_over({self.emitter.names[target]});"]
        if name == "write_sr":
            return [f"write_status({self.status_text(statement.args[0])});"]
        if name == "return_from_exception":
            return ["return_from_exception();"]
        if name == "stop":
            return [f"stop({self.exact(statement.args[0])});"]
        if name == "reset":
            return ["reset_devices();"]
        if name == "read":
            # a read of a device that does something when read, whose value nothing uses
            return [f"(void){self.exact(statement.args[0])};"]
        if name == "lost_stack":
            return [f"lost_stack(0x{statement.args[0].value:06X}u);"]
        return super().effect(statement)


class Emitter(emit.Emitter):
    """emit.Emitter with nothing of the V60 program's: the 68000 program's code addresses and tables"""

    def restores_current(self, entry):
        return None, None
