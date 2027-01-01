"""
Name:        pointers.py
Description: works out which registers point at which of the game's structures, so that a memory access
             through them reads as a field: OBJECT(r20)->unk_30 instead of mem_read32(r20 + 0x30u)
Version:     0.2.0
Created:     12-10-2026
Modified:    01-01-2027
Author:      Sebastian Toyos

The structures (STRUCTS) are OutRunners': the game objects (0x100 bytes, 124 of them below each screen's
block, run by the object loop with R20 pointing at each), the screen's car block (0x200 bytes at 1000 of
the screen's block, R23; its field 0 is the car's object) and the block of the screen a task runs (from
0x208000 or 0x218000, R25). A kind is (structure, offset): a pointer to a structure, or into it; or
("global", address): a pointer to a variable in work RAM, so that what is reached through it reads as
that variable.

Fields and variables symbols.txt says point at a structure (a struct name after their type) give
their kind to what is read from them: a u32 holds the address, a u16 the low half of it, which the code
puts in the work RAM page ("(r & 0xFFFF0000) | halfword"). An access through any expression of a known
kind reads as a field, not only through a register.

A kind may also say which family's structure it points into ((struct, offset, family): object.eggman_scene
in symbols.txt), so that what is read through it reads as that family's code reads its own object (its
scoped fields, emit.py). The family comes from what symbols.txt says a field, variable, parameter or local
points at, and from the function's own name: the object a function of a family runs on (R20 and R23 when
it starts) is that family's. Two paths, callers or returns that say two families of one structure say
the structure alone.

Pointers into the program ROM (REGIONS: "rom") have a kind of their own, without a structure: an address
from 0x1000 on in the ROM, plus any offset, or a word read from a field or variable symbols.txt says points
into the ROM ("rom" after its type). What is read through one reads the ROM itself (ROM16(p)) rather than
the board's bus; rom() stops the program if such an address ever falls outside the ROM.

A pointer into one of the board's devices (DEVICE_AREAS: from an address there, and that moved by an offset)
has the kind "io": what is read or written through it goes through the bus, io_read16(p), io_write16(p, value).

A pointer may also say which record of the program ROM it points at (ROM_STRUCTS: "struct NAME SIZE rom"; an
array of plain values, ELEMENTS, is a record of one value), and so may a table of them at a fixed address
(RECORD_TABLES). Then a read through it plus a record's number times its size, or past the record it is in,
is a field of that record (indexed_access: STRUCT(p)[i].field, STRUCT(p)[1].field, name[i].field); a field
that is an array (FIELD_ARRAYS: TYPE[N] in the record, TYPE[] after its end) takes an element's number too
(array_access: STRUCT(p)->field[j]). The number is what the code adds, looked through widenings, chains of
constant factors and the Z80's i + i; an offset that is not whole records points into the ROM, no more.

Forward over each function's blocks, a register keeps the kind of what it was set to:
  - another register, or one plus a constant (a pointer into the same structure; into a structure
    inside it, NESTED, a pointer to that one: the screen's block plus 0x1000 is its car);
  - an address BASE_KINDS names (the blocks of the two screens, 0x208000 and 0x218000);
  - "(r & 0xFFFF0000) | halfword": the game keeps structures in the 0x20xxxx page and links them with
    16-bit addresses, so this is another structure of the same kind, or the one PAGE_LINK_KINDS says the
    page of r's leads to (a screen's objects are in the page of its block);
  - the first of a run of players (PLAYERS) plus a multiple of their size: a player (none in OutRunners);
  - a word read from a variable that holds a pointer (GLOBAL_KINDS: the ends of the object list);
  - the variables' base (VARIABLES) plus a word read from a table of offsets
    symbols.txt says lead to a structure;
  - a slot of the function's own stack the pointer was kept in meanwhile (car_select_run's setup_bits).
Across functions: what a function finds in its registers when it starts is what its callers have there
(through calls of any kind), and what a call leaves in the registers it hands back is what the callee
has there when it returns. A caller that does not know says nothing; two that know different things make
it unknown. The context registers start as the game keeps them (CONTEXT_KINDS: R20 an object, R23 the
car, R25 the screen's block) unless the callers say otherwise. R20 holds an object wherever the game puts
it, except in the blocks of variables it walks (VARIABLE_BLOCKS: the test mode's settings), which read as
those variables. Inside a function, where paths meet, a kind holds only if it is the same on all of them.
Repeated until it settles.

This only decides how accesses are written, never what they do: the C reads and writes the same bytes.

The structures, places and rules above are the V60 program's. Another program sets its own in the module's
names below (tools/decompile_sound.py: the Z80's sound channels in its shared RAM, 16-bit pointers).
"""
import re

from v60 import ir

# a temporary of one instruction's (tADDR_N_hint), or of a Z80 pair's value it writes (pADDR_N_pair, z80/pairs.py):
# "local" lines name them tN and pN
TEMP_SPOT = re.compile(r"([tp])([0-9A-F]{4,6})_(\d+)_\w+")

STRUCTS = {}
VARIABLES = None          # the base of the game's variables (R24, which the code adds offsets to: the race
                              # records' copies from rom_00E0A0); R25 is the block of the screen each task runs
PLAYERS = (0, 0, 0)           # first, size, count of a run of player blocks (SegaSonic's); none
# (struct, offset) or ("global", address) -> (struct, bits): what a field or variable points at (Program)
TARGETS = {}
# (struct, family, offset) -> (what it points at, bits): a field one family of functions uses as a pointer;
# ("global", family, address) the same for a variable of the work RAM the family uses its own way
SCOPED_TARGETS = {}
# whether an access through the address a variable holds, itself reached by a register that has the variable's address,
# reads as what the variable's own line says it points at: the 053248's (konami_cpu/emit.py)
DOUBLE_LINKS = False
# whether a pointer to a structure of one byte plus a number the code works out is a pointer to another of them (a
# player's initials by the number of the one being changed): the 053248's
BYTES_BY_NUMBER = False
GLOBAL_FAMILY = None          # the family whose own names of the work RAM the function being analysed uses
CONTEXT_KINDS = {}
CONTEXT_STARTS = None      # the functions whose context registers start as CONTEXT_KINDS says: None, all of them
                           # (unless their callers disagree); a set of entries, those, the only ones a call through a
                           # slot goes to, and in the others what their callers have there and no more (the BIOS's
                           # code, whose context register is its own)
OBJECT = "object"          # the structure the game's objects are: the one the families' scoped fields are of
NO_CALLER_OBJECTS = ()     # (first, end) of the entries that take no OBJECT from their callers: code with records
                           # of its own (a console's BIOS), for which what a caller hands it, its object or a
                           # buffer in one, is no object (the BIOS's clock writes into the one InitializeRNG gives)
KEPT_REGISTERS = ()        # registers whose kind stays after a call to functions that put them back (keeps) and
                           # after an effect (the interrupts' handlers it lets in push and pop what they use)
KEEPS_CYCLES = False       # True: keeps is worked out for every function at once, the greatest fixed point (calls that
                           # go round, as an interpreter's commands jumping to each other, put the register back when
                           # none of them writes it), and a copy saved on the stack is followed from block to block;
                           # False: a call back into itself, and a copy restored in another block, are not known
ENDING_EFFECTS = ()        # (with KEEPS_CYCLES) the effects after which a function never comes back to its caller: an
                           # object's end, from which the runtime leaves the object's routine however deep it is. A
                           # way out through one, or through a call of a function that never comes back, puts back
                           # whatever it likes
OBJECT_REGISTERS = ()      # what the game keeps here it reads as objects, wherever it put them
OWN_REGISTERS = ()         # what points at the object a function runs on when it starts (the object loop's)
HINTS_OVER_FAMILY = False  # a parameter's type of a family in symbols.txt wins over the function's family on an own
                           # register (Simpsons: player_struggle runs on the player in U, its holder in X); emit too
HANDLER_FIELD = None  # where an object keeps the code the object loop runs for it: set to a function of a
                               # family, the object is that family's
# blocks of the work RAM the object registers walk as variables, not as objects: start -> size (the test
# mode reads and writes the settings, 0x20E600-0x20E67F, through R20)
VARIABLE_BLOCKS = {}
REGIONS = {"rom", "io"}       # kinds that are a memory, not a structure: the program ROM, a device of the board
# where the board's devices answer (the palettes, the mixers, the I/O chips, the link board...): a pointer
# there reaches a device, which the bus hands every read and write (game profile)
DEVICE_AREAS = ()
# the board's memories symbols.txt gives a type of their own (a tile's cell, a colour), read and written by functions of
# the runtime's: kind -> {("read" or "write", bits): function}; and the ones a fixed distance from another: kind -> (how
# far, the kind there). None by default; the 053248's (konami_cpu/emit.py)
BOARD_PLACES = {}
BOARD_NEIGHBOURS = {}
OFFSET = ("offset", 0)        # not a pointer: a value below 0x10000 (a halfword read, a mask...), an offset
CONFLICT = ("conflict", 0)    # callers that know different things: nothing is known
UNKNOWN = ("unknown", 0)      # a caller that does not know
NO_KIND = ("none", 0)         # a site hint (Program's site_hints): the register points at nothing known there, whatever
                              # its value's kind would be
ROUNDS = 40
WORK_RAM = (0, 0)
SPARE_RAM = ()    # (memory.SPARE_RAM)
ADDRESS_MASK = 0xFFFFFF
POINTER_BITS = 32              # a value read at this width holds a whole address
PAGE_LINKS = True              # structures linked by the low halves of their addresses, in the work RAM page
TYPED_LINKS = False            # with PAGE_LINKS, where all the RAM is in page 0 with the registers of the hardware: a
                               # page and a low half are a pointer only where symbols.txt says what the low half
                               # links, or it is another pointer's (LD IY,IX), and a link read alone (zero
                               # extended: the page's 0) is one too
SPAWNERS = {}                  # a function that makes an object -> (the register it takes the object's first handler
                               # in, the register it hands the object back in): the object is the handler's family's
ROM_DATA = (0x1000, 0x200000)  # where the program ROM's data can be (the vectors and first code are below)
ARRAYS = {}                    # struct -> (first, count): structures one after another, so that a pointer
                               # moved by the size of one points at the next (PLAYERS has its own rules)
STRUCT_FUNCTION = "ram"        # what gives a pointer to a structure from its address (game/support.h)
ROM_STRUCTS = set()            # structures that are records of the program ROM: read through ROM_FUNCTION
ROM_FUNCTION = "rom"           # ... and what gives a pointer to one of those (const)
RECORDS_BY_ADDRESS = False      # a record of those by its number through a number the C does not keep is the one at
                               # the address the code works out, STRUCT(p - 0x1u)->field, not STRUCT(p)[-1].field
                               # (emit.py: ROM_FUNCTION finds each record in the game's assets by its own address,
                               # and a record past or before it may be in another of them)
BOARD_STRUCTS = set()          # structures (and arrays of values) in a memory of the board the code uses as
                               # plain memory (the video RAM, the sprite RAM, the sound program's RAM)
BOARD_FUNCTION = "board"       # ... and what gives a pointer to one of those
BOARD_BYTE_FUNCTION = "board"  # ... to a byte of those (a game whose board keeps 16-bit words in the host's order: its lane)
CONSTANTS = False              # registers keep the constants they are set to, so that a pointer moved by one
                               # (the Z80's "ld de,12h ... add iy,de") keeps its kind
PAGED = False                  # structures a page long, one per page: (p & FF00) | n is field n of p's (page_parts)
PAGE_MOVES = False             # ... and the moves within a page and onto the next as such (dec l; inc h with L
                               # kept: page_parts), memory.STATE_PAGED_WALKS
PAGE_STEPS = False             # ... and by a number of pages worked out: ((p >> 8) + n) << 8, n any byte
                               # (memory.STATE_PAGE_STEPS)
WIDENED_BASES = False          # a base register widened again from 16 bits it is known to fit, or a link read as 16
                               # bits and widened, is the pointer it was: type the access by what it points at
                               # (a constant address of a record that the cleaning keeps in a register)
FUNCTION_TARGETS = {}          # {function: {(struct, offset): (what it points at, bits)}}: what a field points at in
                               # that function only, over TARGETS and the families' SCOPED_TARGETS (while it is analysed)
# addresses that are a structure of the game: the blocks of the two screens (R25 of each task)
BASE_KINDS = {}
# the arrays of values of the board's areas the C keeps typed pointers into (memory.BOARD_POINTERS): (start, end,
# kind, bytes a value); an address of a value there is a pointer of that kind, where it starts (decompile.py)
BOARD_ARRAY_PLACES = ()
# memory.BOARD_PLACE_MOVES: a pointer into one of them moved by a constant is one into the same array
BOARD_PLACE_MOVES = False
PLACE_MOVES_USED = set()    # (the kinds it moved a pointer of: decompile.py stops on the switch on and unused)
# of the arrays of values the C keeps typed pointers into, those of the state's (memory.STATE_VALUE_ARRAYS, the same
# form): a pointer at their start, or at one of their values, plus a number of values the code works out points at a
# value (state_arrays.indexed_kind). Empty: none
VALUE_ARRAY_PLACES = ()
# of those, the kinds of a memory that keeps a byte for each halfword of address (memory.HALF_AREAS): a pointer of
# one moved off its value (past it, or back to the odd address before it) is a place on the bus there, a device's
HALF_KINDS = frozenset()
# what the page of a structure's address plus a 16-bit link points at, where it is not the same structure:
# the objects of a screen are in the page of its block (0x200400-0x207FFF, 0x210400-0x217FFF)
PAGE_LINK_KINDS = {}
# structures inside others: struct -> (offset, size, inner struct); a pointer into one is a pointer to it
NESTED = {}
# structures right below others: struct -> (size, the structure below it): below each screen's block, its
# objects' area (the lists of the objects, their slots, the spare object and the 124 objects)
BELOW = {}
# structures at fixed addresses, whose fields the code also reaches by their own address: start -> (struct,
# how far into it): the blocks of the two screens (up to the game's variables at 0x20E000) and the race
# records (each screen's, and the copy of them each screen keeps)
INSTANCES = {}
# the family the structure at a fixed address always is (a game profile's: TMNT's objects 0-3 are the turtles), whose
# fields an access by that address reads; none by default
INSTANCE_FAMILIES = {}
LOCAL_INSTANCES = {}          # the same for the function being analysed alone (Program's 'instance_families')
# records at a fixed address the code reaches only by a number (a constant there is a name of its own, not their
# field): start -> struct
NUMBERED_RECORDS = {}
RINGS = {}                     # element structure -> (structure, member's offset, count): memory.STATE_RINGS
RING_OFFSETS = {}              # (structure, field's offset) -> the element structure of the ring of RINGS whose byte
                               # offsets the field holds (memory.STATE_RING_OFFSETS)
RING_OFFSET = "ring_offset"    # (RING_OFFSET, element): no pointer, a byte offset of a record of that ring
RUNS = set()                   # structures laid one after another wherever a pointer starts (no fixed base,
                               # unlike ARRAYS): a pointer moved past one points into the next
ELEMENTS = {}                  # structure -> element type: an array of one value per element (symbols.txt
                               # "elements"), read as NAME(p)[i] rather than through a field; in the program
                               # ROM, the work RAM or a memory of the board
UNALIGNED = set()              # of those, the ones the program keeps at addresses that are not a multiple of
                               # their width ("elements ... unaligned"): read through a type of alignment 1
RECORD_TABLES = {}             # program ROM address -> (name, ROM structure): a table of records, name[i].field
STATE_RECORDS = {}             # program ROM address -> (name, structure): memory.ROM_STATE_RECORDS (rom_copies.py)
LINK_TABLES = {}               # name -> the C type of its links: a table of links the game's loader makes an array of
                               # pointers of (memory.ROM_LINK_TABLES; decompile.py)
RECORD_POINTERS = False        # a pointer the C keeps to a record of one of those tables, the table's address
                               # plus whole records, reads &name[i] (the table itself) rather than rom_pointer()
RECORD_OFFSETS = False         # with RECORD_POINTERS: a number of records worked out in fewer bits ((uint8_t)(x *
                               # 2u) * 4u in records of 8: x & 0x7F), and a record a number of bytes into a table
                               # that is not whole records (record_at(name, bytes)), read through the table
                               # rather than rom_pointer()
RECORD_COUNTS = {}             # program ROM address -> how many records a table of them has (table NAME[COUNT]
                               # STRUCT): a constant address in any of them reads name[n].field
SCOPED_ARRAYS = {}             # (struct, family, offset) -> (bits, count): a family's field that is an array
FIELD_ARRAYS = {}              # (struct, offset) -> (bits, count): a field that is an array of 'count' elements
RECORD_ARRAYS = {}             # (struct, offset) -> (name, records): the records of another structure that follow a
                               # record of the program ROM's at its end, its member records[] (crash_physics's
                               # crash_entries): a pointer to its end is name's
                               # of 'bits' (None: it goes on past the record's end), read STRUCT(p)->field[i]
SLOTS = frozenset()            # memory.ROM_SLOTS and STATE_SLOTS together
BYTE_COUNTS = {}               # memory.ROM_BYTE_COUNTS and STATE_BYTE_COUNTS together
ANY_KINDS = {}                 # struct -> the structures its links lead to (memory.ROM_ANY): const void * in the C
RECORD_VALUES = {}             # (struct, offset) -> (name, kind): an array of values, or of records, inside or after a
                               # record of the program ROM's that the code moves a pointer on to (memory.ROM_FOLLOWING)
MEMBERS = {}                   # struct -> {offset: (name, structure, count)}: a structure inside another
                               # (symbols.txt "member"), read outer->name.field or outer->name[k].field
LINK_RECORDS = {}              # struct -> [(name, offset, what, detail, count)]: the record kinds of the program ROM's
                               # whose records the game's loader makes as native structs (memory.ROM_LINK_RECORDS;
                               # decompile.py): what is "link" (detail the kind it leads to) or "value" (detail
                               # (bits, signed)), "function" (a function's number), "records" (the records after
                               # it), "closed" (the links after it up to a 0, then a record of their kind, detail),
                               # "self" (a link by how many bytes from its own place it leads, a halfword),
                               # "word" (a 24-bit link, the low part of a 32-bit value), "top" (the byte on top of
                               # one), "object" (the link an object takes, memory.ROM_OBJECT_LINKS; detail the
                               # name of the number beside it, or None) or "inside" (a structure of plain values;
                               # detail (its kind, [(the C of one of them, its offset, its bits)])); count None for
                               # one value, n for an array of n, 0 for an array past the record's end
OBJECT_LINK_PLACES = {}        # (struct, offset) of an "object" member of those -> the member of struct object the
                               # code stores its link in (memory.ROM_OBJECT_PLACES; decompile.py)
LINK_STATE = set()             # (struct, member): those of LINK_RECORDS' links that lead into the state (a
                               # structure or an array of values of the work RAM's), which the loader makes with ram()
LINK_VARIANTS = {}             # struct -> record_variants.Records: those of them of several sizes, each place in LINK_RECORDS
                               # one of the structure record_variants.py lays out
LINK_MIXED = {}                # (struct, member) -> the number's name: a link member of those that holds a number at
                               # other times (memory.ROM_LINK_MIXED), read in place by that name
CLOSED_LISTS = {}              # elements kind -> the kind its links lead to: the lists of links closed by a 0, with one
                               # more record of the kind after it, that follow the records of a kind of LINK_RECORDS
                               # (closed_lists.py; decompile.py)
LINK_TABLE_KINDS = {}          # name -> the kind of LINK_RECORDS a table of links (LINK_TABLES) leads to, or None
                               # where its records are read in place (decompile.py; memory.table_registry)
RECORD_ARRAY_READS = False     # a constant read past a record whose records follow it (RECORD_ARRAYS) is a field of
                               # one of them, through the record's member (frames->pieces[0].sprite), not a field of
                               # the next record of its run (decompile.py: with memory.ROM_LINK_RECORDS on)


BASES = {}                     # name -> address of the program's data, for "STRUCT@NAME" (decompile.py)
# A big-endian program whose runtime keeps its memories the other way round (the 68000's: m68000/emit.py), so
# that a value of any width at any address is a plain value of the little-endian host's: a structure's bytes
# run backwards in the host's memory too. Its fields are declared from its end (Layouts.declarations), the
# macro that gives a pointer to one takes its size (STRUCT(address) is ram((address), sizeof(struct ...)), the
# place of its last byte), and a record past the one a pointer is in is reached by moving the pointer
# (STRUCT(p + 0xAu)->field, emit.py), never by an index, which would run the other way. Arrays of values
# (ELEMENTS), fields that are arrays and tables of records are not laid out that way (Layouts says so)
REVERSED = False
# with REVERSED, the macro of the C that is 1 on a big-endian host (GAME_BIG_ENDIAN), where the board keeps its work RAM
# as the program has it and reads the program's records so: the structures of both are declared in both orders. None: in
# the reversed one only
BOTH_ORDERS = None
# ... and whose loader turns a table of records to the host's order a whole record at a time (its registry gives the
# record's size), so that each record runs backwards as a structure does and the table reads name[i].field: the
# 68000's (m68000/decompile.py). Off, a program with REVERSED has no tables of records.
RECORDS_LOADED_WHOLE = False
# ... and whose values a pointer walks (ELEMENTS) are read one at a time at their address, NAME(p), and one of another
# width there NAME_32(p): the 68000's. Off, a program with REVERSED has no ELEMENTS.
ELEMENT_READS = False
# A family whose name starts with another's and "_" (enemy_walk, enemy) is a kind of that one: its view holds the
# fields of the families above it too, unless one of its own takes their bytes (symbols.txt names each field once,
# in the family that has it in common). Off, every family's view holds only its own scoped lines.
NESTED_FAMILIES = False
# A program that names its data by keys of its own rather than by the addresses its code uses (the 053248's: a window
# address is a different place in each bank, konami_cpu/emit.py): a function (address) -> the key its tables of
# records (RECORD_TABLES) and what its tables lead to (TARGETS) are keyed by, or None where the address names no data
# of the program's; and one this module calls with each function's entry before it walks it, as the key of a window
# address depends on the function's bank. None for both by default: the addresses are the keys.
DATA_KEY = None
ENTERING = None
# How many records before a table of records (RECORD_TABLES) a base plus a record's number may start from and still
# read that table, by its name, where the code counts its records from 1 (the 053248's team moves); 0 by default: none
RECORDS_BEFORE = 0


def data_key(value):
    """The key the program's data at address 'value' is named by (DATA_KEY), or the address itself"""
    if DATA_KEY is None:
        return value
    found = DATA_KEY(value)
    return value if found is None else found


def element_ctype(struct, types):
    """The C type of one value of an array of plain values ('struct' in ELEMENTS; 'types' the layouts' TYPES):
    uint16_t, or unaligned_uint16 (game/support.h: the same with an alignment of 1) where the program keeps
    them at addresses that are not a multiple of their width (UNALIGNED)."""
    from . import cell_storage    # (step 9, t9h: memory.TEXT_CELL_STORAGE, a kind whose values are the layer's records)
    record = cell_storage.ctype(struct)
    if record is not None:
        return record
    bits, signed = types[ELEMENTS[struct]]
    name = f"{'' if signed else 'u'}int{bits}"
    return f"unaligned_{name}" if struct in UNALIGNED else f"{name}_t"


def link_kind(link, offset=0):
    """The kind of a pointer to what 'link' names (symbols.txt): STRUCT, STRUCT.FAMILY or a region;
    STRUCT+OFFSET (hexadecimal) that many bytes into one; STRUCT@BASE (BASE a name of the program's data or an
    address, then maybe + a hexadecimal offset) no pointer but a byte offset from BASE to one: ("to", base,
    STRUCT)."""
    if "@" in link:
        struct, _, base = link.partition("@")
        if not base:
            return "rel", struct    # (a byte offset from the table it is read from: STRUCT@)
        name, plus, extra = base.partition("+")
        address = BASES[name] if name in BASES else int(name, 16)
        extra = int(extra, 16) if plus else 0
        return "to", address + extra, struct, address, extra
    struct, plus, extra = link.partition("+")
    if plus:
        offset += int(extra, 16)
    struct, _, family = struct.partition(".")
    return (struct, offset, family) if family else (struct, offset)


def family_of(kind):
    """The family of the structure a kind points into, or None."""
    return kind[2] if kind is not None and len(kind) > 2 else None


def paged(kind):
    """True for a pointer into a structure a page long whose array starts on a page (the Z80's sequence
    players): its high byte picks the structure, its low byte the field."""
    return PAGED and kind is not None and kind[0] in STRUCTS and STRUCTS[kind[0]] == 0x100 \
        and kind[0] in ARRAYS and ARRAYS[kind[0]][0] & 0xFF == 0


def is_page_mask(node):
    return isinstance(node, ir.Op) and node.name == "and" and isinstance(node.args[1], ir.Const) \
        and node.args[1].value == 0xFF00 and node.bits == 16


def stripped(node):
    """'node' without the widenings and narrowings around it."""
    while isinstance(node, ir.Op) and node.name in ("zext", "fits", "trunc"):
        node = node.args[0]
    return node


def page_step(node):
    """(p, n) where 'node' is ((p >> 8) + n) << 8 with n a byte worked out (not a constant: page_parts takes
    those), in either order: p's record moved n pages on, at its start (PAGE_STEPS); else None."""
    if not PAGE_STEPS:
        return None
    node = stripped(node)
    if not (isinstance(node, ir.Op) and node.name == "shl" and isinstance(node.args[1], ir.Const)
            and node.args[1].value == 8):
        return None
    page = stripped(node.args[0])
    if not (isinstance(page, ir.Op) and page.name == "add" and page.bits == 8):
        return None
    for shifted, amount in (page.args, tuple(reversed(page.args))):
        shifted = stripped(shifted)
        if isinstance(shifted, ir.Op) and shifted.name == "shr" and isinstance(shifted.args[1], ir.Const) \
                and shifted.args[1].value == 8 and isinstance(stripped(shifted.args[0]), ir.Reg) \
                and not isinstance(amount, ir.Const):
            return stripped(shifted.args[0]), amount
    return None


def page_moved(kept, high):
    """(p, n) where 'kept' is p & FF and 'high' ((p >> 8) + n) << 8: p moved n pages on ("inc h", L kept);
    else None."""
    if not (isinstance(kept, ir.Op) and kept.name == "and" and isinstance(kept.args[1], ir.Const)
            and kept.args[1].value == 0xFF):
        return None
    high = stripped(high)
    if not (isinstance(high, ir.Op) and high.name == "shl" and isinstance(high.args[1], ir.Const)
            and high.args[1].value == 8):
        return None
    page = stripped(high.args[0])
    if not (isinstance(page, ir.Op) and page.name in ("add", "sub") and isinstance(page.args[1], ir.Const)):
        return None
    shifted = stripped(page.args[0])
    if not (isinstance(shifted, ir.Op) and shifted.name == "shr" and isinstance(shifted.args[1], ir.Const)
            and shifted.args[1].value == 8 and shifted.args[0] == kept.args[0]):
        return None
    return kept.args[0], page.args[1].value if page.name == "add" else -page.args[1].value


def masked_register(node):
    """(p, c) for p, or p + c with c a byte, under a page mask; else None."""
    node = stripped(node)
    if isinstance(node, ir.Reg):
        return node, 0
    if isinstance(node, ir.Op) and node.name == "add" and isinstance(node.args[1], ir.Const) \
            and isinstance(stripped(node.args[0]), ir.Reg) and node.args[1].value < 0x100:
        return stripped(node.args[0]), node.args[1].value
    return None


def page_record(node):
    """(p, n, c) where 'node' is in the page of register p's value plus c (a byte: the caller checks that it
    stays in the page), n pages on: p & FF00, (p + c) & FF00, (p & FF00) | low, ((p >> 8) + n) << 8,
    (p & FF) | ((p >> 8) + n) << 8 (PAGE_MOVES); else None."""
    if not PAGE_MOVES:
        return None
    node = stripped(node)
    if is_page_mask(node) and masked_register(node.args[0]) is not None:
        register, low = masked_register(node.args[0])
        return register, 0, low
    if not isinstance(node, ir.Op) or node.bits != 16:
        return None
    if node.name == "or":
        for kept, other in (node.args, tuple(reversed(node.args))):
            moved = page_moved(kept, other)
            if moved is not None and isinstance(moved[0], ir.Reg):
                return moved[0], moved[1], 0
            if is_page_mask(kept) and masked_register(kept.args[0]) is not None:
                register, low = masked_register(kept.args[0])
                return register, 0, low
    if node.name == "shl" and isinstance(node.args[1], ir.Const) and node.args[1].value == 8:
        page = stripped(node.args[0])
        if isinstance(page, ir.Op) and page.name == "add" and isinstance(page.args[1], ir.Const):
            shifted = stripped(page.args[0])
            if isinstance(shifted, ir.Op) and shifted.name == "shr" and isinstance(shifted.args[1], ir.Const) \
                    and shifted.args[1].value == 8 and isinstance(shifted.args[0], ir.Reg):
                return shifted.args[0], page.args[1].value, 0
    return None


def page_parts(node, state, zeros):
    """(structure, field offset, the structure's address) for a pointer into a paged structure set a byte
    at a time: p & FF00 (the structure), (p & FF00) | n ("ld l,n"), (p & FF00) | (p + n) & FF ("inc l"), or
    q | n with q a structure's own address; None otherwise."""
    if is_page_mask(node):
        inner = kind_of(node.args[0], state, zeros)
        return (inner[0], 0, node) if paged(inner) else None
    if isinstance(node, ir.Op) and node.name == "shl" and node.bits == 16 and isinstance(node.args[1], ir.Const) \
            and node.args[1].value == 8:
        # the next page's structure ("inc h; ld l,0"): ((p >> 8) + n) << 8
        page = node.args[0]
        while isinstance(page, ir.Op) and page.name in ("zext", "fits", "trunc"):
            page = page.args[0]
        stepped = page_step(node)
        if stepped is not None:
            inner = kind_of(stepped[0], state, zeros)
            return (inner[0], 0, node) if paged(inner) else None
        if isinstance(page, ir.Op) and page.name == "add" and isinstance(page.args[1], ir.Const):
            high = page.args[0]
            while isinstance(high, ir.Op) and high.name in ("zext", "fits", "trunc"):
                high = high.args[0]
            if isinstance(high, ir.Op) and high.name == "shr" and isinstance(high.args[1], ir.Const) \
                    and high.args[1].value == 8:
                inner = kind_of(high.args[0], state, zeros)
                if paged(inner):
                    return inner[0], 0, node
        return None
    if not (isinstance(node, ir.Op) and node.name == "or" and node.bits == 16):
        return None
    for kept, high in (node.args, tuple(reversed(node.args))) if PAGE_MOVES else ():
        # the same field of another record ("inc h" with L kept): (p & FF) | ((p >> 8) + n) << 8
        moved = page_moved(kept, high)
        if moved is not None:
            inner = kind_of(moved[0], state, zeros)
            if paged(inner):
                return inner[0], inner[1], node
    for kept, low in (node.args, tuple(reversed(node.args))):
        if is_page_mask(kept):
            inner = kind_of(kept.args[0], state, zeros)
            if not paged(inner):
                continue
            if isinstance(low, ir.Const) and low.value < 0x100:
                return inner[0], low.value, kept
            byte = low
            while isinstance(byte, ir.Op) and byte.name in ("zext", "fits", "trunc"):
                byte = byte.args[0]
            if isinstance(byte, ir.Op) and (byte.name == "add" or byte.name == "sub" and PAGE_MOVES) \
                    and isinstance(byte.args[1], ir.Const):
                moved = byte.args[0]
                while isinstance(moved, ir.Op) and moved.name in ("zext", "fits", "trunc"):
                    moved = moved.args[0]
                if moved == kept.args[0]:
                    step = byte.args[1].value if byte.name == "add" else -byte.args[1].value
                    return inner[0], (inner[1] + step) & 0xFF, kept
        elif isinstance(low, ir.Const) and low.value < 0x100:
            inner = kind_of(kept, state, zeros)
            if paged(inner) and inner[1] == 0:
                return inner[0], low.value, kept
    return None


def below(struct, offset):
    """(struct, offset) of a place before the start of 'struct' that BELOW says is another structure (or one
    inside that, NESTED), or None."""
    if struct not in BELOW or offset >= 0:
        return None
    size, under = BELOW[struct]
    if offset < -size or under not in STRUCTS:
        return None
    offset += size
    for start, length, nested in NESTED.get(under, ()):
        if start <= offset < start + length and nested in STRUCTS:
            return nested, offset - start
    return under, offset


def instance_of(value):
    """(start, struct, offset) when 'value' is the address of a field of a structure at a fixed address
    (INSTANCES), or None; a structure inside it (NESTED) is left to the pointers that reach it."""
    for start, (struct, extent) in INSTANCES.items():
        if start <= value < start + extent:
            offset = value - start
            if any(inner <= offset < inner + size for inner, size, _ in NESTED.get(struct, ())):
                return None
            return start, struct, offset
    return None


def player_constant(value):
    first, size, count = PLAYERS
    if first <= value < first + size * count:
        return "player", (value - first) % size
    for struct, (start, number) in ARRAYS.items():
        size = STRUCTS[struct]
        if start <= value < start + size * number:
            return struct, (value - start) % size
    return None


def in_work_ram(value):
    return WORK_RAM[0] <= value < WORK_RAM[1] or any(start <= value < end for start, end in SPARE_RAM)


def record_table(value):
    """(structure, offset into its first record) for an address at the start of a table of records, or into
    its first record (a column of the table: hud_gauge_positions_3p + 2, the y's); None otherwise. A table
    symbols.txt gives the number of records of (RECORD_COUNTS) takes an address in any of them: the offset is
    then past the first record's end."""
    for address, (_, struct) in RECORD_TABLES.items():
        if 0 <= value - address < STRUCTS[struct] * RECORD_COUNTS.get(address, 1):
            return struct, value - address
    return None


def record_before(value):
    """(structure, a negative offset) for an address a whole number of records (up to RECORDS_BEFORE) before a table
    of records: the base the code adds a record's number to where the numbers start at 1 (team_moves[i - 1].field);
    None otherwise"""
    for address, (_, struct) in RECORD_TABLES.items():
        size = STRUCTS[struct]
        for count in range(1, RECORDS_BEFORE + 1):
            if value == address - count * size:
                return struct, -count * size
    return None


def instance_record(value):
    """(structure, offset into it) for an address in the first record of a structure at a fixed address
    (INSTANCES), which the code counts records on from: a record's number times its size plus this address
    reads RACE(RACE_COPY_1)[player].segment; None otherwise."""
    for address, (struct, extent) in INSTANCES.items():
        if struct in STRUCTS and 0 <= value - address < min(extent, STRUCTS[struct]):
            return struct, value - address
    for address, struct in NUMBERED_RECORDS.items():
        if struct in STRUCTS and 0 <= value - address < STRUCTS[struct]:
            return struct, value - address
    return None


def record_table_name(value):
    """(name, structure, offset) of the table of records whose first record 'value' is in, or None."""
    for address, (name, struct) in RECORD_TABLES.items():
        if 0 <= value - address < STRUCTS[struct] * RECORD_COUNTS.get(address, 1):
            return name, struct, value - address
    return None


def upper_bound(node):
    """The largest value 'node' can have, from its masks, constant factors and widths."""
    if isinstance(node, ir.Const):
        return node.value
    if isinstance(node, ir.Op):
        name, args = node.name, node.args
        if name == "and":
            return min(upper_bound(arg) for arg in args)
        if name in ("zext", "fits"):
            return upper_bound(args[0])
        if name == "mul" and isinstance(args[1], ir.Const):
            return upper_bound(args[0]) * args[1].value
        if name == "shl" and isinstance(args[1], ir.Const):
            return upper_bound(args[0]) << args[1].value
        if name in ("shr", "sar") and isinstance(args[1], ir.Const) and name == "shr":
            return upper_bound(args[0]) >> args[1].value
    return (1 << node.bits) - 1


def narrow_count(node, size):
    """The number of elements of 'size' bytes in an offset worked out in fewer bits than an address: a power
    of two times x in a halfword (shl.h, or a product cut to 16 bits) is x with its bits past the halfword
    dropped: (uint16_t)(x << 1) is element x & 0x7FFF of a table of words, exactly. None otherwise."""
    while isinstance(node, ir.Op) and node.name in ("zext", "fits") and node.args[0].bits < node.bits:
        node = node.args[0]
    width = node.bits
    if isinstance(node, ir.Op) and node.name == "trunc":
        node = node.args[0]
    elif not (isinstance(node, ir.Op) and width < POINTER_BITS):
        return None
    factor, base = 1, node
    while isinstance(base, ir.Op) and base.name in ("shl", "mul") and isinstance(base.args[1], ir.Const) and (
            base.name == "shl" or base.args[1].value > 0 and base.args[1].value & (base.args[1].value - 1) == 0):
        factor *= 1 << base.args[1].value if base.name == "shl" else base.args[1].value
        base = base.args[0]
    if base is node or size & (size - 1) or not size <= factor < 1 << width or factor % size:
        return None
    kept = base if upper_bound(base) * factor < 1 << width else \
        ir.op("and", (base, ir.Const((1 << (width - (factor.bit_length() - 1))) - 1, base.bits)), base.bits)
    if factor == size:
        return kept
    if kept.bits < POINTER_BITS:
        kept = ir.op("zext", (kept,), POINTER_BITS)
    return ir.op("mul", (kept, ir.Const(factor // size, POINTER_BITS)), POINTER_BITS)


def signed_scaled(node, size):
    """With SIGNED_RECORD_INDEXES, the 6809's signed index of a table of records 2^n bytes long, "LDA A,X" after ASLA
    n times: the byte x << n taken as signed, (int8_t)(x << n), is that many records times the size, so the record's
    number is (int8_t)(x << n) / size, exactly (its low n bits are 0); None for anything else."""
    if not SIGNED_RECORD_INDEXES or size < 2 or size & (size - 1) or not isinstance(node, ir.Op) \
            or node.name != "sext" or not isinstance(node.args[1], ir.Const) or node.args[1].value != 8:
        return None
    factor, base = 1, node.args[0]
    while isinstance(base, ir.Op) and base.name in ("zext", "fits", "trunc"):
        base = base.args[0]
    while isinstance(base, ir.Op) and base.name == "shl" and isinstance(base.args[1], ir.Const):
        factor, base = factor << base.args[1].value, base.args[0]
    if factor != size:
        return None
    return ir.op("sdiv", (node, ir.Const(size, node.bits)), node.bits)


def signed_field_part(node, size):
    """With SIGNED_RECORD_INDEXES, (the record's index, the field's offset) for (int8_t)((x << n) + c), c below a
    record's size 2^n: the low n bits are 0 before c is added, so c goes in without a carry and the sign stays the
    record's (gauge_print_count's "ASLA; INCA; LDA A,Y": the second byte of record x); None for anything else."""
    if not SIGNED_RECORD_INDEXES or not isinstance(node, ir.Op) or node.name != "sext":
        return None
    inner = node.args[0]
    if not (isinstance(inner, ir.Op) and inner.name == "add" and isinstance(inner.args[1], ir.Const)
            and 0 < inner.args[1].value < size):
        return None
    index = ir.op("sext", (inner.args[0], node.args[1]), node.bits)
    return (index, inner.args[1].value) if signed_scaled(index, size) is not None else None


def scaled_count(node, size, zeros=None):
    """The number of whole records of 'size' bytes 'node' is an offset of (x for "x * size", "x << n" with
    size 2^n, a constant's quotient), or None. Widenings are looked through, and a cut to fewer bits that
    keeps every bit the value can have (the Z80's byte arithmetic): an index cut for real wraps where a
    record number would not."""
    signed = signed_scaled(node, size)
    if signed is not None:
        return signed
    narrow = narrow_count(node, size)
    if narrow is not None:
        return narrow
    while isinstance(node, ir.Op) and (node.name in ("zext", "fits")
                                       or node.name == "trunc" and upper_bound(node.args[0]) < 1 << node.bits):
        node = node.args[0]
    if isinstance(node, ir.Op) and node.name == "trunc" and size & (size - 1) == 0:
        # an index the code works out in fewer bits (shl.h): a power of two times x, cut to them, is a number
        # of records cut to so many bits fewer: (uint16_t)(x << 1) is element x & 0x7FFF of a table of words
        width = node.bits
        factor, base = 1, node.args[0]
        while isinstance(base, ir.Op) and (base.name == "shl" and isinstance(base.args[1], ir.Const)
                                           or base.name == "mul" and isinstance(base.args[1], ir.Const)
                                           and base.args[1].value & (base.args[1].value - 1) == 0):
            factor *= 1 << base.args[1].value if base.name == "shl" else base.args[1].value
            base = base.args[0]
        if size <= factor < 1 << width:
            kept = ir.op("and", (base, ir.Const((1 << (width - (factor.bit_length() - 1))) - 1, base.bits)), base.bits)
            return kept if factor == size else ir.op("mul", (kept, ir.Const(factor // size, base.bits)), base.bits)
        return None
    if isinstance(node, ir.Const):
        value = node.value if node.value < 0x80000000 else node.value - 0x100000000
        return ir.Const(value // size & 0xFFFFFFFF, 32) if value % size == 0 else None
    if size == 1:
        return node
    if isinstance(node, ir.Reg) and zeros is not None and size & (size - 1) == 0 \
            and zeros.get(node.index, 0) >= size.bit_length() - 1:
        # a register known to hold a multiple of the size (stage x 2, kept in a register): its quotient
        return ir.op("udiv", (node, ir.Const(size, node.bits)), node.bits)
    # (a chain of constant factors and shifts: x * 2 * 2 is four times x)
    factor, base = 1, node
    while isinstance(base, ir.Op) and base.bits == node.bits and (
            base.name == "mul" and any(isinstance(arg, ir.Const) for arg in base.args)
            or base.name == "shl" and isinstance(base.args[1], ir.Const)):
        if base.name == "shl":
            factor, base = factor << base.args[1].value, base.args[0]
        else:
            constant, other = (base.args[1], base.args[0]) if isinstance(base.args[1], ir.Const) else base.args
            factor, base = factor * constant.value, other
    if factor == size:
        return base
    if factor > size and factor % size == 0:
        return ir.op("mul", (base, ir.Const(factor // size, base.bits)), base.bits)
    return None


def outer_scaled_count(node, size):
    """The number of whole records of 'size' bytes in a constant factor times an offset worked out in fewer
    bits, where the two factors make the record: (uint8_t)(x * 2u) * 4u in records of 8 is x & 0x7F
    (narrow_count with the size over the outer factor). None otherwise."""
    factor, base = 1, node
    while isinstance(base, ir.Op) and (base.name == "shl" and isinstance(base.args[1], ir.Const)
                                       or base.name == "mul" and any(isinstance(arg, ir.Const) for arg in base.args)):
        if base.name == "shl":
            factor, base = factor << base.args[1].value, base.args[0]
        else:
            constant, other = (base.args[1], base.args[0]) if isinstance(base.args[1], ir.Const) else base.args
            factor, base = factor * constant.value, other
    if factor <= 1 or factor >= size or size % factor:
        return None
    return narrow_count(base, size // factor)


def records_kind(kind):
    """True for the kind of a pointer to (or into) a record of the program ROM, or to a value of an array
    (ELEMENTS, wherever it is), which may move by whole records: by an index, or past the end of one into
    the next."""
    return kind is not None and kind[0] in STRUCTS and (kind[0] in ROM_STRUCTS or kind[0] in ELEMENTS)


def rom_records_kind(kind):
    """records_kind for the program ROM's: a pointer that moves off them points into the ROM, no more."""
    return records_kind(kind) and kind[0] in ROM_STRUCTS


def in_variable_block(kind):
    """True for a pointer to a variable of one of VARIABLE_BLOCKS."""
    return kind is not None and kind[0] == "global" and \
        any(start <= kind[1] < start + size for start, size in VARIABLE_BLOCKS.items())


def walks_variable_block(node, state):
    """True when 'node' is worked out from a register that points into one of VARIABLE_BLOCKS (the test
    mode picks a setting by the low byte of R20: what it reaches is no variable known in advance)."""
    if isinstance(node, ir.Reg):
        return in_variable_block(state.get(node.index))
    return isinstance(node, ir.Op) and any(walks_variable_block(arg, state) for arg in node.args)


def merge(a, b):
    """Kinds two paths agree on. A pointer to a variable in the work RAM on one and to a structure on the
    other points at that structure: a list's head is reached as the link field of a structure that is not
    there (check_zones starts its walk of hitter_list at 0x20F016, whose field 68, hit_list_next, is
    hitter_list), and the same register then walks the structures it links."""
    found = {}
    for index, kind in a.items():
        other = b.get(index)
        if other == kind:
            found[index] = kind
        elif other is not None and kind[:2] == other[:2] and kind[0] in STRUCTS:
            found[index] = kind[:2]    # one structure, of two families (or of one and of none): of none
        elif other is not None and kind[0] == other[0] and kind[0] in RUNS and kind[0] in STRUCTS \
                and (kind[1] - other[1]) % STRUCTS[kind[0]] == 0:
            # records laid one after another: past the end of one is the start of the next (time_digits_draw's
            # digit_record, the next digit's record once it has walked through one)
            found[index] = (kind[0], kind[1] % STRUCTS[kind[0]])
        elif other is not None and {kind[0], other[0]} & {"global"}:
            pointer, structure = (kind, other) if kind[0] == "global" else (other, kind)
            if structure[0] in STRUCTS and structure[1] == 0 and in_work_ram(pointer[1]):
                found[index] = structure
        elif other is not None and all(rom_records_kind(either) or either == ("rom", 0) for either in (kind, other)):
            found[index] = ("rom", 0)    # into the program ROM either way: two kinds of record, or one and other data
        elif other is not None and HALF_KINDS and {kind[0], other[0]} - HALF_KINDS == {"io"}:
            # (a value of a memory of a byte for each halfword on one, the bus on the other: the bus, as the network
            # check's R12 reaches the link board's memory)
            found[index] = ("io", 0)
    return found


def gather(a, b):
    """What two callers (or returns) say together: CONFLICT where they know different things. One that
    does not know leaves what the other knows about a structure (a guess that only names fields), but not
    about a variable's address, which the C would put in place of the register: that has to be certain."""
    found = dict(a)
    for index, kind in b.items():
        old = found.get(index)
        if old is None or old == CONFLICT:
            if old is None:
                found[index] = kind
            continue
        if old == kind:
            continue
        if UNKNOWN in (old, kind):
            other = kind if old == UNKNOWN else old
            found[index] = CONFLICT if other[0] == "global" else other
        elif old[:2] == kind[:2] and old[0] in STRUCTS:
            found[index] = old[:2]    # one structure, of two families: of none
        elif HALF_KINDS and {old[0], kind[0]} - HALF_KINDS == {"io"}:
            found[index] = ("io", 0)    # (a value of a memory of a byte for each halfword, and the bus: the bus)
        else:
            found[index] = CONFLICT
    return found


def outward(kind):
    """What a function tells its callees and callers about a register: a pointer into the ROM, or an offset,
    stays inside the function (a constant that happens to be a ROM address is not news to anyone)."""
    return UNKNOWN if kind[0] == "rom" or kind == OFFSET or kind[0] in ("const", RING_OFFSET) else kind


def held_constant(node, state):
    """A constant 'node' is or a register holds (CONSTANTS), as a Const; else 'node'."""
    if CONSTANTS and isinstance(node, ir.Reg) and state is not None:
        kind = state.get(node.index)
        if kind is not None and kind[0] == "const":
            return ir.Const(kind[1], node.bits)
    return node


def known(kinds):
    return {index: kind for index, kind in kinds.items() if kind not in (CONFLICT, UNKNOWN)}


def signed(offset):
    offset &= (1 << POINTER_BITS) - 1
    return offset - (1 << POINTER_BITS) if offset >= 1 << (POINTER_BITS - 1) else offset


def low_zeros(node, zeros):
    """How many low bits of 'node' are known to be zero ('zeros': the same for registers)."""
    if isinstance(node, ir.Const):
        value = node.value
        return (value & -value).bit_length() - 1 if value else node.bits
    if isinstance(node, ir.Reg):
        return zeros.get(node.index, 0)
    if not isinstance(node, ir.Op):
        return 0
    name, args = node.name, node.args
    if name == "shl" and isinstance(args[1], ir.Const):
        return min(node.bits, low_zeros(args[0], zeros) + args[1].value)
    if name == "mul":
        return min(node.bits, low_zeros(args[0], zeros) + low_zeros(args[1], zeros))
    if name == "and":
        return max(low_zeros(args[0], zeros), low_zeros(args[1], zeros))
    if name == "add" and args[0] == args[1]:
        return min(node.bits, low_zeros(args[0], zeros) + 1)    # (x + x: twice x, "add.h R5, R5")
    if name in ("or", "xor", "add", "sub"):
        return min(low_zeros(args[0], zeros), low_zeros(args[1], zeros))
    if name in ("zext", "trunc", "fits"):
        return min(node.bits, low_zeros(args[0], zeros))
    return 0


def board_place(name, args, state, zeros):
    """(kind, how far its neighbour is) for a place of the board's (BOARD_PLACES) moved by an offset, or None: the same
    memory, or the one a fixed distance away (BOARD_NEIGHBOURS), when the offset is about that distance"""
    if not BOARD_PLACES:
        return None
    kinds = [kind_of(arg, state, zeros) if not isinstance(arg, ir.Const) else None for arg in args]
    if name == "sub":
        kinds[1] = None
    found = [kind[0] for kind in kinds if kind is not None and kind[0] in BOARD_PLACES]
    if len(found) != 1:
        return None
    kind, constant = found[0], args[1]
    if isinstance(constant, ir.Const) and kind in BOARD_NEIGHBOURS:
        distance, neighbour = BOARD_NEIGHBOURS[kind]
        moved = signed(constant.value if name == "add" else -constant.value)
        if abs(moved - distance) < abs(distance) // 2:
            return neighbour, distance
    return kind, 0


def kind_of(node, state, zeros):
    """The kind of the value 'node' computes, or None."""
    if isinstance(node, ir.Reg):
        return state.get(node.index)
    if isinstance(node, ir.Temp):
        return state.get(("temp", node.name))    # (an address an instruction works out and uses twice; the Z80's EX DE,HL)
    if isinstance(node, ir.Stack):
        return state.get(("stack", node.offset))    # (a pointer the function keeps on its stack meanwhile)
    if isinstance(node, ir.Const):
        value = node.value & ADDRESS_MASK
        found = BASE_KINDS.get(value) or player_constant(value)
        if found is None:
            instance = instance_of(value)
            if instance is not None:
                found = instance[1], instance[2]    # a place in a structure at a fixed address (INSTANCES)
                if instance[0] in INSTANCE_FAMILIES:
                    found += (INSTANCE_FAMILIES[instance[0]],)
        if found is None:
            found = next(((kind, 0) for start, end, kind, size in BOARD_ARRAY_PLACES
                          if start <= value < end and not (value - start) % size), None)
        if found is None and in_work_ram(value):
            found = ("global", value)
        if found is None and DATA_KEY is not None and node.value >= 1 << POINTER_BITS \
                and DATA_KEY(node.value) is not None:
            found = record_table(DATA_KEY(node.value)) or ("rom", 0)    # (a key of DATA_KEY's, wider than a pointer)
        if found is None and rom_address(value):
            found = record_table(data_key(value)) or ("rom", 0)
        if found is None and any(start <= value < end for start, end in DEVICE_AREAS):
            found = ("io", 0)
        return found
    if isinstance(node, ir.Load):
        if node.bits == POINTER_BITS:
            target = target_of(node.address, state, POINTER_BITS)
            return link_kind(target) if target is not None else None
        if RING_OFFSETS and node.bits == 16:
            # (a field that holds a byte offset of a record of a ring: memory.STATE_RING_OFFSETS)
            hit = access(node.address, state)
            if hit is not None and hit[0] in STRUCTS and (hit[0], hit[1]) in RING_OFFSETS:
                return RING_OFFSET, RING_OFFSETS[(hit[0], hit[1])]
        # (a narrower value symbols.txt says is a byte offset to a record: STRUCT@BASE, STRUCT@)
        target = target_of(node.address, state, node.bits)
        return link_kind(target) if target is not None and "@" in target else None
    if not isinstance(node, ir.Op):
        return None
    name, args = node.name, node.args
    if name.startswith("record_next:"):
        # (the record after a record of values closed by 0, the member the loader makes: memory.CLOSED_RECORD_NEXTS)
        found = kind_of(args[0], state, zeros)
        return (found[0], 0) if found is not None and len(found) == 2 and found[1] == 0 else None
    if name in ("zext", "fits") and isinstance(args[0], (ir.Load, ir.Reg, ir.Op)):
        # (a byte offset to a record, read or held in a register and known to fit: still that offset)
        found = kind_of(args[0], state, zeros)
        if found is not None and found[0] in ("to", "rel", RING_OFFSET):
            return found
    if TYPED_LINKS and name in ("zext", "fits") and node.bits == POINTER_BITS and args[0].bits == 16:
        link = args[0]
        while isinstance(link, ir.Op) and link.name in ("zext", "fits"):
            link = link.args[0]
        if isinstance(link, ir.Load) and link.bits == 16:
            target = target_of(link.address, state, 16)
            return link_kind(target) if target is not None else None
        return pointer_half(link, state, zeros)
    if name in ("zext", "fits"):
        found = kind_of(args[0], state, zeros)
        if records_kind(found):
            return found    # (a pointer to a record in the ROM's first 64 KB, known to fit 16 bits)
    if RING_OFFSETS and name in ("and", "or", "add"):
        found = ring_offset_kind(node, state, zeros)
        if found is not None:
            return found
    if PAGED and name in ("and", "or", "shl"):
        found = page_parts(node, state, zeros)
        if found is not None:
            return found[0], found[1]
    if RINGS and name == "and" and node.bits == POINTER_BITS:
        # (a pointer into a ring masked with its high half kept: still into the ring, as far into its record;
        # emit.ring_value checks what the mask does)
        for pointer, mask in (args, tuple(reversed(args))):
            kept = mask.args if isinstance(mask, ir.Op) and mask.name == "or" else (mask,)
            if any(isinstance(part, ir.Const) and part.value & 0xFFFF0000 == 0xFFFF0000 for part in kept):
                inner = kind_of(pointer, state, zeros)
                if inner is not None and inner[0] in RINGS:
                    return inner[:2]
    if CONSTANTS and name == "add":
        args = tuple(held_constant(arg, state) for arg in args)
    if name == "add" and VALUE_ARRAY_PLACES:
        from decompiler import state_arrays    # (an array of values of the state's, by a number of its values)
        found = state_arrays.indexed_kind(args, zeros)
        if found is not None:
            return found
    if name == "add" and node.bits == POINTER_BITS and RECORD_ARRAY_READS and isinstance(args[1], ir.Const):
        # a pointer to a record moved past its end where records of another kind follow it (RECORD_ARRAYS), with
        # the native records on: into those, not the next record of its kind (road_palettes + 4 is
        # road_palettes->fades, a palette_fade_list, not the next road_palette_record)
        inner = kind_of(args[0], state, zeros)
        if inner is not None and inner[0] in STRUCTS and (inner[0], STRUCTS[inner[0]]) in RECORD_ARRAYS \
                and inner[1] + args[1].value >= STRUCTS[inner[0]]:
            _name, records = RECORD_ARRAYS[(inner[0], STRUCTS[inner[0]])]
            return records, (inner[1] + args[1].value - STRUCTS[inner[0]]) % STRUCTS[records]
    if name == "add" and node.bits == POINTER_BITS and not all(isinstance(arg, ir.Const) for arg in args):
        # a record of the program ROM picked by its number (a pointer, or a table of records, plus the number
        # times the size of a record), or past the one a pointer is in: another record of the same kind
        found = indexed_access(ir.op("add", args, node.bits) if CONSTANTS else node, state, in_fields=False)
        if found is not None:
            return (found[0], found[1]) + ((found[4],) if found[4] is not None else ())
    if name in ("add", "sub"):
        # a pointer into the ROM moved by an offset: something that cannot be an address itself (below
        # 0x10000), so that a RAM pointer plus a displacement that happens to be a ROM address stays unknown.
        # A pointer to a record moved by something other than whole records points into the ROM, no more
        kinds = [kind_of(arg, state, zeros) if not isinstance(arg, ir.Const) or name == "add" else None
                 for arg in args]
        # (a byte offset to a record, read where it leads nowhere symbols.txt says: an offset like any other)
        kinds = [OFFSET if kind is not None and kind[0] in ("to", "rel", RING_OFFSET) else kind for kind in kinds]
        if not any(isinstance(arg, ir.Const) for arg in args):
            kinds = [("rom", 0) if rom_records_kind(kind) else kind for kind in kinds]
        elif name == "add":
            # (a table of records, by its address, plus something other than a number of records)
            kinds = [("rom", 0) if isinstance(arg, ir.Const) and rom_records_kind(kind) else kind
                     for kind, arg in zip(kinds, args)]
        moved = board_place(name, args, state, zeros)
        if moved is not None:
            return moved[0], 0
        for region in ("rom", "io"):
            # (a device's place moved by an offset: still that device, the bus's; a constant added to a
            # device's place is a displacement, whatever address it looks like: the link board's 1002[R12])
            if kinds.count((region, 0)) == 1 and all(kind in ((region, 0), OFFSET) or (kind is None and offset_sized(arg, state))
                                                      or region == "io" and isinstance(arg, ir.Const)
                                                      for kind, arg in zip(kinds, args)):
                return region, 0
    if name in ("add", "sub") and isinstance(args[1], ir.Const):
        delta = args[1].value if name == "add" else -args[1].value
        inner = kind_of(args[0], state, zeros)
        if inner is not None and inner[0] == "global":
            value = (inner[1] + delta) & ADDRESS_MASK
            return ("global", value) if in_work_ram(value) else None
        if inner is not None and inner[0] in STRUCTS:
            offset = signed(inner[1] + delta)
            if 0 <= offset < STRUCTS[inner[0]]:
                for start, size, nested in NESTED.get(inner[0], ()):
                    if start <= offset < start + size:
                        return nested, offset - start
                return (inner[0], offset) + tuple(inner[2:])
            if BOARD_PLACE_MOVES and any(kind == inner[0] for _start, _end, kind, _size in BOARD_ARRAY_PLACES):
                PLACE_MOVES_USED.add(inner[0])
                return inner[0], offset % STRUCTS[inner[0]]    # (another value of the board's array)
            found = below(inner[0], offset)
            if found is not None:
                return found
            if inner[0] in RUNS or (inner[0] in ARRAYS and offset >= 0):
                return inner[0], offset % STRUCTS[inner[0]]    # into the next (or the one before) of the array
            return None
    if name == "add" and isinstance(args[0], ir.Const) and args[0].value & ADDRESS_MASK == VARIABLES \
            and isinstance(args[1], ir.Load) and args[1].bits == 32:
        # the variables' base (R25) plus an offset read from a table symbols.txt says leads to a structure
        # (player_block_offsets: 0x400, 0x600, 0x800)
        target = target_of(args[1].address, state, 32)
        if target is not None and link_kind(target)[0] in STRUCTS:
            return link_kind(target)
    if name == "add" and isinstance(args[0], ir.Const):
        # a player's block, or a place in it: the first one's plus a multiple of the block size
        found = player_constant(args[0].value & ADDRESS_MASK)
        if found is not None and found[0] == "player" and args[0].value & ADDRESS_MASK < PLAYERS[0] + PLAYERS[1] \
                and low_zeros(args[1], zeros) >= PLAYERS[1].bit_length() - 1:
            return found
        return None
    if name == "or" and DEVICE_AREAS:
        # a device's base put together with a place in it (a palette's 0x600000 | the screen's bit | the
        # colour's place): that device
        def constants(part):
            if isinstance(part, ir.Const):
                return [part.value & ADDRESS_MASK]
            if isinstance(part, ir.Op) and part.name == "or":
                return [value for arg in part.args for value in constants(arg)]
            return []
        if any(any(start <= value < end for start, end in DEVICE_AREAS) for value in constants(node)):
            return "io", 0
        # (or a pointer into a device with its low byte replaced: the input test's other port of the chip)
        for part in args:
            if isinstance(part, ir.Op) and part.name == "and" and isinstance(part.args[1], ir.Const) \
                    and part.args[1].value & 0xFFFF00 == 0xFFFF00:
                kept = kind_of(part.args[0], state, zeros)
                if kept is not None and kept[0] == "io":
                    return "io", 0
    if name == "or" and PAGE_LINKS:
        kept, low = args
        page = isinstance(kept, ir.Const) and (kept.value & 0xFFFF) == 0 and in_work_ram(kept.value)
        masked = isinstance(kept, ir.Op) and kept.name == "and" and isinstance(kept.args[1], ir.Const) \
            and kept.args[1].value == 0xFFFF0000
        if page or masked:
            # a link read from a field or variable that holds one: what it links, whatever the register
            # held before (the player's object read into the player register)
            link = low
            while isinstance(link, ir.Op) and link.name in ("zext", "fits"):
                link = link.args[0]
            if isinstance(link, ir.Load) and link.bits == 16:
                target = target_of(link.address, state, 16)
                if target is not None:
                    return link_kind(target)
            if TYPED_LINKS:
                return pointer_half(link, state, zeros)
        high = kept.args[0] if masked else None
        if isinstance(high, ir.Op) and high.name == "add" and isinstance(high.args[1], ir.Const):
            high = high.args[0]    # (the high half of the pointer moved on: ring_value checks it does not carry)
        if masked and isinstance(high, ir.Reg) and RINGS:
            inner = state.get(high.index)
            if inner is not None and inner[0] in RINGS:
                moved = ring_low(low, high.index)
                if moved is not None:
                    return inner[0], (inner[1] + moved) % STRUCTS[inner[0]]
        if masked and isinstance(kept.args[0], ir.Reg) and not TYPED_LINKS:
            inner = state.get(kept.args[0].index)
            if inner is not None and inner[0] in PAGE_LINK_KINDS:
                return PAGE_LINK_KINDS[inner[0]]
            if inner is not None and inner[0] in STRUCTS:
                return inner[0], 0
            if inner == ("rom", 0):
                return inner    # a pointer into the ROM moved within its page
    return None


def ring_offset_kind(node, state, zeros):
    """memory.STATE_RING_OFFSETS: the kind of 'node' where it is a byte offset of a record of a ring of RING_OFFSETS',
    a value masked within the ring's bytes whose low bits show it whole records ((RING_OFFSET, element)), or the
    ring's start in the structure a pointer points at plus one, added or in the pointer's 64 KB page ((p &
    0xFFFF0000) | (uint16_t)(p + offset), there from the ring's own start only: its place keeps it from wrapping,
    decompile.py checks): a pointer to the record, (element, 0). None for any other."""
    if node.name == "and" and isinstance(node.args[1], ir.Const):
        here, top = low_zeros(node, zeros), upper_bound(node)
        for element in sorted(set(RING_OFFSETS.values())):
            size, count = STRUCTS[element], RINGS[element][2]
            if here >= size.bit_length() - 1 and top - top % size <= (count - 1) * size:
                return RING_OFFSET, element
        return None
    if node.bits != POINTER_BITS:
        return None
    if node.name == "or":
        for high, low in (node.args, tuple(reversed(node.args))):
            if isinstance(high, ir.Op) and high.name == "and" and high.args[1] == ir.Const(0xFFFF0000, 32):
                offset = page_low(low, high.args[0])
                if offset is not None:
                    return ring_place([high.args[0], offset], state, zeros, True)
        return None
    return ring_place([node], state, zeros, False) if node.name == "add" else None


def page_low(low, base):
    """The offset where 'low' is the low half of 'base' plus it, worked out in 16 bits ((uint16_t)(base + offset),
    or the sum of base's low half and it); else None."""
    while isinstance(low, ir.Op) and low.name in ("zext", "fits"):
        low = low.args[0]
    if not (isinstance(low, ir.Op) and low.bits == 16):
        return None
    if low.name == "trunc" and isinstance(low.args[0], ir.Op) and low.args[0].name == "add" \
            and low.args[0].args[0] == base:
        return low.args[0].args[1]
    if low.name == "add" and isinstance(low.args[0], ir.Op) and low.args[0].name == "trunc" \
            and low.args[0].args[0] == base:
        return low.args[1]
    return None


def ring_place(terms, state, zeros, paged):
    """(element, 0) where 'terms' add up to a pointer into the structure that holds a ring of RING_OFFSETS', the
    ring's start and whole records more (from the start itself where 'paged'), and a byte offset of a record of the
    ring (its kind RING_OFFSET); else None."""
    flat, pending = [], list(terms)
    while pending:
        term = pending.pop()
        if isinstance(term, ir.Op) and term.name == "add" and term.bits == POINTER_BITS:
            pending.extend(term.args)
        else:
            flat.append(term)
    constant = sum(term.value for term in flat if isinstance(term, ir.Const))
    others = [term for term in flat if not isinstance(term, ir.Const)]
    if len(others) != 2:
        return None
    kinds = []
    for term in others:
        bare = term
        while isinstance(bare, ir.Op) and bare.name in ("zext", "fits", "trunc"):
            bare = bare.args[0]
        kinds.append(kind_of(term, state, zeros) or kind_of(bare, state, zeros))
    for pointer, number in (kinds, tuple(reversed(kinds))):
        if pointer is None or number is None or number[0] != RING_OFFSET or pointer[0] not in STRUCTS:
            continue
        owner, start, _count = RINGS[number[1]]
        place = signed(pointer[1] + constant - start)
        if pointer[0] == owner and place % STRUCTS[number[1]] == 0 and not (paged and place):
            return number[1], 0
    return None


def ring_low(node, index):
    """The bytes a ring's pointer in register 'index' moves by where 'node' is the low half the code puts in its
    place: the register's own, masked (0), or plus a constant (that constant); None for any other."""
    while isinstance(node, ir.Op) and node.name in ("zext", "fits", "trunc"):
        node = node.args[0]
    if isinstance(node, ir.Reg):
        return 0 if node.index == index else None
    if not isinstance(node, ir.Op) or len(node.args) != 2:
        return None
    if node.name == "and":
        found = [ring_low(arg, index) for arg in node.args]
        own = [moved for moved in found if moved is not None]
        return own[0] if len(own) == 1 else None
    if node.name == "add" and isinstance(node.args[1], ir.Const):
        moved = ring_low(node.args[0], index)
        return moved + node.args[1].value if moved is not None else None
    return None


def pointer_half(low, state, zeros):
    """The kind of the pointer 'low' is the low half of ((uint16_t)xix of one in the registers' own page), or None
    (TYPED_LINKS): a structure's only, as a variable's address has to be certain."""
    if not (isinstance(low, ir.Op) and low.name == "trunc" and low.bits == 16):
        return None
    found = kind_of(low.args[0], state, zeros) if low.args[0].bits == POINTER_BITS else None
    return found if found is not None and found[0] in STRUCTS and not records_kind(found) else None


def values_after(node, state):
    """The kind of a pointer to a record moved on to an array of values or records of the record's (RECORD_VALUES),
    where 'node' is the register that points at or into the record plus a constant; None for any other value."""
    if not RECORD_VALUES or not isinstance(node, ir.Op) or node.name != "add" or node.bits != POINTER_BITS \
            or not isinstance(node.args[0], ir.Reg) or not isinstance(node.args[1], ir.Const):
        return None
    held = state.get(node.args[0].index)
    found = RECORD_VALUES.get((held[0], held[1] + node.args[1].value)) if held is not None and len(held) == 2 else None
    return (found[1], 0) if found is not None else None


# whether a halfword or byte sign-extended (the 68000's index register as a word, (d8,An,Dn.w)) is a displacement as a
# constant either way is: off by default; the 68000's (m68000/emit.py, the profile's SIGNED_OFFSETS)
SIGNED_OFFSETS = False
# whether a table of records read with the CPU's signed byte index (the 6809's "LDA A,X" after ASLA) takes the record by
# its number, name[(int8_t)(x << 1) / 2].field (signed_scaled, signed_field_part), not the bytes from the table's
# start; the Konami driver's
SIGNED_RECORD_INDEXES = False
# whether a byte of a structure's common view that no common field names but a family's view does is written
# per_kind_XX (each kind uses it its own way) rather than unk_XX; the Konami driver's
GAP_NAMES_BY_FAMILY = False


def offset_sized(node, state=None):
    """True for a value that is surely below 0x10000: a constant, a byte or halfword (read, extended or
    cut), one masked to 16 bits, a register that holds one (OFFSET), or such a value times a small
    constant."""
    if isinstance(node, ir.Const):
        return node.value < 0x10000 or node.value >= 0xFFFF0000    # a small displacement either way
    if isinstance(node, ir.Reg):
        kind = state.get(node.index) if state is not None else None
        return kind == OFFSET or (kind is not None and kind[0] in ("const", RING_OFFSET))
    if isinstance(node, ir.Load):
        return node.bits <= 16
    if not isinstance(node, ir.Op):
        return False
    name, args = node.name, node.args
    if name in ("zext", "fits", "trunc"):
        return (args[0].bits if name == "zext" else node.bits) <= 16 or offset_sized(args[0], state)
    if SIGNED_OFFSETS and name == "sext" and isinstance(args[1], ir.Const) and args[1].value <= 16:
        return True    # (-0x8000 to 0x7FFF: a few bytes either way)
    if name == "and":
        return any(isinstance(arg, ir.Const) and arg.value < 0x10000 for arg in args)
    if name in ("mul", "shl") and isinstance(args[1], ir.Const) and args[1].value <= (8 if name == "mul" else 3):
        return offset_sized(args[0], state)
    if name == "or":
        return all(offset_sized(arg, state) for arg in args)
    if name in ("shr", "sar") and isinstance(args[1], ir.Const):
        return args[1].value >= 16 or offset_sized(args[0], state)
    if name in ("add", "sub"):
        return all(offset_sized(arg, state) for arg in args)    # an offset into a record or a table, either way
    return node.bits <= 16


def rom_address(value):
    """An address in the program ROM that can be data (the vectors and the first code are below 0x1000)."""
    return ROM_DATA[0] <= value < ROM_DATA[1]


def constant_base(address, mask=None):
    """The constant of "constant + rest", or of a constant address (cut to ADDRESS_MASK, or to 'mask')."""
    mask = ADDRESS_MASK if mask is None else mask
    if isinstance(address, ir.Const):
        return address.value & mask
    if isinstance(address, ir.Op) and address.name == "add":
        for arg in address.args:
            if isinstance(arg, ir.Const):
                return arg.value & mask
    return None


def target_of(address, state, bits):
    """What a value of 'bits' read at 'address' points at (TARGETS, SCOPED_TARGETS: STRUCT, STRUCT.FAMILY
    or a region), or None."""
    hit = access(address, state)
    if hit is not None and hit[0] in REGIONS:
        hit = None    # a table in the ROM: what symbols.txt says its elements lead to, by its address
    if hit is not None and hit[0] != "global":
        key = (hit[0], hit[1])
        scoped = SCOPED_TARGETS.get((hit[0], hit[4], hit[1])) if hit[4] is not None else None
        if scoped is not None:
            return scoped[0] if scoped[1] == bits else None    # the family's own use of the field
    else:
        base = constant_base(hit[1] if hit is not None else address)
        if base is not None and DATA_KEY is not None:
            # (a table of the program's data, by the key its lines are under; a key of DATA_KEY's is wider than a
            # pointer, and not cut)
            wide = constant_base(hit[1] if hit is not None else address, 0xFFFFFFFF)
            if wide >= 1 << POINTER_BITS and DATA_KEY(wide) is not None:
                base = DATA_KEY(wide)
            elif rom_address(base):
                base = data_key(base)
        key = ("global", base) if base is not None else None
        scoped = SCOPED_TARGETS.get(("global", GLOBAL_FAMILY, base)) if GLOBAL_FAMILY is not None else None
        if scoped is not None:
            return scoped[0] if scoped[1] == bits else None    # the family's own use of the variable
    found = TARGETS.get(key) if key is not None else None
    return found[0] if found is not None and found[1] == bits else None


def records_after_access(address, state):
    """access()'s answer for a constant read past a record whose records of another structure follow it
    (RECORD_ARRAYS), from the record's start, with RECORD_ARRAY_READS on: a field of one of those records, reached
    through the record's member for them (frames->pieces[0].sprite; the note's eighth element says so, for emit's
    field_access and pointer_locals); None for any other access."""
    if not RECORD_ARRAY_READS or not isinstance(address, ir.Op) or address.name != "add" \
            or not isinstance(address.args[1], ir.Const) or not isinstance(address.args[0], ir.Reg):
        return None
    kind = state.get(address.args[0].index)
    if kind is None or kind[0] not in STRUCTS or kind[1] != 0 or (kind[0], STRUCTS[kind[0]]) not in RECORD_ARRAYS:
        return None
    offset = address.args[1].value
    if offset < STRUCTS[kind[0]] or offset >= 0x80000000:
        return None
    name, records = RECORD_ARRAYS[(kind[0], STRUCTS[kind[0]])]
    record, inside = divmod(offset - STRUCTS[kind[0]], STRUCTS[records])
    found = in_field_array(records, inside, address.args[0], 0, None)
    if found[1] != inside:
        return None
    return found[:5] + (ir.Const(record, 32), None, (kind[0], name))


def outside_loads(address, registers):
    """True if 'address' adds one of 'registers' itself, not only what is read through it"""
    if isinstance(address, ir.Reg):
        return address.index in registers
    if isinstance(address, ir.Op):
        return any(outside_loads(arg, registers) for arg in address.args)
    return False


def access(address, state, zeros=None):
    """(struct, offset of the field, base register, how far into the struct the base points, the family of
    the structure or None) for a memory access at 'address', or None. Through a pointer to a variable:
    ("global", the address with the variable's address in place of the register)."""
    globals_ = {index: kind[1] for index, kind in state.items() if kind[0] == "global"}
    if globals_:
        def change(node):
            if isinstance(node, ir.Reg) and node.index in globals_:
                return ir.Const(globals_[node.index])
            return None
        rebuilt = ir.rebuild(address, change)
        if rebuilt != address:
            folded = ir.rebuild(rebuilt, fold)
            if DOUBLE_LINKS and not outside_loads(address, globals_):
                # the variable holds an address, and the access is through that one ("STA [,Y]", Y the variable's)
                others = {index: kind for index, kind in state.items() if index not in globals_}
                through = access(address, others, zeros) or access(folded, others, zeros)
                if through is not None:
                    return through
            return ("global", folded)
    found = records_after_access(address, state)
    if found is not None:
        return found
    # a record by its number, or an element of a field that is an array, before "into the ROM, no more": a
    # table of records plus a row and a column is both
    found = indexed_access(address, state, zeros=zeros)
    if found is not None:
        return found
    whole = kind_of(address, state, {})
    if whole is not None and whole[0] in REGIONS:
        return whole[0], 0, address, 0, None
    if PAGED:
        found = page_parts(address, state, {})
        if found is not None:
            return found[0], found[1], found[2], 0, None
    if isinstance(address, (ir.Reg, ir.Temp, ir.Stack)):
        # (a temporary: an address an instruction works out and uses twice, "add.h #20, [8C[R20]]"; a stack
        # slot: a pointer the function kept there)
        kind = state.get(address.index) if isinstance(address, ir.Reg) else state.get(("temp", address.name)) \
            if isinstance(address, ir.Temp) else state.get(("stack", address.offset))
        if kind is None or kind[0] not in STRUCTS:
            return None
        return in_field_array(kind[0], kind[1], address, kind[1], family_of(kind))
    if isinstance(address, ir.Const):
        found = instance_of(address.value & ADDRESS_MASK)
        return (found[1], found[2], ir.Const(found[0], POINTER_BITS), 0,
                LOCAL_INSTANCES.get(found[0]) or INSTANCE_FAMILIES.get(found[0])) \
            if found is not None else None
    if BYTES_BY_NUMBER and isinstance(address, ir.Op) and address.name == "add" \
            and not any(isinstance(arg, ir.Const) for arg in address.args):
        kinds = [kind_of(arg, state, {}) for arg in address.args]
        if kinds[1] is None and kinds[0] is not None and kinds[0][0] in RUNS and STRUCTS.get(kinds[0][0]) == 1:
            return kinds[0][0], 0, address, 0, None
    base, displacement = address, 0
    if isinstance(address, ir.Op) and address.name in ("add", "sub") and isinstance(address.args[1], ir.Const):
        base = address.args[0]
        displacement = address.args[1].value if address.name == "add" else -address.args[1].value
    while isinstance(base, ir.Op) and base.name in ("zext", "fits") and records_kind(kind_of(base.args[0], state, {})):
        base = base.args[0]    # (a pointer to a record in the ROM's first 64 KB, known to fit 16 bits: the pointer)
    while WIDENED_BASES and isinstance(base, ir.Op) and base.name == "zext" and isinstance(base.args[0], ir.Op) \
            and base.args[0].name == "fits":
        base = base.args[0].args[0]    # (a pointer known to fit 16 bits, widened again: still that pointer)
    if isinstance(base, ir.Reg):
        kind = state.get(base.index)
    elif isinstance(base, ir.Temp):
        kind = state.get(("temp", base.name))
    elif isinstance(base, ir.Stack):
        kind = state.get(("stack", base.offset))
    elif isinstance(base, ir.Op) and (base.name == "or" or base.name == "add" and isinstance(base.args[0], ir.Const)):
        kind = kind_of(base, state, {})
    elif isinstance(base, ir.Load):
        kind = kind_of(base, state, {})    # a pointer read where it is used (22[4[R20]])
    elif WIDENED_BASES and TYPED_LINKS and isinstance(base, ir.Op) and base.name == "zext" \
            and base.args[0].bits == 16 and isinstance(stripped(base), ir.Load):
        kind = kind_of(base, state, {})    # a 16-bit link read where it is used, widened (SUB XIY,XIY; LD IY,(XIZ+8))
    else:
        kind = None
    if kind is None or kind[0] in ("global", "const", "to", "rel", RING_OFFSET) or kind[0] in REGIONS or kind == OFFSET:
        return None
    offset = signed(kind[1] + displacement)
    if kind[0] in HALF_KINDS and not 0 <= offset < STRUCTS[kind[0]]:
        return "io", 0, address, 0, None    # (off a value of a memory of a byte for each halfword: the bus)
    if 0 <= offset < STRUCTS[kind[0]]:
        return in_field_array(kind[0], offset, base, kind[1], family_of(kind))
    found = below(kind[0], offset)
    if found is not None:
        # the base points that far past the start of the structure below (screen - 0x8000u: its objects' area)
        return found[0], found[1], base, found[1] - (offset - kind[1]), None
    if kind[0] in RUNS:
        # past the record the pointer is in, of records laid one after another: a field of the next one, or
        # of one before (PROJECTED_SEGMENT(view_record)[1].y)
        record, inside = divmod(offset, STRUCTS[kind[0]])
        return kind[0], inside, base, kind[1], family_of(kind), ir.Const(record & 0xFFFFFFFF, 32)
    return None


def arrays_of(struct, family):
    """(start, bits, count) of the fields of 'struct' that are arrays (FIELD_ARRAYS), and of the family's own
    (SCOPED_ARRAYS)."""
    for (array_struct, start), (bits, count) in FIELD_ARRAYS.items():
        if array_struct == struct:
            yield start, bits, count
    if family is not None:
        for (array_struct, array_family, start), (bits, count) in SCOPED_ARRAYS.items():
            if array_struct == struct and array_family == family:
                yield start, bits, count


def array_holding(struct, offset):
    """(field offset, element bits) of the field of 'struct' that is an array of a known count whose elements
    hold 'offset', or None: Layouts.lookup finds an array by its first element only."""
    for start, bits, count in arrays_of(struct, None):
        if count and start <= offset < start + bits // 8 * count:
            return start, bits
    return None


def in_field_array(struct, offset, base, base_offset, family):
    """access()'s answer for a field at 'offset' of 'struct': past the start of a field that is an array
    (FIELD_ARRAYS, the family's SCOPED_ARRAYS), that array's element (a pointer moved into it reads name[1],
    not a field at its place)."""
    for start, bits, count in arrays_of(struct, family):
        width = bits // 8
        if start < offset and (offset - start) % width == 0 and (count is None or offset - start < count * width):
            return struct, start, base, base_offset, family, None, ir.Const((offset - start) // width, 32)
    return struct, offset, base, base_offset, family


def array_access(kind, pointer, constant, rest, zeros=None, whole_records=True):
    """(struct, field offset, pointer, how far into its record the pointer points, family, record number or None,
    element number) for an access to an element of a field that is an array (FIELD_ARRAYS): the pointer's
    record (or the one so many records on) plus the field's offset plus the element's; None otherwise. The
    terms 'rest' are a record's number times its size and an element's number times the element's; without
    'whole_records' (a structure the work RAM or the board has one of there), an element's number only, or
    the sum of several (an array by checkpoint and player: checkpoint_orders[checkpoint * 8 + player]),
    and the displacement may be the element's before the array's start, where the code counts from 1
    (route_branches[forks_reached - 1], with no array where it points)."""
    for before in (False, True):
        found = array_element(kind, pointer, constant, rest, zeros, whole_records, before)
        if found is not None:
            return found
    return None


def member_array_element(kind, pointer, constant, rest, zeros, whole_records, before):
    """array_element() for an array field of a structure that is a member of kind[0] (MEMBERS): the outer
    pointer and its structure are kept, and the member's path is named by emit.py from the returned offset."""
    offset = kind[1] + constant
    members = MEMBERS.get(kind[0])
    if not members:
        return None
    family = family_of(kind)
    for member_start, (member_name, inner, member_count) in members.items():
        inner_size = STRUCTS.get(inner)
        if not inner_size:
            continue
        member_count = 1 if member_count is None else int(member_count)
        if not member_start <= offset < member_start + inner_size * member_count:
            continue
        member_number = (offset - member_start) // inner_size
        inner_offset = (offset - member_start) % inner_size
        if member_number >= member_count:
            continue
        for start, bits, count in arrays_of(inner, None):
            width = bits // 8
            array_start = member_start + member_number * inner_size + start
            within = offset - array_start
            limit = count * width if count is not None else (inner_size - start if member_count > 1 else None)
            if before:
                if whole_records or within != -width or not rest:
                    continue
            elif within < 0 or within % width or (limit is not None and within >= limit):
                continue
            element_terms = []
            for term in rest:
                # a term that counts member elements is a constant member choice, not an array index
                if scaled_count(term, inner_size, zeros) is not None:
                    break
                by_element = scaled_count(term, width, zeros)
                if by_element is None:
                    break
                element_terms.append(by_element)
            else:
                if before:
                    if len(element_terms) != 1:
                        continue
                    counted = ir.op("add", (element_terms[0], ir.Const(0xFFFFFFFF, 32)), 32)
                    number = ir.Const(0, 32) if isinstance(pointer, ir.Const) else None
                    return kind[0], array_start, pointer, kind[1], family, number, counted
                element = ir.Const(within // width, 32)
                if element_terms:
                    summed = element_terms[0]
                    for term in element_terms[1:]:
                        summed = ir.op("add", (summed, term), 32)
                    element = summed if not within else ir.op("add", (summed, element), 32)
                number = ir.Const(0, 32) if isinstance(pointer, ir.Const) else None
                return kind[0], array_start, pointer, kind[1], family, number, element
    return None


def array_element(kind, pointer, constant, rest, zeros, whole_records, before):
    """array_access(), with 'before' the element the displacement points one before the array's start."""
    size = STRUCTS[kind[0]]
    for start, bits, count in arrays_of(kind[0], family_of(kind)):
        width = bits // 8
        records, element_terms = [], []
        for term in rest:
            # (an array past the record's end takes no record number: what follows is the array)
            by_record = scaled_count(term, size, zeros) if count is not None and whole_records else None
            by_element = scaled_count(term, width, zeros)
            if by_record is not None and not records:
                records.append(by_record)
            elif by_element is not None and (not element_terms or not whole_records):
                element_terms.append(by_element)
            else:
                break
        else:
            offset = kind[1] + constant
            if before and count is not None and len(element_terms) == 1 and not records \
                    and 0 < start - offset < size and (start - offset) % width == 0:
                # so many elements before the array as one term of the number counts in, where the code counts
                # that term from more than 0: road_surface_update's page_table[(page_set - 3u) * 5u + scroll]
                counted = counted_from(element_terms[0], (start - offset) // width)
                if counted is not None:
                    return kind[0], start, pointer, kind[1], family_of(kind), None, counted
            record, inside = divmod(offset, size) if count is not None else (0, offset)
            if record and not whole_records:
                continue
            within = inside - start
            if before:
                if within != -width or not element_terms or whole_records:
                    continue
            elif within < 0 or within % width or (count is not None and within >= count * width):
                continue
            element = ir.Const(within // width, 32)
            if element_terms:
                summed = element_terms[0]
                for term in element_terms[1:]:
                    summed = ir.op("add", (summed, term), 32)
                element = summed if not within \
                    else ir.op("sub", (summed, ir.Const(1, 32)), 32) if before \
                    else ir.op("add", (summed, element), 32)
            if records:
                number = records[0] if not record else ir.op("add", (records[0], ir.Const(record & 0xFFFFFFFF, 32)), 32)
            else:
                number = ir.Const(record & 0xFFFFFFFF, 32) if record or isinstance(pointer, ir.Const) else None
            return kind[0], start, pointer, kind[1], family_of(kind), number, element
    return member_array_element(kind, pointer, constant, rest, zeros, whole_records, before)


def counted_from(element, behind):
    """'element' (an array's element number) with its term x * m counted from behind / m instead of 0, where
    the code works its address out from that many elements before the array: (x - behind / m) * m; None if
    no term counts in a step that 'behind' is a few of."""
    if isinstance(element, ir.Op) and element.name == "add":
        for position, term in enumerate(element.args):
            changed = counted_from(term, behind)
            if changed is not None:
                args = list(element.args)
                args[position] = changed
                return ir.op("add", tuple(args), element.bits)
        return None
    if isinstance(element, ir.Op) and element.name == "mul" and isinstance(element.args[1], ir.Const):
        step = element.args[1].value
        if 1 < step and behind % step == 0 and behind // step <= 16:
            counted = ir.op("sub", (element.args[0], ir.Const(behind // step, element.bits)), element.bits)
            return ir.op("mul", (counted, element.args[1]), element.bits)
    return None


def moved(pointer, distance):
    """'pointer' plus 'distance' bytes, as an IR expression."""
    if not distance:
        return pointer
    if distance < 0:
        return ir.op("sub", (pointer, ir.Const(-distance, POINTER_BITS)), POINTER_BITS)
    return ir.op("add", (pointer, ir.Const(distance, POINTER_BITS)), POINTER_BITS)


def nested_access(kind, pointer, constant, rest):
    """(struct, field offset, pointer, 0, None) for a field of a record in a run of records inside a
    structure (NESTED, a structure there more than once: the screen's ring of road segments), at a byte
    offset the code works out from its start ('rest'): ROAD_SEGMENT(screen + 0x2000u + offset)->half_width;
    None otherwise."""
    if not rest:
        return None
    offset = kind[1] + constant
    runs = NESTED.get(kind[0], ())
    for start, size, inner in runs:
        if start <= offset < start + size and inner in STRUCTS \
                and sum(1 for _, other_size, other in runs if other == inner and other_size == size) > 1:
            at = moved(pointer, start - kind[1])
            for term in rest:
                at = ir.op("add", (at, term), POINTER_BITS)
            return inner, offset - start, at, 0, None
    return None


def indexed_access(address, state, in_fields=True, zeros=None):
    """(struct, field offset, pointer, how far into its record the pointer points, family, index) for an
    access to a record of the program ROM by its number: a pointer to one (or a table of them) plus the
    number times the record's size, plus a displacement; or a displacement past the record the pointer is in
    (the next record's field). The index is an IR expression (a constant for the records after or before).
    With 'in_fields', an element of a field that is an array too (array_access). None for any other access,
    and for a field of the record the pointer is in (access() names those)."""
    terms, constant = [], 0

    def gather(node, sign):
        nonlocal constant
        if isinstance(node, ir.Const):
            constant += sign * node.value
        elif isinstance(node, ir.Op) and node.name == "add" and node.bits == POINTER_BITS:
            gather(node.args[0], sign)
            gather(node.args[1], sign)
        elif isinstance(node, ir.Op) and node.name == "sub" and node.bits == POINTER_BITS \
                and isinstance(node.args[1], ir.Const):
            gather(node.args[0], sign)
            constant -= sign * node.args[1].value
        else:
            terms.append(node)
    gather(address, 1)
    width = 1 << POINTER_BITS
    raw = constant    # (a key of DATA_KEY's is wider than a pointer: it is not cut)
    constant %= width
    if constant >= width // 2:
        constant -= width    # (a displacement back: the pointer's arithmetic wraps at its width)
    pointer = kind = None
    if terms == [address]:
        return None    # (nothing to take apart: an address of another width)
    kinds = [state.get(term.index) if isinstance(term, ir.Reg) else kind_of(term, state, {}) for term in terms]
    relative = [index for index, found in enumerate(kinds) if found is not None and found[0] == "rel"]
    if len(relative) == 1:
        # a byte offset read from a table, from the table's own start, plus a pointer to the table: what it
        # leads to, STRUCT(table + offset)
        bases = [index for index, found in enumerate(kinds) if index not in relative and records_kind(found)]
        if bases:
            offset_term, base_term = terms[relative[0]], terms[bases[0]]
            pointer = ir.op("add", (base_term, offset_term), POINTER_BITS)
            kind = (kinds[relative[0]][1], 0)
            terms = [pointer] + [term for term in terms if term is not offset_term and term is not base_term]
    for term, found in zip(terms, kinds) if pointer is None else ():
        if found is not None and found[0] == "to" and len(terms) == 1:
            # a byte offset from a table to a record in it plus the table's address (and a field's place):
            # that record's field, STRUCT(table_ADDRESS + offset)->field; [-1] the record before
            size = STRUCTS[found[2]]
            element, within = divmod(constant - found[1], size)
            if abs(element) > 1:
                continue
            named = ir.Const(found[3], POINTER_BITS)
            base = named if not found[4] else ir.op("add", (named, ir.Const(found[4], POINTER_BITS)), POINTER_BITS)
            at = ir.op("add", (base, term), POINTER_BITS)
            if not element:
                return found[2], within, at, 0, None
            return found[2], within, at, 0, None, ir.Const(element & 0xFFFFFFFF, 32)
        if records_kind(found):
            pointer, kind = term, found
            break
    if pointer is None:
        if in_fields and len(terms) <= 3:
            # an element of a field that is an array, in a structure of the work RAM or the board, by a
            # number the code works out (SCREEN(screen)->lap_times[player]) or a constant one; the same in
            # the structure below it (BELOW: OBJECT_AREA(screen - 0x8000u)->slots[slot]); a field of a
            # record in a run of them inside it, at an offset the code works out (nested_access)
            for term, found in zip(terms, kinds):
                if found is None or found[0] not in STRUCTS or records_kind(found):
                    continue
                rest = [other for other in terms if other is not term]
                at = found[1] + constant
                placed = below(found[0], at)
                if placed is not None:
                    here, pointer_here, constant_here = (placed[0], 0), moved(term, at - placed[1] - found[1]), placed[1]
                else:
                    here, pointer_here, constant_here = found, term, constant
                if any(True for _ in arrays_of(here[0], family_of(here))) or MEMBERS.get(here[0]):
                    hit = array_access(here, pointer_here, constant_here, rest, zeros, whole_records=False)
                    if hit is not None:
                        return hit
                hit = nested_access(here, pointer_here, constant_here, rest)
                if hit is not None:
                    return hit
        if any(found is not None and (found[0] in STRUCTS or found[0] == "global") for found in kinds):
            return None    # (a field of a structure a register points at: the constant is its offset, no table)
        mask = ADDRESS_MASK
        if DATA_KEY is not None and (rom_address(constant & ADDRESS_MASK) or raw >= width):
            # (and the record table by its key, which names it)
            constant, mask = data_key(raw if raw >= width else constant & ADDRESS_MASK), 0xFFFFFFFF
        table = record_table(constant & mask)
        if table is None and terms and RECORDS_BEFORE:
            table = record_before(constant & mask)
        if table is None and terms:
            table = instance_record(constant & mask)
        if table is None:
            return None
        pointer, kind, constant = ir.Const(constant - table[1] & mask, 32), (table[0], 0), table[1]
    rest = [term for term in terms if term is not pointer]
    if len(rest) > 1 and all(term == rest[0] for term in rest):
        rest = [ir.op("mul", (rest[0], ir.Const(len(rest), rest[0].bits)), rest[0].bits)]    # (i + i: twice i)
    if in_fields and len(rest) <= 2:
        found = array_access(kind, pointer, constant, rest, zeros)
        if found is not None:
            return found
    if len(rest) > 1:
        return None
    size = STRUCTS[kind[0]]
    # (the CPU's signed index only for a table at a fixed address, which is written name[i]: a pointer the code keeps
    # is written STRUCT(p + bytes), where the number of records would only be multiplied back)
    fixed = isinstance(pointer, ir.Const)
    split = signed_field_part(rest[0], size) if rest and fixed else None
    if split is not None:
        rest, constant = [split[0]], constant + split[1]    # (the field the c of (int8_t)((x << n) + c) reaches)
    count = scaled_count(rest[0], size, zeros) if rest else None
    if count is not None and not fixed and signed_scaled(rest[0], size) is not None:
        count = None
    if rest and count is None:
        signed_word = SIGNED_OFFSETS and isinstance(rest[0], ir.Op) and rest[0].name == "sext" \
            and isinstance(rest[0].args[1], ir.Const) and rest[0].args[1].value <= 16
        if REVERSED and (ELEMENT_READS and kind[0] in ROM_STRUCTS or signed_word):
            # (or a record of the RAM the pointer is moved to by a signed word, "(A4,D4.w)" on the players' records
            # with the player times 8: the record there, STRUCT(p + (int16_t)n)->field)
            # (a record of the program's data the pointer is moved to by a number of bytes no rule shows to be whole
            # records: the record that many bytes on, STRUCT(p + n)->field, as its copy is made from there)
            element, offset = divmod(kind[1] + constant, size)
            moved = ir.op("add", (pointer, rest[0]), POINTER_BITS)
            index = ir.Const(element & 0xFFFFFFFF, 32) if element else None
            return kind[0], offset, moved, kind[1], family_of(kind), index
        return None
    element, offset = divmod(kind[1] + constant, size)
    if count is None and element == 0 and not isinstance(pointer, ir.Const):
        return None
    if count is None:
        index = ir.Const(element & 0xFFFFFFFF, 32)
    elif element:
        index = ir.op("add", (count, ir.Const(element & 0xFFFFFFFF, 32)), 32)
    else:
        index = count
    return kind[0], offset, pointer, kind[1], family_of(kind), index


def table_element(address, zeros):
    """("table_index", table address, register, the power of two it is a multiple of) for "table + register"
    with a register whose low bits are known to be zero (stage x 2 kept in a register): emit.py reads it as
    the table's element (register / size) when the table's elements fit; None otherwise. The table can be
    added with 16-bit arithmetic in its 64 KB page ("page | (uint16_t)(low + register)", add.h)."""
    if isinstance(address, ir.Op) and address.name == "or" and len(address.args) == 2:
        for page, low in (address.args, tuple(reversed(address.args))):
            while isinstance(low, ir.Op) and low.name in ("zext", "fits", "trunc"):
                low = low.args[0]
            if isinstance(page, ir.Const) and page.value & 0xFFFF == 0 and isinstance(low, ir.Op) \
                    and low.name == "add" and low.bits <= 16:
                for table, register in (low.args, tuple(reversed(low.args))):
                    if isinstance(table, ir.Const):
                        found = table_element(ir.op("add", (ir.Const(page.value | table.value, POINTER_BITS),
                                                            register), POINTER_BITS), zeros)
                        if found is not None:
                            return found
        return None
    if not (isinstance(address, ir.Op) and address.name == "add" and address.bits == POINTER_BITS):
        return None
    for table, register in (address.args, tuple(reversed(address.args))):
        inner = register
        while isinstance(inner, ir.Op) and inner.name in ("zext", "fits", "trunc"):
            inner = inner.args[0]
        if isinstance(table, ir.Const) and rom_address(table.value & ADDRESS_MASK) and isinstance(inner, ir.Reg) \
                and low_zeros(register, zeros) > 0:
            return "table_index", table.value & ADDRESS_MASK, register, 1 << low_zeros(register, zeros)
    return None


def fold(node):
    """Constant additions in an address."""
    if isinstance(node, ir.Op) and node.name == "add":
        left, right = node.args
        if isinstance(left, ir.Const) and isinstance(right, ir.Const):
            return ir.folded((left.value + right.value) & 0xFFFFFFFF, node.bits, "add", (left, right))
        if isinstance(left, ir.Op) and left.name == "add" and isinstance(right, ir.Const) \
                and isinstance(left.args[0], ir.Const):
            return ir.op("add", (ir.folded((left.args[0].value + right.value) & 0xFFFFFFFF, 32, "add",
                                           (left.args[0], right)), left.args[1]), node.bits)
    return None


class Hits(dict):
    """id(access) -> what it reaches (access(): a field of a structure, a variable, a memory of the board),
    as Program.note() finds it; and, in 'moves', id(statement) -> (the kinds of the registers that point into
    a structure before the statement, the kind a SetReg leaves in its register): how far into its record
    each pointer is there, for the C of a pointer that walks its record (emit.py, walk_steps)."""

    def __init__(self):
        super().__init__()
        self.moves = {}
        self.held = {}       # with CONSTANTS: the constants the registers hold before each statement
        self.touched = []    # (struct, offset, bits, family or None) of every access to a field (own_fields)
        self.told = []       # with CONTEXT_STARTS: (function, the kinds of its registers) of every call, as it ends


STATE_PLACES = None    # (Layouts, memory.STATE_BLOCKS) with memory.STATE_INTERIOR_SETS: state_place's


def state_place(layouts, blocks, address):
    """(structure, offset) of the innermost structure holding 'address', a fixed address of the state in one of the
    records of 'blocks' (memory.STATE_BLOCKS) that is in a structure inside the record; None for any other."""
    for start, _member, struct, count in blocks:
        size = STRUCTS.get(struct, 0) if struct is not None else 0
        if not size or count is None or not start <= address < start + size * count:
            continue
        path, inner, offset = layouts.member_target(struct, (address - start) % size)
        return (inner, offset) if path else None
    return None


def pointing(state):
    """The kinds of the registers in 'state' that point into a structure (with STATE_PLACES, a fixed address of
    the state's inside a structure of one of its records too: state_place)."""
    found = {index: kind for index, kind in state.items() if isinstance(index, int) and kind[0] in STRUCTS}
    if STATE_PLACES is not None:
        for index, kind in state.items():
            if isinstance(index, int) and kind[0] == "global":
                place = state_place(*STATE_PLACES, kind[1])
                if place is not None:
                    found[index] = place
    return found


class Program:
    """The kinds of every function's registers, across calls."""

    def __init__(self, functions, flow, signatures, call_results, context, targets=None, hints=None, site_hints=None,
                 scoped_targets=None, families=None, global_families=None, instance_families=None):
        TARGETS.clear()
        TARGETS.update(targets or {})
        SCOPED_TARGETS.clear()
        SCOPED_TARGETS.update(scoped_targets or {})
        self.families = families or {}       # entry -> the family of the object the function runs on (by its name)
        self.global_families = global_families or {}    # entry -> the family of its own names of the work RAM
        self.instance_families = instance_families or {}    # entry -> {address of a structure: its family there}
        self.hints = hints or {}             # entry -> {register: kind}: what symbols.txt says a parameter is
        self.site_hints = site_hints or {}   # (instruction address, register) -> kind: what symbols.txt says a
                                             # local variable written there is; "tN", "pN" or "sN" in the register's
                                             # place, one of a temporary or a stack slot
        self.functions = functions
        self.flow = flow
        self.signatures = signatures
        self.call_results = call_results     # entry -> {id(call statement): registers it hands back}
        self.context = set(context)
        self.entry_kinds = {}                # entry -> kinds every caller agrees on
        self.exit_kinds = {}                 # entry -> kinds of what it hands back, at every return
        self.changed = set()

    # ---- across functions ----

    def run(self):
        pending = set(self.functions)
        for _ in range(ROUNDS):
            if not pending:
                break
            self.changed = set()
            for entry in sorted(pending):
                self.analyse(entry, record=None)
            pending = self.changed
        fields, accesses = {}, []
        for entry in self.functions:
            found = Hits()
            self.analyse(entry, record=(found, accesses))
            fields[entry] = found
        return fields, accesses

    def tell_callee(self, target, state):
        state = {index: outward(kind) for index, kind in state.items()}
        if any(first <= target < end for first, end in NO_CALLER_OBJECTS):
            # (an object, or a place in one, is not news to code whose records are its own: it does not know it)
            state = {index: UNKNOWN if kind[0] == OBJECT else kind for index, kind in state.items()}
        merged = gather(self.entry_kinds.get(target, {}), state)
        if merged != self.entry_kinds.get(target):
            self.entry_kinds[target] = merged
            self.changed.add(target)

    def tell_callers(self, entry, kinds):
        kinds = {index: outward(kind) for index, kind in kinds.items()}
        merged = gather(self.exit_kinds.get(entry, {}), kinds)
        if merged == self.exit_kinds.get(entry):
            return
        self.exit_kinds[entry] = merged
        # every function that calls it has to look again
        self.changed |= self.callers.get(entry, set())

    @property
    def callers(self):
        if not hasattr(self, "_callers"):
            found = {}
            for entry, function in self.functions.items():
                for block in function.blocks.values():
                    for statement in block.statements:
                        if isinstance(statement, ir.Call):
                            for target in self.flow.call_targets(statement):
                                found.setdefault(target, set()).add(entry)
                    if isinstance(block.end, ir.TailCall):
                        found.setdefault(block.end.target, set()).add(entry)
            self._callers = found
        return self._callers

    def targets_of(self, statement):
        """The functions a call may go to (one through a slot, of CONTEXT_STARTS' only where that says them)."""
        targets = self.flow.call_targets(statement)
        if statement.slot is not None and CONTEXT_STARTS is not None:
            targets = [target for target in targets if target in CONTEXT_STARTS]
        return targets

    # ---- one function ----

    def told(self, target, state):
        """What a caller tells a callee about its registers: the parameters and the context registers, as it
        knows them. A parameter the callee only hands back as it found it (its data flow summary's base, and
        what it works out its other results from, do not read it) tells only of the structures the program
        keeps everywhere (CONTEXT_KINDS: objects, players): a record one caller leaves in R11 is not what
        allocate_object finds there when no object is free, called from anywhere else."""
        summary = self.flow.summaries.get(target)
        common = {kind[0] for kind in CONTEXT_KINDS.values()}
        found = {index: state.get(index, UNKNOWN) for index in self.context}
        for value in self.signatures[target].params:
            if value[0] != "r":
                continue
            kind = state.get(value[1], UNKNOWN)
            if summary is not None and kind[0] in STRUCTS and kind[0] not in common:
                reads = set(summary.base)
                for key, passed in summary.passes.items():
                    if key != value:
                        reads |= passed
                if not any(variable[0] == "r" and variable[1] == value[1] for variable in reads):
                    kind = UNKNOWN
            found[value[1]] = kind
        return found

    def handed_back(self, entry):
        """Registers a function changes for its caller: its results, and the context registers it writes."""
        results = {value[1] for value in self.signatures[entry].results if value[0] == "r"}
        written = {variable[1] for variable in self.flow.summaries[entry].writes if variable[0] == "r"}
        return results | (written & self.context)

    def keeps(self, entry, index):
        """True when the function gives its caller back register 'index' as it came in on every way out:
        it never writes it, or puts back what it saved (a context register it saves on the stack while
        what it calls changes it). Then the caller's kind for it holds after the call."""
        if KEEPS_CYCLES:
            return self.kept_by(index).get(entry, False)
        if not hasattr(self, "_keeps"):
            self._keeps = {}
        key = (entry, index)
        if key in self._keeps:
            return self._keeps[key]
        self._keeps[key] = False    # (a call back into itself: not known)
        function = self.functions.get(entry)
        if function is None:
            return False
        start = {function.entry: True}    # block -> the register holds what it came in with
        pending = [function.entry]
        kept = True
        while pending and kept:
            label = pending.pop()
            same = start[label]
            saved = {}
            block = function.blocks[label]
            for statement in block.statements:
                if isinstance(statement, ir.SetStack) and statement.value == ir.Reg(index):
                    saved[statement.offset] = same
                elif isinstance(statement, ir.SetReg) and statement.index == index:
                    value = statement.value
                    same = isinstance(value, ir.Stack) and saved.get(value.offset, False)
                elif isinstance(statement, (ir.Call, ir.Effect)):
                    written = {variable[1] for variable in self.flow.statement_writes(statement) if variable[0] == "r"}
                    if index in written and not (isinstance(statement, ir.Effect) and index in KEPT_REGISTERS):
                        targets = self.targets_of(statement) if isinstance(statement, ir.Call) else []
                        same = same and bool(targets) and all(self.keeps(target, index) for target in targets)
            if isinstance(block.end, (ir.Return, ir.InterruptReturn)):
                kept = kept and same
            elif isinstance(block.end, ir.TailCall):
                kept = kept and same and self.keeps(block.end.target, index)
            for successor in block.successors():
                if successor not in start:
                    start[successor] = same
                    pending.append(successor)
                elif start[successor] and not same:
                    start[successor] = False
                    pending.append(successor)
        self._keeps[key] = kept
        return kept

    def kept_by(self, index):
        """{entry: True when the function puts register 'index' back} for every function (KEEPS_CYCLES): all of them
        do to start with, and one that does not (keeps_once) makes its callers be looked at again, until none
        changes. A cycle of calls none of which writes the register keeps it: each way out of the cycle has gone
        through it only a finite number of times."""
        if not hasattr(self, "_kept_by"):
            self._kept_by = {}
        if index in self._kept_by:
            return self._kept_by[index]
        callers = self.callers
        kept = dict.fromkeys(self.functions, True)
        pending = sorted(self.functions, reverse=True)
        while pending:
            entry = pending.pop()
            if kept[entry] and not self.keeps_once(entry, index, kept):
                kept[entry] = False
                pending.extend(sorted(callers.get(entry, ()), reverse=True))
        self._kept_by[index] = kept
        return kept

    def comes_back(self):
        """{entry: True when some way out of the function comes back to its caller} (ENDING_EFFECTS): none does to
        start with, and one found to makes its callers be looked at again, until none changes (a recursion with no
        way out of its own never comes back). A call whose functions are not known comes back."""
        if hasattr(self, "_comes_back"):
            return self._comes_back
        back = dict.fromkeys(self.functions, False)
        callers = self.callers
        pending = sorted(self.functions, reverse=True)
        while pending:
            entry = pending.pop()
            if not back[entry] and self.comes_back_once(entry, back):
                back[entry] = True
                pending.extend(sorted(callers.get(entry, ()), reverse=True))
        self._comes_back = back
        return back

    def gone(self, statement, back):
        """True when the function does not go on after 'statement': an ending effect, or a call of functions none of
        which comes back."""
        if isinstance(statement, ir.Effect):
            return statement.name in ENDING_EFFECTS
        if isinstance(statement, ir.Call):
            targets = self.targets_of(statement)
            return bool(targets) and all(target in back and not back[target] for target in targets)
        return False

    def comes_back_once(self, entry, back):
        function = self.functions[entry]
        seen = {function.entry}
        pending = [function.entry]
        while pending:
            block = function.blocks[pending.pop()]
            if any(self.gone(statement, back) for statement in block.statements):
                continue
            if isinstance(block.end, (ir.Return, ir.InterruptReturn)):
                return True
            if isinstance(block.end, ir.TailCall) and back.get(block.end.target, True):
                return True
            for successor in block.successors():
                if successor not in seen:
                    seen.add(successor)
                    pending.append(successor)
        return False

    def keeps_once(self, entry, index, kept):
        """keeps for one function, with what 'kept' says of the functions it calls: along each way, whether the
        register holds what came in, and which slots of the stack hold that (a copy pushed in one block and popped
        in another). A way that never comes back (comes_back) keeps it."""
        function = self.functions[entry]
        back = self.comes_back()
        start = {function.entry: (True, frozenset())}
        pending = [function.entry]
        while pending:
            label = pending.pop()
            same, saved = start[label]
            saved = set(saved)
            block = function.blocks[label]
            ended = False
            for statement in block.statements:
                if self.gone(statement, back):
                    ended = True
                    break
                if isinstance(statement, ir.SetStack):
                    if statement.value == ir.Reg(index) and same:
                        saved.add(statement.offset)
                    else:
                        saved.discard(statement.offset)
                elif isinstance(statement, ir.SetReg) and statement.index == index:
                    value = statement.value
                    same = isinstance(value, ir.Stack) and value.offset in saved
                elif isinstance(statement, (ir.Call, ir.Effect)):
                    written = {variable[1] for variable in self.flow.statement_writes(statement) if variable[0] == "r"}
                    if index in written and not (isinstance(statement, ir.Effect) and index in KEPT_REGISTERS):
                        targets = self.targets_of(statement) if isinstance(statement, ir.Call) else []
                        same = same and bool(targets) and all(kept.get(target, False) for target in targets)
            if ended:
                continue
            if isinstance(block.end, (ir.Return, ir.InterruptReturn)) and not same:
                return False
            if isinstance(block.end, ir.TailCall) and back.get(block.end.target, True) \
                    and not (same and kept.get(block.end.target, False)):
                return False
            state = (same, frozenset(saved))
            for successor in block.successors():
                old = start.get(successor)
                new = state if old is None else (old[0] and same, old[1] & state[1])
                if new != old:
                    start[successor] = new
                    pending.append(successor)
        return True

    def after_call(self, targets, state, context_only=False):
        """The kinds after a call that may go to any of 'targets': a register a target writes has the kind
        that target leaves in it, one it does not write keeps the caller's, and so does an object register
        every target puts back as it came in (keeps). Through a slot only the context registers come back."""
        affected = set()
        for target in targets:
            affected |= self.handed_back(target)
        if context_only:
            affected &= self.context
        affected -= {index for index in affected & (set(OBJECT_REGISTERS) | set(KEPT_REGISTERS))
                     if index in state and targets and all(self.keeps(target, index) for target in targets)}
        for index in affected:
            said = {}
            for target in targets:
                if index in self.handed_back(target):
                    kind = self.exit_kinds.get(target, {}).get(index, UNKNOWN)
                else:
                    kind = state.get(index, UNKNOWN)
                said = gather(said, {index: kind})
            kind = known(said).get(index)
            if kind is None and index in OBJECT_REGISTERS:
                kind = (OBJECT, 0)    # the object registers hold objects after a call, whatever the callee did
            if kind is None:
                state.pop(index, None)
            else:
                state[index] = kind

    def hinted_temp(self, temp):
        """What symbols.txt says a temporary points at, or None"""
        spot = TEMP_SPOT.fullmatch(temp.name)
        return self.site_hints.get((int(spot.group(2), 16), f"{spot.group(1)}{spot.group(3)}")) if spot else None

    def step(self, statement, state, zeros, record):
        if isinstance(statement, ir.SetTemp):
            kind = self.hinted_temp(statement.temp) or kind_of(statement.value, state, zeros)
            if kind is None:
                state.pop(("temp", statement.temp.name), None)
            else:
                state[("temp", statement.temp.name)] = kind
            return
        if isinstance(statement, ir.SetReg):
            kind = values_after(statement.value, state) or kind_of(statement.value, state, zeros)
            if CONSTANTS and isinstance(statement.value, ir.Const) and kind is None:
                kind = ("const", statement.value.value & ADDRESS_MASK)
            if kind is None and offset_sized(statement.value, state):
                kind = OFFSET
            hinted = self.site_hints.get((getattr(statement, "origin", None), statement.index))
            if hinted is not None:
                kind = None if hinted == NO_KIND else hinted
            if SPAWNERS:
                # (a handler on its way to a function that makes an object: the family of its code)
                family = self.families.get(statement.value.value & ADDRESS_MASK) \
                    if isinstance(statement.value, ir.Const) else None
                if family is None:
                    state.pop(("handler", statement.index), None)
                else:
                    state[("handler", statement.index)] = ("family", family)
            if statement.index in OBJECT_REGISTERS and (kind is None or kind[0] == "global") \
                    and not (kind is None and isinstance(statement.value, ir.Const)) \
                    and not in_variable_block(kind) and not walks_variable_block(statement.value, state):
                # whatever the object registers are set to is used as an object, except an address outside
                # the work RAM (test_bookkeeping walks the bookkeeping block at 701F02 with R20) and the
                # blocks of variables they walk (VARIABLE_BLOCKS)
                kind = (OBJECT, 0)
            zeros[statement.index] = low_zeros(statement.value, zeros)
            if kind is None:
                state.pop(statement.index, None)
            else:
                state[statement.index] = kind
        elif isinstance(statement, ir.SetStack):
            # a pointer kept on the function's own stack keeps its kind there (car_select_run's setup_bits)
            kind = self.site_hints.get((getattr(statement, "origin", None), f"s{-statement.offset:X}")) \
                or kind_of(statement.value, state, zeros) if statement.bits == POINTER_BITS else None
            if kind is None:
                state.pop(("stack", statement.offset), None)
            else:
                state[("stack", statement.offset)] = kind
        elif isinstance(statement, ir.Call):
            targets = self.targets_of(statement)
            if record is None or CONTEXT_STARTS is not None:
                for target in targets:
                    # a call through a slot passes nothing but the context registers
                    told = {index: state.get(index, UNKNOWN) for index in self.context} if statement.slot is not None \
                        else self.told(target, state)
                    if record is None:
                        self.tell_callee(target, told)
                    else:
                        record[0].told.append((target, {index: outward(kind) for index, kind in told.items()}))
            spawner = SPAWNERS.get(statement.target & ADDRESS_MASK) if SPAWNERS and statement.target is not None else None
            spawned = state.get(("handler", spawner[0])) if spawner is not None else None
            if SPAWNERS:
                for variable in self.flow.statement_writes(statement):
                    if variable[0] == "r":
                        state.pop(("handler", variable[1]), None)
            self.after_call(targets, state, context_only=statement.slot is not None)
            if spawned is not None:
                state[spawner[1]] = (OBJECT, 0, spawned[1])
            # what symbols.txt says a call hands back points at ("local" lines name it by the call)
            origin = getattr(statement, "origin", None)
            if origin is not None and statement.slot is None:
                for target in targets:
                    for index in self.handed_back(target):
                        hinted = self.site_hints.get((origin, index))
                        if hinted == NO_KIND:
                            state.pop(index, None)
                        elif hinted is not None:
                            state[index] = hinted
            for index in list(zeros):
                if index not in state:
                    zeros.pop(index, None)
        elif isinstance(statement, ir.Effect):
            from . import string_ends    # (memory.STRING_END_POINTERS: where a move of bytes leaves its ends)
            ends = string_ends.places(statement, state, zeros)
            written = {variable[1] for variable in self.flow.statement_writes(statement) if variable[0] == "r"}
            for index in written - set(KEPT_REGISTERS):
                state.pop(index, None)
                state.pop(("handler", index), None)
                zeros.pop(index, None)
                # what symbols.txt says a register the instruction leaves points at (the byte a search found)
                hinted = self.site_hints.get((getattr(statement, "origin", None), index))
                if hinted is not None and hinted != NO_KIND:
                    state[index] = hinted
            state.update(ends)
            if record is not None and string_ends.recorded(statement):
                record[0].__dict__.setdefault("string_ends", {})[id(statement)] = \
                    {index: state.get(index) for index in string_ends.ENDS}
        elif isinstance(statement, ir.Store) and isinstance(statement.value, ir.Const) and HANDLER_FIELD is not None:
            # an object whose handler is set to a function of a family is that family's: what start_object
            # hands back, once its handler is set, reads as the family's code reads it (not the function's own
            # object: a handler that hands over to another family's goes on with its own fields)
            family = self.families.get(statement.value.value & ADDRESS_MASK)
            hit = access(statement.address, state) if family is not None else None
            if hit is not None and hit[:2] == HANDLER_FIELD and hit[3] == 0 and isinstance(hit[2], ir.Reg) \
                    and hit[2].index not in OWN_REGISTERS:
                state[hit[2].index] = (hit[0], 0, family)

    def note(self, statement, state, record, zeros=None):
        found, accesses = record
        zeros = zeros if zeros is not None else {}
        if isinstance(statement, ir.Store):
            hit = access(statement.address, state, zeros)
            if hit is not None and hit[0] == "rom":
                hit = None    # nothing writes the ROM: whatever this is, it stays as it was
            if hit is not None and hit[0] in REGIONS:
                found[id(statement)] = hit    # (a device's: no structure's field)
                hit = None
            if hit is not None:
                if hit[0] == "global":
                    hit = hit + (statement.bits,)
                else:
                    accesses.append((hit[0], hit[1], statement.bits))
                    found.touched.append((hit[0], hit[1], statement.bits, hit[4]))
                found[id(statement)] = hit
        for expression in ir.statement_expressions(statement):
            for node in ir.walk(expression):
                if isinstance(node, ir.Load):
                    hit = access(node.address, state, zeros)
                    element = table_element(node.address, zeros) if hit is None or hit[0] in REGIONS else None
                    if element is not None or hit is not None and hit[0] in REGIONS:
                        found[id(node)] = element or hit
                        continue
                    if hit is not None:
                        if hit[0] == "global":
                            hit = hit + (node.bits,)
                        else:
                            accesses.append((hit[0], hit[1], node.bits))
                            found.touched.append((hit[0], hit[1], node.bits, hit[4]))
                        found[id(node)] = hit

    def analyse(self, entry, record):
        own = FUNCTION_TARGETS.get(entry)
        if not own:
            return self.walk_blocks(entry, record)
        kept = {key: TARGETS.get(key) for key in own}
        scoped = {key: value for key, value in SCOPED_TARGETS.items() if (key[0], key[2]) in own}
        TARGETS.update(own)
        for key in scoped:
            del SCOPED_TARGETS[key]
        try:
            return self.walk_blocks(entry, record)
        finally:
            for key, value in kept.items():
                if value is None:
                    del TARGETS[key]
                else:
                    TARGETS[key] = value
            SCOPED_TARGETS.update(scoped)

    def walk_blocks(self, entry, record):
        global GLOBAL_FAMILY, LOCAL_INSTANCES
        GLOBAL_FAMILY = self.global_families.get(entry)
        LOCAL_INSTANCES = self.instance_families.get(entry, {})
        if ENTERING is not None:
            ENTERING(entry)
        function = self.functions[entry]
        blocks = function.blocks
        told = self.entry_kinds.get(entry, {})
        # the object registers stay objects when callers disagree (one passes a block a sprite lives in)
        starts = CONTEXT_STARTS is None or entry in CONTEXT_STARTS
        state = {index: kind for index, kind in CONTEXT_KINDS.items()
                 if (starts and told.get(index) != CONFLICT) or index in OBJECT_REGISTERS}
        state.update(known(told))
        hinted = self.hints.get(entry, {})
        state.update(hinted)
        own = self.families.get(entry)
        if own is not None:
            # the object the function runs on is its family's, whatever its callers say
            for index in OWN_REGISTERS:
                if HINTS_OVER_FAMILY and family_of(hinted.get(index)) is not None:
                    continue
                kind = state.get(index)
                if kind is not None and kind[:2] == (OBJECT, 0):
                    state[index] = (OBJECT, 0, own)
        start = {entry: state}
        pending = [entry]
        while pending:
            label = pending.pop()
            state = dict(start[label])
            zeros = {}
            for statement in blocks[label].statements:
                self.step(statement, state, zeros, None)
            for successor in blocks[label].successors():
                if successor not in start:
                    start[successor] = dict(state)
                    pending.append(successor)
                    continue
                merged = merge(start[successor], state)
                if merged != start[successor]:
                    start[successor] = merged
                    pending.append(successor)
        exits = None
        for label, state in start.items():
            state = dict(state)
            zeros = {}
            block = blocks[label]
            for statement in block.statements:
                if record is not None:
                    self.note(statement, state, record, zeros)
                    before = pointing(state)
                    if CONSTANTS:
                        record[0].held[id(statement)] = {index: kind[1] for index, kind in state.items()
                                                         if isinstance(index, int) and kind[0] == "const"}
                self.step(statement, state, zeros, record)
                if record is not None:
                    record[0].moves[id(statement)] = (before, state.get(statement.index)
                                                      if isinstance(statement, ir.SetReg) else None)
            end = block.end
            if record is not None:
                self.note(end, state, record, zeros)
                if end is not None:
                    record[0].moves[id(end)] = (pointing(state), None)
            if isinstance(end, ir.TailCall):
                if record is None:
                    self.tell_callee(end.target, self.told(end.target, state))
                elif CONTEXT_STARTS is not None:
                    told = self.told(end.target, state)
                    record[0].told.append((end.target, {index: outward(kind) for index, kind in told.items()}))
                self.after_call([end.target], state)
            if isinstance(end, (ir.Return, ir.TailCall, ir.InterruptReturn)):
                kinds = {index: state.get(index, UNKNOWN) for index in self.handed_back(entry)}
                exits = kinds if exits is None else gather(exits, kinds)
        if record is None and exits is not None:
            self.tell_callers(entry, exits)


def own_fields(fields, names, places):
    """Gives each family of the objects (OBJECT) a scoped field with a made-up name (unk_3A) for every one of
    'places' (offsets) its code reaches in its objects ('fields': Program.run's) and 'names' (disassemble.Names)
    does not name, with the width it uses most: the objects' own variables, which each kind of object uses its own
    way, so that one's width is not another's. Returns how many there are."""
    counts = {}
    for found in fields.values():
        for struct, offset, bits, family in found.touched:
            if struct == OBJECT and family is not None and offset in places:
                widths = counts.setdefault(family, {}).setdefault(offset, {})
                widths[bits] = widths.get(bits, 0) + 1
    made = 0
    for family, offsets in sorted(counts.items()):
        declared = names.scoped.setdefault((OBJECT, family), {})
        covered = {offset + byte for offset, (_, kind) in declared.items()
                   for byte in range(int(kind[1:]) // 8 * names.scoped_arrays.get((OBJECT, family, offset), 1))}
        for offset, widths in sorted(offsets.items()):
            if offset in covered:
                continue    # (named, or inside a wider one before it)
            bits = max(widths, key=lambda width: (widths[width], width))
            while bits > 8 and (offset + bits // 8 > STRUCTS[OBJECT]
                                or any(offset + byte in covered for byte in range(bits // 8))):
                bits //= 2
            declared[offset] = (f"unk_{offset:02X}", f"u{bits}")
            covered |= {offset + byte for byte in range(bits // 8)}
            made += 1
    return made


class Layouts:
    """The fields of each structure: those symbols.txt names (with their types), then one for every other
    offset the code reads or writes, with the width it uses most (unk_XX). An access with another width,
    or inside a wider field, says so in the C. symbols.txt may name a part of a wider field as a field of
    its own (the whole part of a 16.16 position): the struct holds both in a union."""

    TYPES = {"u8": (8, False), "s8": (8, True), "u16": (16, False), "s16": (16, True),
             "u32": (32, False), "s32": (32, True)}

    def __init__(self, accesses, names=None):
        """'accesses': iterable of (struct, offset, bits); 'names': disassemble.Names."""
        declared = {}
        if names is not None:
            for (struct, offset), (name, kind) in names.fields.items():
                declared.setdefault(struct, {})[offset] = (name, *self.TYPES[kind])
        counts = {}
        for struct, offset, bits in accesses:
            counts.setdefault(struct, {}).setdefault(offset, {}).setdefault(bits, 0)
            counts[struct][offset][bits] += 1
        self.fields = {}
        self.names = {}
        self.signed = {}
        self.scoped = {}    # struct -> family -> {offset: (name, bits, signed)}
        self.views = {}     # struct -> family -> the member that holds the family's view
        self.overlays = {}  # struct -> {(offset, bits): (name, signed)}: a narrower name for a field's first bytes
        self.scoped_overlays = {}    # struct -> family -> {(offset, bits): (name, signed)}: the same in a family's view
        self.nested = {}    # struct -> {offset: (name, structure, count)}: structures inside it, its members
        self.scoped_nested = {}    # struct -> family -> {offset: (name, structure, count)}: structures inside a view
        for (struct, family, offset), member in (getattr(names, "scoped_members", None) or {}).items():
            self.scoped_nested.setdefault(struct, {}).setdefault(family, {})[offset] = member
        for (struct, offset), member in (getattr(names, "members", None) or {}).items():
            self.nested.setdefault(struct, {})[offset] = member
        rebased = {}
        def count_access(struct, offset, bits, number):
            for start, (name, inner, count) in self.nested.get(struct, {}).items():
                size = STRUCTS.get(inner, 0)
                if size and start <= offset and offset + bits // 8 <= start + size * count:
                    count_access(inner, (offset - start) % size, bits, number)
                    return
            rebased.setdefault(struct, {}).setdefault(offset, {}).setdefault(bits, 0)
            rebased[struct][offset][bits] += number
        for struct, offsets in counts.items():
            for offset, widths in offsets.items():
                for bits, number in widths.items():
                    count_access(struct, offset, bits, number)
        counts = rebased
        if names is not None:
            for (struct, offset, bits), (name, kind) in names.overlays.items():
                if struct != "global":
                    self.overlays.setdefault(struct, {})[(offset, bits)] = (name, self.TYPES[kind][1])
            for (struct, family), found in names.scoped_overlays.items():
                self.scoped_overlays.setdefault(struct, {})[family] = {
                    key: (name, self.TYPES[kind][1]) for key, (name, kind) in found.items()}
        if names is not None:
            for (struct, family), found in names.scoped.items():
                self.scoped.setdefault(struct, {})[family] = {offset: (name, *self.TYPES[kind])
                                                              for offset, (name, kind) in found.items()}
        if NESTED_FAMILIES:
            self.inherit_fields()
        for struct in set(counts) | set(declared):
            fields, names_, signed = {}, {}, {}
            for offset, (name, bits, is_signed) in declared.get(struct, {}).items():
                fields[offset] = bits
                names_[offset] = name
                signed[offset] = is_signed
            covered = {offset + byte for offset, bits in fields.items()
                       for byte in range(bits // 8 * (self.array_count(struct, offset) or 1))}
            past = [offset for (array_struct, offset), (_, count) in FIELD_ARRAYS.items()
                    if array_struct == struct and count is None]
            offsets = counts.get(struct, {})
            for offset in sorted(offsets):
                if offset in covered or any(offset >= start for start in past):
                    continue    # a named field, or inside a wider field before it, or an array's
                widths = offsets[offset]
                bits = max(widths, key=lambda width: (widths[width], width))
                while bits > 8 and any(offset + byte in covered for byte in range(bits // 8)):
                    bits //= 2
                if offset + bits // 8 > STRUCTS[struct]:
                    bits = 8
                fields[offset] = bits
                # (with GAP_NAMES_BY_FAMILY, a byte of the common view that a family's own view names is each kind's
                # own, per_kind_XX, not unknown)
                own = GAP_NAMES_BY_FAMILY and names is not None and any(
                    scoped_struct == struct and offset in found
                    for (scoped_struct, _), found in names.scoped.items())
                names_[offset] = f"per_kind_{offset:02X}" if own else f"unk_{offset:02X}"
                signed[offset] = False
                covered |= {offset + byte for byte in range(bits // 8)}
            self.fields[struct] = fields
            self.names[struct] = names_
            self.signed[struct] = signed
        # names the preprocessor would take (the variables, tables and registers are macros)
        macros = set()
        if names is not None:
            for found in (names.variables, names.tables, names.hardware, names.overlays):
                macros |= {name for name, _ in found.values()}
        for struct, families in self.scoped.items():
            taken = set(self.names.get(struct, {}).values()) | macros
            self.views[struct] = {family: family if family not in taken else f"{family}_view" for family in families}

    def member_at(self, struct, offset, inner):
        """C for the 'inner' structure at 'offset' of 'struct' when one of its members ('member' lines) holds
        one there ("car", "road_segments[3]"); None otherwise."""
        for start, (name, member_struct, count) in self.nested.get(struct, {}).items():
            size = STRUCTS.get(member_struct, 0)
            if member_struct == inner and size and start <= offset < start + size * count \
                    and not (offset - start) % size:
                return name + (f"[{(offset - start) // size}]" if count > 1 else "")
        return None

    def member_target(self, struct, offset):
        """(path, structure, offset) of the innermost member structure holding 'offset'; ('', struct,
        offset) when there is no member there."""
        for start, (name, inner, count) in self.nested.get(struct, {}).items():
            size = STRUCTS.get(inner, 0)
            if size and start <= offset < start + size * count:
                element = (offset - start) // size
                prefix = name + (f"[{element}]" if count > 1 else "")
                path, inner2, offset2 = self.member_target(inner, (offset - start) % size)
                return (prefix + "." + path if path else prefix, inner2, offset2)
        return "", struct, offset

    def drop_unread(self, texts):
        """Forgets the fields with a made-up name (unk_30) that the code of none of the C 'texts' reads: it
        reaches their bytes through a family's view or a wider field, and nothing is left for the name to
        declare, so their bytes are padding. A field with a narrower name of its own over its first bytes
        stays."""
        words = set()
        for text in texts:
            words.update(re.findall(r"\w+", re.sub(r"/\*.*?\*/", "", text, flags=re.S)))
        for struct, names in self.names.items():
            overlaid = {offset for offset, _ in self.overlays.get(struct, {})}
            for offset in [offset for offset, name in names.items()
                           if name.startswith("unk_") and name not in words and offset not in overlaid]:
                del self.fields[struct][offset], names[offset], self.signed[struct][offset]


    def inherit_fields(self):
        """NESTED_FAMILIES: each family's view takes the fields (and their overlays) of the families its name
        is a kind of (enemy_walk takes enemy's), the nearest first, but for those whose bytes a field of its
        own, or of a nearer family, already holds."""
        for struct, families in self.scoped.items():
            if any(key[0] == struct for key in SCOPED_ARRAYS):
                raise ValueError(f"{struct}: nested families with a field that is an array")
            own = {family: dict(fields) for family, fields in families.items()}
            own_overlays = {family: dict(found) for family, found in self.scoped_overlays.get(struct, {}).items()}
            for family in families:
                parents = sorted((other for other in families if family.startswith(other + "_")),
                                 key=len, reverse=True)
                fields = dict(own[family])
                overlays = dict(own_overlays.get(family, {}))
                for parent in parents:
                    taken = {offset + byte for offset, (_, bits, _) in fields.items() for byte in range(bits // 8)}
                    for offset, found in own[parent].items():
                        if not any(offset + byte in taken for byte in range(found[1] // 8)):
                            fields[offset] = found
                            for (start, bits), overlay in own_overlays.get(parent, {}).items():
                                if start == offset:
                                    overlays[(start, bits)] = overlay
                families[family] = fields
                if overlays:
                    self.scoped_overlays.setdefault(struct, {})[family] = overlays

    @staticmethod
    def array_count(struct, offset):
        """How many elements the field at 'offset' holds when it is an array (0 for one past the record's
        end), else None."""
        found = FIELD_ARRAYS.get((struct, offset))
        return None if found is None else (found[1] or 0)

    def scoped_field(self, struct, family, offset):
        """(view name, field name, field offset, field bits, signed) of the family's field holding 'offset' (the one
        that starts nearest, where one is inside another), or None."""
        fields = self.scoped.get(struct, {}).get(family, {})
        for start, found in sorted(fields.items(), reverse=True):
            width = found[1] // 8
            if start <= offset < start + width * SCOPED_ARRAYS.get((struct, family, start), (0, 1))[1]:
                # (an array's element: where that element starts)
                return self.views[struct][family], found[0], start + (offset - start) // width * width, found[1], found[2]
        return None

    @staticmethod
    def scoped_array_count(struct, family, offset):
        """How many elements the family's field at 'offset' holds when it is an array, else None."""
        found = SCOPED_ARRAYS.get((struct, family, offset))
        return None if found is None else found[1]

    def overlay(self, struct, offset, bits):
        """(name, signed) of the overlay of 'bits' at 'offset', or None."""
        return self.overlays.get(struct, {}).get((offset, bits))

    def scoped_overlay(self, struct, family, offset, bits):
        """(name, signed) of the family's overlay of 'bits' at 'offset', or None."""
        return self.scoped_overlays.get(struct, {}).get(family, {}).get((offset, bits))

    def families(self, struct):
        return sorted(self.scoped.get(struct, {}))

    def region(self, struct):
        """Where the families' views start in the structure (at the start of the field the first of them
        falls in), or None."""
        offsets = [offset for fields in self.scoped.get(struct, {}).values() for offset in fields]
        if not offsets:
            return None
        start = min(offsets)
        for offset, bits, _ in self.members(struct):
            if offset < start < offset + bits // 8:
                return offset
        return start

    def lookup(self, struct, offset):
        """(field offset, field bits) of the narrowest field holding 'offset', or None."""
        fields = self.fields.get(struct, {})
        for start in range(offset, offset - 4, -1):
            bits = fields.get(start)
            if bits is not None and start + bits // 8 > offset:
                return start, bits
        return None

    def members(self, struct, fields=None, rooms=None):
        """The fields ({offset: bits}, the structure's by default) as C members: (offset, bits, [parts]) for
        each outermost field, the parts being the fields inside it, as members of their own (a part may
        have parts). A field that starts inside another and runs past its end has no place in C. 'rooms'
        ({offset: bytes}): the room of the fields that are arrays."""
        fields = self.fields.get(struct, {}) if fields is None else fields
        rooms = rooms or {}

        def room(member):
            return rooms.get(member[0], member[1] // 8)
        outer = []
        holding = []    # the fields the next one may lie inside, the outermost first
        for offset in sorted(fields, key=lambda start: (start, -fields[start])):
            bits = fields[offset]
            member = (offset, bits, [])
            while holding and offset >= holding[-1][0] + room(holding[-1]):
                holding.pop()
            if holding:
                if offset + room(member) > holding[-1][0] + room(holding[-1]):
                    raise ValueError(f"{struct}: the field at {offset:X} runs past the end of the one at "
                                     f"{holding[-1][0]:X}")
                holding[-1][2].append(member)
            else:
                outer.append(member)
            holding.append(member)
        return outer

    def scoped_member_at(self, struct, family, offset, inner):
        """C (from the view) for the 'inner' structure at 'offset' of the family's view of 'struct' when one of its
        members holds one there ("time_digits.digits[1]"); None otherwise."""
        for start, (name, member_struct, count) in self.scoped_nested.get(struct, {}).get(family, {}).items():
            size = STRUCTS.get(member_struct, 0)
            if member_struct == inner and size and start <= offset < start + size * count \
                    and not (offset - start) % size:
                return f"{self.views[struct][family]}.{name}" + (f"[{(offset - start) // size}]" if count > 1 else "")
        return None

    def member_lines(self, struct, members, start, end, pad, names=None, signed=None, overlays=None, arrays=None,
                     nested=None):
        """C members for the fields 'members' (see members()), from offset 'start' to 'end'; 'names',
        'signed' ({offset: ...}) and 'overlays' ({(offset, bits): (name, signed)}) are the structure's by
        default."""
        generic = names is None
        names = self.names[struct] if names is None else names
        signed = self.signed[struct] if signed is None else signed
        if overlays is None:
            overlays = self.overlays.get(struct, {}) if generic else {}

        def kind(offset, bits):
            return f"int{bits}_t" if signed[offset] else f"uint{bits}_t"

        def lay(members, start, end, pad):
            lines = []
            position = start
            for member in members:
                offset, bits, parts = member[:3]
                if offset > position:
                    lines.append(f"{pad}uint8_t pad_{position:02X}[0x{offset - position:X}];")
                if len(member) > 3:
                    # structures inside this one: its member, in a union with the fields named in its bytes
                    name, inner, count, size = member[3]
                    declaration = f"struct {inner} {name}" + (f"[0x{count:X}]" if count > 1 else "") + ";"
                    if not parts:
                        lines.append(pad + declaration)
                    else:
                        lines += [f"{pad}union", f"{pad}{{", f"{pad}\t{declaration}", f"{pad}\tstruct", f"{pad}\t{{"]
                        lines += lay(parts, offset, offset, pad + "\t\t")
                        lines += [f"{pad}\t}};", f"{pad}}};"]
                    position = offset + size
                    continue
                own = [(found_bits, found) for (found_offset, found_bits), found in sorted(overlays.items())
                       if found_offset == offset and found_bits < bits]
                count = self.array_count(struct, offset) if generic else (arrays or {}).get(offset)
                if count is not None:
                    # an array: of so many, or (count 0) the values after the record
                    lines.append(f"{pad}{kind(offset, bits)} {names[offset]}[{f'0x{count:X}' if count else ''}];")
                    position = offset + bits // 8 * count
                    continue
                if not parts and not own:
                    lines.append(f"{pad}{kind(offset, bits)} {names[offset]};")
                else:
                    # a field with parts or overlays of its own: views of the same bytes
                    lines += [f"{pad}union", f"{pad}{{", f"{pad}\t{kind(offset, bits)} {names[offset]};"]
                    for overlay_bits, (overlay_name, overlay_signed) in own:
                        overlay_kind = f"int{overlay_bits}_t" if overlay_signed else f"uint{overlay_bits}_t"
                        lines.append(f"{pad}\t{overlay_kind} {overlay_name};")
                    if parts:
                        lines += [f"{pad}\tstruct", f"{pad}\t{{"]
                        lines += lay(parts, offset, offset, pad + "\t\t")
                        lines.append(f"{pad}\t}};")
                    lines.append(f"{pad}}};")
                position = offset + bits // 8
            if position < end:
                lines.append(f"{pad}uint8_t pad_{position:02X}[0x{end - position:X}];")
            return lines
        if nested:
            # (a family's view: its structures, whose fields are the family's own names of their bytes)
            merged, inside_any = [], set()
            for offset, (name, inner, count) in sorted(nested.items()):
                size = STRUCTS[inner] * count
                inside = [member for member in members if offset <= member[0] < offset + size]
                if any(member[0] + member[1] // 8 > offset + size for member in inside) \
                        or any(member[0] < offset < member[0] + member[1] // 8 for member in members):
                    raise ValueError(f"{struct}: a field runs across the edge of its member {name}")
                inside_any |= {id(member) for member in inside}
                merged.append((offset, size * 8, [], (name, inner, count, size)))
            members = sorted(merged + [member for member in members if id(member) not in inside_any],
                             key=lambda member: member[0])
        if generic and self.nested.get(struct):
            # the structures inside this one, each holding the fields named in its bytes
            merged, inside_any = [], set()
            for offset, (name, inner, count) in sorted(self.nested[struct].items()):
                size = STRUCTS[inner] * count
                inside = [member for member in members if offset <= member[0] < offset + size]
                if any(member[0] + member[1] // 8 > offset + size for member in inside) \
                        or any(member[0] < offset < member[0] + member[1] // 8 for member in members):
                    raise ValueError(f"{struct}: a field runs across the edge of its member {name}")
                inside_any |= {id(member) for member in inside}
                if offset < end and offset + size > start:
                    merged.append((offset, size * 8, inside, (name, inner, count, size)))
            members = sorted(merged + [member for member in members if id(member) not in inside_any],
                             key=lambda member: member[0])
        return lay(members, start, end, pad)

    def pointer_macro(self, struct):
        """The macro's body that gives a pointer to one of 'struct' from its address ('address'): the cast and
        the function; with REVERSED, the function takes the structure's size too (where its last byte is)."""
        if REVERSED and struct not in ELEMENTS:
            return f"({self.pointer_type(struct)}((address), sizeof(struct {struct})))"
        return f"({self.pointer_type(struct)}(address))"

    def pointer_type(self, struct):
        """The cast and function that give a pointer to one of 'struct' from its address: "(const struct
        floor_block *)rom", "(const uint16_t *)rom" for an array of plain values, "(struct object *)ram"."""
        if struct in ELEMENTS:
            bits, _ = self.TYPES[ELEMENTS[struct]]
            value = element_ctype(struct, self.TYPES)
            if struct in ROM_STRUCTS:
                return f"(const {value} *){ROM_FUNCTION}"
            if struct in BOARD_STRUCTS:
                # (a byte of the board's memories is at its lane in a 16-bit word: board_byte)
                return f"({value} *){BOARD_BYTE_FUNCTION if bits == 8 else BOARD_FUNCTION}"
            return f"({value} *){STRUCT_FUNCTION}"
        if struct in ROM_STRUCTS:
            return f"(const struct {struct} *){ROM_FUNCTION}"
        if struct in BOARD_STRUCTS:
            return f"(struct {struct} *){BOARD_FUNCTION}"
        return f"(struct {struct} *){STRUCT_FUNCTION}"

    def member_type(self, struct, offset, bits):
        return f"int{bits}_t" if self.signed[struct][offset] else f"uint{bits}_t"

    def host_view(self, size, fields, names, signed, overlays):
        """The fields ({offset: bits}, their names and signedness by offset, the overlays {(offset, bits): (name,
        signed)}) of a structure that runs backwards in the host's memory (REVERSED), by where they are there: a
        field 'offset' bytes into the program's structure and 'bits' wide starts size - offset - bits / 8 bytes
        into the host's. Two that start at one place there (a 32-bit field and the halfword at its end, its low
        half) are a field and an overlay of it; one inside another is a part of it. (fields, names, signed,
        overlays) by the host's offsets."""
        found = {}
        for offset, bits in fields.items():
            found.setdefault(size - offset - bits // 8, []).append((bits, names[offset], signed[offset]))
        for (offset, bits), (name, is_signed) in overlays.items():
            found.setdefault(size - offset - bits // 8, []).append((bits, name, is_signed))
        host_fields, host_names, host_signed, host_overlays = {}, {}, {}, {}
        for place, names_there in found.items():
            names_there.sort(key=lambda item: -item[0])
            bits, name, is_signed = names_there[0]
            host_fields[place], host_names[place], host_signed[place] = bits, name, is_signed
            for other_bits, other_name, other_signed in names_there[1:]:
                if other_bits == bits:
                    raise ValueError(f"'{other_name}' and '{name}' are the same bytes")
                host_overlays[(place, other_bits)] = (other_name, other_signed)
        return host_fields, host_names, host_signed, host_overlays

    def reversed_lines(self, struct, size):
        """The C members of 'struct' laid out backwards (REVERSED): the fields from its end; with families
        (scoped fields), their views first, as a union, then the fields every one of them has."""
        if any(key[0] == struct for key in FIELD_ARRAYS) or any(key[0] == struct for key in SCOPED_ARRAYS):
            raise ValueError(f"{struct}: a field that is an array, in a structure laid out backwards")
        host = self.host_view(size, self.fields.get(struct, {}), self.names[struct], self.signed[struct],
                              self.overlays.get(struct, {}))
        region = self.region(struct)
        if region is None:
            return self.member_lines(struct, self.members(struct, host[0]), 0, size, "\t", *host[1:], {})
        boundary = size - region    # (the views' bytes are the host's first ones)
        own = {place: bits for place, bits in host[0].items() if place < boundary}
        common = {place: bits for place, bits in host[0].items() if place >= boundary}
        if any(place < boundary < place + bits // 8 for place, bits in host[0].items()):
            raise ValueError(f"{struct}: a field runs into the families' views at {region:X}")
        lines = ["\tunion", "\t{", "\t\tstruct", "\t\t{"]
        lines += self.member_lines(struct, self.members(struct, own), 0, boundary, "\t\t\t", *host[1:], {})
        lines.append("\t\t};")
        for family in self.families(struct):
            scoped = self.scoped[struct][family]
            view = self.host_view(size, {offset: bits for offset, (_, bits, _) in scoped.items()},
                                  {offset: found[0] for offset, found in scoped.items()},
                                  {offset: found[2] for offset, found in scoped.items()},
                                  self.scoped_overlays.get(struct, {}).get(family, {}))
            lines += ["\t\tstruct", "\t\t{"]
            lines += self.member_lines(struct, self.members(struct, view[0]), 0, 0, "\t\t\t", *view[1:], {})
            lines.append(f"\t\t}} {self.views[struct][family]};")
        lines.append("\t};")
        lines += self.member_lines(struct, self.members(struct, common), boundary, size, "\t", *host[1:], {})
        return lines

    def forward_lines(self, struct, size):
        """The C members of 'struct' in the program's order; with families (scoped fields), their views last, as a
        union, after the fields every one of them has."""
        members = self.members(struct)
        region = self.region(struct)
        if region is None:
            lines = self.member_lines(struct, members, 0, size, "\t")
            if (struct, size) in RECORD_ARRAYS:
                name, records = RECORD_ARRAYS[(struct, size)]
                lines.append(f"\tstruct {records} {name}[];")
            return lines
        if any(offset < region < offset + bits // 8 for offset, bits, _ in members):
            raise ValueError(f"{struct}: a field runs into the families' views at {region:X}")
        lines = self.member_lines(struct, [m for m in members if m[0] < region], 0, region, "\t")
        # the object types' own variables: what every object keeps there, and each family's view
        lines += ["\tunion", "\t{", "\t\tstruct", "\t\t{"]
        lines += self.member_lines(struct, [m for m in members if m[0] >= region], region, size, "\t\t\t")
        lines.append("\t\t};")
        for family in self.families(struct):
            fields = self.scoped[struct][family]
            widths = {offset: bits for offset, (_, bits, _) in fields.items()}
            arrays = {offset: self.scoped_array_count(struct, family, offset) for offset in fields
                      if self.scoped_array_count(struct, family, offset) is not None}
            rooms = {offset: widths[offset] // 8 * count for offset, count in arrays.items()}
            view = self.members(struct, widths, rooms)
            if max(o + rooms.get(o, b // 8) for o, b in widths.items()) > size:
                raise ValueError(f"{struct} {family}: fields run past the end")
            lines += ["\t\tstruct", "\t\t{"]
            lines += self.member_lines(struct, view, region, region, "\t\t\t",
                                       {offset: found[0] for offset, found in fields.items()},
                                       {offset: found[2] for offset, found in fields.items()},
                                       self.scoped_overlays.get(struct, {}).get(family, {}), arrays,
                                       self.scoped_nested.get(struct, {}).get(family))
            lines.append(f"\t\t}} {self.views[struct][family]};")
        lines.append("\t};")
        return lines

    def declarations(self):
        lines = ["#pragma pack(push, 1)"]
        order = []

        def after_its_members(struct):
            if struct not in order:
                for _, inner, _ in self.nested.get(struct, {}).values():
                    after_its_members(inner)
                for family in self.scoped_nested.get(struct, {}).values():
                    for _, inner, _ in family.values():
                        after_its_members(inner)    # (a structure inside a family's view)
                for (outer, _offset), (_name, records) in RECORD_ARRAYS.items():
                    if outer == struct:
                        after_its_members(records)    # (its member records[] needs them whole)
                order.append(struct)
        for struct in STRUCTS:
            after_its_members(struct)
        for struct in order:
            size = STRUCTS[struct]
            if struct in ELEMENTS:
                if REVERSED and not ELEMENT_READS:
                    raise ValueError(f"{struct}: an array of values, in a program whose structures run backwards")
                continue    # (an array of plain values: no structure)
            if struct in LINK_RECORDS or struct in ANY_KINDS:
                continue    # (a native struct the loader fills: below, outside the packing; a const void *)
            if struct not in self.names:
                self.names[struct], self.signed[struct] = {}, {}
            lines.append(f"struct {struct}")
            lines.append("{")
            if REVERSED and BOTH_ORDERS and struct not in BOARD_STRUCTS:
                lines += [f"#if {BOTH_ORDERS}"] + self.forward_lines(struct, size) + ["#else"]
                lines += self.reversed_lines(struct, size) + ["#endif"]
            elif REVERSED:
                lines += self.reversed_lines(struct, size)
            else:
                lines += self.forward_lines(struct, size)
            lines.append("};")
            lines.append("")
        lines.append("#pragma pack(pop)")
        lines.append("")
        if LINK_RECORDS:
            lines += ["/* the records of the program's data the loader makes as native structs (memory.ROM_LINK_RECORDS):",
                      "   their links the pointers the C keeps, their values at their C widths, laid out as the host does;",
                      "   the chips' bytes stay in the pieces, and table.c's game_record_kinds say where each member comes",
                      "   from */"]
            for struct in order:
                if struct not in LINK_RECORDS or struct in ELEMENTS:
                    continue    # (a list of functions is no struct: an array of the functions' numbers)
                closed = any(what == "values" for _n, _o, what, _d, _c in LINK_RECORDS[struct])
                # (records of values closed by 0, one after another as the data has them: packed, memory.CLOSED_RECORDS)
                lines += (["#pragma pack(push, 1)"] if closed else []) + [f"struct {struct}", "{"]
                for name, offset, what, detail, count in LINK_RECORDS[struct]:
                    if what == "values":
                        lines.append(f"\tuint{detail}_t {name}[];")
                        continue
                    if what == "next":
                        # (the record after it, which the loader makes: memory.CLOSED_RECORD_NEXTS)
                        lines.append(f"\tconst struct {detail} *{name};")
                        continue
                    if what == "function":
                        lines.append(f"\tuint32_t {name};")    # (a function's number, enum game_function)
                        continue
                    if what == "device":
                        lines.append(f"\tuint32_t {name};")    # (a device's place, memory.DEVICE_FIELDS)
                        continue
                    if what == "board":
                        lines.append(f"\t{detail[2]}{name};")    # (a value of the board's, memory.BOARD_LINK_MEMBERS)
                        continue
                    if what == "board_jump":
                        lines.append(f"\t{detail[1]}{name};")    # (a record of the board's, BOARD_JUMP_MEMBERS, v9f)
                        continue
                    if what == "state_byte":
                        lines.append(f"\t{detail[2]}{name};")    # (a value of the state's, memory.STATE_BYTE_MEMBERS)
                        continue
                    if what == "step":
                        lines.append(f"\tuint32_t {name};")    # (a number of values, memory.BOARD_STEP_MEMBERS)
                        continue
                    if what == "top":
                        lines.append(f"\tuint8_t {name};")
                        continue
                    if what == "bits":
                        lines.append(f"\tuint{detail[0]}_t {name};")    # (a byte's value, TEXT_CELL_CALLS' attributes)
                        continue
                    if what == "inside":
                        lines.append(f"\tstruct {detail[0]} {name};")
                        continue
                    if what == "records_in":
                        # (records of a native kind held whole in it, memory.NESTED_LINK_RECORDS)
                        lines.append(f"\tstruct {detail} {name}[0x{count:X}];" if count != 1 else
                                     f"\tstruct {detail} {name};")
                        continue
                    if what == "object":
                        # (the link an object takes as its function's family keeps it: the kind is the function's)
                        lines.append(f"\tconst void *{name};")
                        continue
                    if what == "closed":
                        # (the links after the record up to a NULL, then the one to the record after them)
                        lines.append(f"\tconst struct {detail} *const *{name};")
                        continue
                    if what == "records":
                        # (the records that follow the record: the loader's pointer to the view of the first, or to the
                        # piece's bytes for a kind read in place)
                        pointed = f"const struct {detail} *" if detail not in ELEMENTS \
                            else f"const {element_ctype(detail, self.TYPES)} *"
                        lines.append(f"\t{pointed}{name};")
                        continue
                    if what in ("link", "word", "self"):
                        pointed = "const void *" if detail is None else f"const struct {detail} *" \
                            if detail not in ELEMENTS else f"const {element_ctype(detail, self.TYPES)} *"
                        if (struct, name) in LINK_STATE:
                            # (a link into the state: what it points at changes)
                            pointed = pointed[len("const "):]
                        if count == 0:
                            # (the links after the record: the loader's array of pointers, and the words in place
                            # where they hold a number at other times, LINK_MIXED)
                            lines.append(f"\t{pointed}const *{name};")
                            number = LINK_MIXED.get((struct, name))
                            if number is not None:
                                lines.append(f"\tconst {'int' if self.signed[struct][offset] else 'uint'}32_t *{number};")
                            continue
                        lines.append(f"\t{pointed}{name};" if count is None else f"\t{pointed}{name}[0x{count:X}];")
                        if count is None and (struct, name) in LINK_MIXED:
                            # (the number it holds at other times)
                            lines.append(f"\t{'int' if self.signed[struct][offset] else 'uint'}32_t "
                                         f"{LINK_MIXED[(struct, name)]};")
                        continue
                    bits, signed = detail
                    kind = f"int{bits}_t" if signed else f"uint{bits}_t"
                    lines.append(f"\t{kind} {name};" if count is None else f"\t{kind} {name}[0x{count:X}];")
                lines += ["};"] + (["#pragma pack(pop)"] if closed else []) + [""]
            lines += ["/* the kinds, by the number table.c's descriptors (game_record_kinds) and the loader (rom_view) know",
                      "   them by */",
                      "enum rom_record_kind", "{"]
            lines += [f"\tROM_RECORD_{struct}," for struct in order if struct in LINK_RECORDS]
            lines += ["\tROM_RECORD_COUNT", "};", ""]
        for struct, size in STRUCTS.items():
            if struct in ELEMENTS or struct in LINK_RECORDS or struct in ANY_KINDS:
                continue    # (a native struct has no size of the program's)
            what = "the program ROM's records" if struct in ROM_STRUCTS else \
                "the board's memory" if struct in BOARD_STRUCTS else "the game's blocks"
            lines.append(f"_Static_assert(sizeof(struct {struct}) == 0x{size:X}, "
                         f"\"struct {struct} has the size of {what}\");")
            for offset, (name, _, _) in sorted(self.nested.get(struct, {}).items()):
                lines.append(f"_Static_assert(offsetof(struct {struct}, {name}) == 0x{offset:X}, "
                             f"\"{name} at its place in struct {struct}\");")
        lines.append("")
        for struct in STRUCTS:
            if struct in LINK_RECORDS or struct in ANY_KINDS:
                continue    # (no view is made from an address: the loader makes them)
            if REVERSED and struct in ELEMENTS:
                # (a value at an address, one at a time, as the structures' copies run: NAME(p); one of another
                # width at that address, NAME_16(p))
                bits, signed = self.TYPES[ELEMENTS[struct]]
                kind = f"{'' if signed else 'u'}int{bits}_t"
                lines.append(f"#define {struct.upper()}(address) (*(const {kind} *){ROM_FUNCTION}((address), {bits // 8}))")
                for other in (8, 16, 32):
                    if other != bits:
                        lines.append(f"#define {struct.upper()}_{other}(address) "
                                     f"(*(const uint{other}_t *){ROM_FUNCTION}((address), {other // 8}))")
                continue
            lines.append(f"#define {struct.upper()}(address) {self.pointer_macro(struct)}")
        if RECORD_TABLES and REVERSED and not RECORDS_LOADED_WHOLE:
            raise ValueError("tables of records, in a program whose structures run backwards")
        if RECORD_TABLES:
            lines += ["", "/* the program ROM's tables of records, by name: name[i].field */"]
            digits = 4 if ADDRESS_MASK <= 0xFFFF else 6
            from . import memory
            for address, (name, struct) in sorted(RECORD_TABLES.items()):
                lines.append(f"#define {name}_ADDRESS 0x{address:0{digits}X}u")
                if memory.LOADED_TABLES:
                    lines.append(f"extern const void *{name}_data;")
                    if name in LINK_TABLES:
                        lines.append(f"#define {name} (({LINK_TABLES[name]}const *){name}_data)")
                        continue
                    lines.append(f"#define {name} ({self.pointer_type(struct).rpartition(')')[0]})({name}_data))")
                    continue
                lines.append(f"#define {name} ({self.pointer_type(struct)}({name}_ADDRESS))")
        for _address, (name, struct) in sorted(STATE_RECORDS.items()):
            lines += ["", "/* a record of the program ROM's that is a structure of the state's, by name */",
                      f"extern const void *{name}_data;",
                      f"#define {name} (*(const struct {struct} *){name}_data)"]
        for struct, (first, count) in ARRAYS.items():
            lines.append(f"#define {struct.upper()}_ADDRESS(n) (0x{first:X}u + (n) * 0x{STRUCTS[struct]:X}u)    "
                         f"/* the {count} of them, from 0 */")
        return lines
